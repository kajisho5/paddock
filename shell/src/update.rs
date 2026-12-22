// アップデートの入れ替え（エンジンが runtime_update に用意した新しいバージョンに、起動したときだけ入れ替える）
//
//   入れ替える → 新しい exe を起動 → 画面まで出たのを確かめたら、前の exe・runtime を片付ける
//   新しいバージョンが動かなかったら、前の exe・runtime に戻して起動し直す（会場の PC が使えないままにならないように）
//   入れ替え・戻しの途中で電源が切れても、次の起動で続きから直す（何をしていたかを runtime_step.txt に残す）
//
// 入れ替えるのは exe・runtime（同梱の Python とアプリ）・README・LICENSE だけ。設定・記録（sw_nas_..._data）には触れない。
// ウィンドウの部品を使わずに試せるように、このファイルだけで完結させる（tests/update_rs）。
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::thread;
use std::time::{Duration, Instant};

const TRIES: u32 = 3; // 動くのを確かめられないまま、この回数起動したら前のバージョンに戻す

pub struct Upd {
    dir: PathBuf,
    name: OsString,    // いまの exe の名前（名前を変えて置いていても動くように）
    ver: &'static str, // この exe のバージョン
    exe: &'static str, // 配布するものの中の exe の名前
    pyc: &'static str, // 配布するものの中のエンジン（runtime\app\…）の名前
}

/// バージョンの比べ方（1.12.0 → [1, 12, 0]）
pub fn vt(v: &str) -> Vec<u32> {
    v.split('.').map(|x| x.parse().unwrap_or(0)).collect()
}

impl Upd {
    pub fn new(dir: &Path, name: OsString, ver: &'static str, exe: &'static str, pyc: &'static str) -> Upd {
        Upd { dir: dir.to_path_buf(), name, ver, exe, pyc }
    }
    fn with(&self, tail: &str) -> PathBuf {
        let mut n = self.name.clone();
        n.push(tail);
        self.dir.join(n)
    }
    fn me(&self) -> PathBuf {
        self.dir.join(&self.name)
    }
    fn rt(&self) -> PathBuf {
        self.dir.join("runtime")
    }
    fn rt_prev(&self) -> PathBuf {
        self.dir.join("runtime_prev")
    }
    fn rt_bad(&self) -> PathBuf {
        self.dir.join("runtime_bad")
    }
    fn up(&self) -> PathBuf {
        self.dir.join("runtime_update")
    }
    fn step_file(&self) -> PathBuf {
        self.dir.join("runtime_step.txt")
    }
    fn alive_file(&self) -> PathBuf {
        self.dir.join("runtime_alive.txt")
    }
    fn has_app(&self, runtime: &Path) -> bool {
        runtime.join("app").join(self.pyc).is_file()
    }

    /// これからすること（"apply 1.18.1"・"back"）を残す。書けなければ false（始めない）
    fn step(&self, what: &str) -> bool {
        File::create(self.step_file()).and_then(|mut f| f.write_all(what.as_bytes()).and_then(|_| f.sync_all())).is_ok()
    }
    fn step_done(&self) {
        let _ = fs::remove_file(self.step_file());
    }

    /// 前に、入れ替え・戻しの途中で止まっていたら（電源が切れた など）、使える状態にする。
    /// 戻す途中だったら Some（続けて戻して、起動し直す）
    fn mend(&self) -> Option<String> {
        let what = fs::read_to_string(self.step_file()).ok()?;
        let (rt, prev) = (self.rt(), self.rt_prev());
        if what.trim() == "back" && self.with(".prev").is_file() {
            return Some("前のバージョンに戻す途中で止まりました".into());
        }
        if what.starts_with("apply ") && what.trim() != format!("apply {}", self.ver) && self.has_app(&prev) {
            // この exe は前のバージョンのまま：runtime も前のものに戻す（このあと、もう一度入れ替える）
            let back = self.up().join("files").join("runtime");
            if back.exists() || fs::rename(&rt, &back).is_err() {
                let _ = fs::remove_dir_all(&rt);
            }
            let _ = fs::rename(&prev, &rt);
            self.log("入れ替えの途中で止まっていたため、元に戻しました");
        }
        self.step_done();
        None
    }

    pub fn log(&self, msg: &str) {
        if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(self.rt().join("shell.log")) {
            let _ = writeln!(f, "[update] {}", msg);
        }
    }

    /// 入れ替えられなかった：理由を残し、用意したものは捨てる（エンジンがあとで取り直す）
    fn give_up(&self, msg: &str) {
        self.log(msg);
        let _ = fs::write(self.rt().join("update_failed.txt"), msg);
        let _ = fs::remove_dir_all(self.up());
    }

    /// 入れ替えたばかりで、新しいバージョンが動くのをまだ確かめていないか（前の exe・runtime が残っている）
    pub fn pending(&self) -> bool {
        self.with(".prev").is_file() && self.has_app(&self.rt_prev())
    }

    /// 起動したとき：前のバージョンに戻すべきなら、その理由を返す
    pub fn begin(&self) -> Option<String> {
        if let Some(why) = self.mend() {
            return Some(why);
        }
        let _ = fs::remove_dir_all(self.rt_bad());
        let _ = fs::remove_file(self.with(".bad"));
        let _ = fs::remove_file(self.alive_file());
        if !self.pending() {
            // 半端な残り（片付けの途中で止まった など）
            let _ = fs::remove_dir_all(self.rt_prev());
            let _ = fs::remove_file(self.with(".prev"));
            let _ = fs::remove_file(self.rt().join("update_try.txt"));
            return None;
        }
        if let Ok(why) = fs::read_to_string(self.rt().join("update_rollback.txt")) {
            return Some(why.trim().to_string());
        }
        let p = self.rt().join("update_try.txt");
        let n = fs::read_to_string(&p).ok().and_then(|t| t.trim().parse::<u32>().ok()).unwrap_or(0);
        if n >= TRIES {
            return Some(format!("{} 回起動しても画面が出ませんでした", n));
        }
        let _ = fs::write(&p, (n + 1).to_string());
        None
    }

    /// 新しいバージョンが動いた（画面まで出た）：前の exe・runtime を片付ける
    pub fn confirm(&self) {
        let _ = fs::remove_file(self.with(".prev"));
        let _ = fs::remove_dir_all(self.rt_prev());
        let _ = fs::remove_file(self.rt().join("update_try.txt"));
    }

    /// 新しいバージョンのエンジンが起動できなかった：次に起動したとき（すぐ起動し直す）に前のバージョンへ戻すしるしを付ける。
    /// いまは runtime の中のファイルを使っているので、この場では動かさない
    pub fn ask_roll_back(&self, why: &str) {
        let _ = fs::write(self.rt().join("update_rollback.txt"), why);
    }

    /// 戻すしるしがもう付いているか（戻そうとして、できなかったとき。何度も繰り返さないため）
    pub fn asked(&self) -> bool {
        self.rt().join("update_rollback.txt").is_file()
    }

    /// 前の exe・runtime に戻す。戻せなければ何も変えずに false
    pub fn swap_back(&self, bad_ver: &str, why: &str) -> bool {
        let (exe, prev, bad) = (self.me(), self.with(".prev"), self.with(".bad"));
        let (rt, rt_prev, rt_bad) = (self.rt(), self.rt_prev(), self.rt_bad());
        if !self.step("back") {
            return false;
        }
        if self.has_app(&rt_prev) {
            // （無ければ、前に runtime まで戻したところで止まった：exe だけ戻す）
            if rt.exists() {
                let _ = fs::remove_dir_all(&rt_bad);
                if fs::rename(&rt, &rt_bad).is_err() {
                    self.step_done();
                    return false;
                }
            }
            if fs::rename(&rt_prev, &rt).is_err() {
                let _ = fs::rename(&rt_bad, &rt);
                self.step_done();
                return false;
            }
        }
        let undo = || {
            let _ = fs::rename(&rt, &rt_prev);
            let _ = fs::rename(&rt_bad, &rt);
            self.step_done();
            false
        };
        let _ = fs::remove_file(&bad);
        if exe.exists() && fs::rename(&exe, &bad).is_err() {
            return undo(); // （exe が無いのは、ウイルス対策ソフトに消されたとき：前のものを置くだけ）
        }
        if fs::rename(&prev, &exe).is_err() {
            let _ = fs::rename(&bad, &exe);
            return undo();
        }
        self.step_done();
        for f in ["shell.json", "shell.log", "last_run.log"] {
            let _ = fs::copy(rt_bad.join(f), rt.join(f)); // 記録は引き継ぐ（起動できなかった理由を見られるように）
        }
        let msg = format!("v{} が起動できなかったため、前のバージョンに戻しました：{}", bad_ver, why);
        self.log(&msg);
        let _ = fs::write(rt.join("update_failed.txt"), &msg);
        // 同じバージョンを自動でまた入れて、起動のたびに繰り返さないように（エンジンが読む）
        let _ = fs::write(rt.join("update_skip.json"), format!("{{\"version\": \"{}\"}}", bad_ver));
        true
    }

    /// 用意された新しいバージョンがあれば入れ替えて、そのバージョンを返す（エンジンが動いていないときだけ呼ぶ）
    pub fn apply(&self) -> Option<String> {
        let up = self.up();
        let v = fs::read_to_string(up.join("ready.json"))
            .ok()
            .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
            .and_then(|j| j.get("version").and_then(|x| x.as_str()).map(String::from))?;
        if vt(&v) <= vt(self.ver) {
            let _ = fs::remove_dir_all(&up);
            return None;
        }
        let files = up.join("files");
        let new_exe = files.join(self.exe);
        if !new_exe.is_file() || !self.has_app(&files.join("runtime")) {
            self.give_up("用意されたファイルが足りません");
            return None;
        }
        if !self.step(&format!("apply {}", v)) {
            self.give_up("フォルダに書き込めません");
            return None;
        }
        self.log(&format!("v{} から v{} に入れ替えます", self.ver, v));
        let (exe, prev) = (self.me(), self.with(".prev"));
        let (rt, rt_prev) = (self.rt(), self.rt_prev());
        let _ = fs::remove_dir_all(&rt_prev);
        let _ = fs::remove_file(&prev);
        if let Err(e) = fs::rename(&rt, &rt_prev) {
            self.step_done();
            self.give_up(&format!("runtime を動かせません（{}）", e));
            return None;
        }
        if let Err(e) = fs::rename(files.join("runtime"), &rt) {
            let _ = fs::rename(&rt_prev, &rt);
            self.step_done();
            self.give_up(&format!("新しい runtime を置けません（{}）", e));
            return None;
        }
        for f in ["shell.json", "shell.log", "last_run.log", "last_run.prev.log"] {
            let _ = fs::copy(rt_prev.join(f), rt.join(f)); // 最前面の設定・記録は引き継ぐ
        }
        let back = |why: String| {
            let _ = fs::rename(&rt, files.join("runtime"));
            let _ = fs::rename(&rt_prev, &rt);
            self.step_done();
            self.give_up(&why);
        };
        if let Err(e) = fs::rename(&exe, &prev) {
            back(format!("exe を動かせません（{}）", e));
            return None;
        }
        if let Err(e) = fs::rename(&new_exe, &exe) {
            let _ = fs::rename(&prev, &exe);
            back(format!("新しい exe を置けません（{}）", e));
            return None;
        }
        self.step_done(); // ここまで来れば、新しいほうがそろっている
        if let Ok(rd) = fs::read_dir(&files) {
            for ent in rd.flatten() {
                let p = ent.path();
                if p.is_file() {
                    let to = self.dir.join(ent.file_name());
                    let _ = fs::remove_file(&to);
                    let _ = fs::rename(&p, &to); // README.md・LICENSE.txt
                }
            }
        }
        let _ = fs::remove_dir_all(&up);
        for f in ["update_failed.txt", "update_skip.json", "update_rollback.txt", "update_try.txt"] {
            let _ = fs::remove_file(rt.join(f));
        }
        self.log(&format!("v{} に入れ替えました。起動し直します", v));
        Some(v)
    }

    fn start(&self, args: &[OsString]) -> Option<Child> {
        let mut c = Command::new(self.me());
        c.args(args).current_dir(&self.dir).env("PADDOCK_WAIT_PID", std::process::id().to_string());
        c.spawn().ok()
    }

    /// この exe（入れ替えたあとなら入れ替わった exe）を、同じ起動オプションで起動し直す。
    /// 新しいほうは、このウィンドウが閉じるのを待ってから始まる
    pub fn relaunch(&self, args: &[OsString]) -> bool {
        self.start(args).is_some()
    }

    /// 入れ替えた新しい exe を起動し、本当に始まったかを確かめる（limit まで）。
    /// 始まらずに終わってしまったら（部品が足りない・ウイルス対策ソフトに止められた など）false
    pub fn relaunch_new(&self, args: &[OsString], limit: Duration) -> bool {
        let mark = self.alive_file();
        let _ = fs::remove_file(&mark);
        let Some(mut c) = self.start(args) else { return false };
        let t0 = Instant::now();
        while !mark.exists() && t0.elapsed() < limit {
            if !matches!(c.try_wait(), Ok(None)) {
                return false; // 新しい exe は、この exe が終わるのを待っているはずなのに、先に終わった
            }
            thread::sleep(Duration::from_millis(50));
        }
        let _ = fs::remove_file(&mark);
        true
    }

    /// 起動し直されたほう：始まったことを、待っている exe に知らせる
    pub fn alive(&self) {
        let _ = File::create(self.alive_file());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXE: &str = "PADDOCK_SCOUT.exe";
    const APP_PYC: &str = "sw_nas_watch.pyc";
    fn upd(d: &Path, ver: &'static str) -> Upd {
        Upd::new(d, OsString::from(EXE), ver, EXE, APP_PYC)
    }

    fn put(p: PathBuf, s: &str) {
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, s).unwrap();
    }
    fn get(p: PathBuf) -> String {
        fs::read_to_string(p).unwrap_or_default()
    }
    /// 架空の配布フォルダ：いま v1（exe の中身 "exe1"）、v2 を用意済み
    fn setup(name: &str) -> (PathBuf, Upd) {
        let d = std::env::temp_dir().join(format!("paddock_upd_{}_{}", std::process::id(), name));
        let _ = fs::remove_dir_all(&d);
        put(d.join(EXE), "exe1");
        put(d.join("runtime/app").join(APP_PYC), "app1");
        put(d.join("runtime/shell.json"), "{\"pinned\": false}");
        put(d.join("sw_nas_watch_data/config.json"), "cfg");
        put(d.join("runtime_update/ready.json"), "{\"version\": \"2.0.0\"}");
        put(d.join("runtime_update/files").join(EXE), "exe2");
        put(d.join("runtime_update/files/runtime/app").join(APP_PYC), "app2");
        put(d.join("runtime_update/files/README.md"), "readme2");
        let u = upd(&d, "1.0.0");
        (d, u)
    }

    #[test]
    fn swap_then_confirm() {
        let (d, u) = setup("ok");
        assert_eq!(u.begin(), None);
        assert_eq!(u.apply().as_deref(), Some("2.0.0"));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe2".into(), "app2".into()));
        assert_eq!(get(d.join("README.md")), "readme2");
        assert_eq!(get(d.join("runtime/shell.json")), "{\"pinned\": false}");
        let n = upd(&d, "2.0.0"); // 新しい exe の起動
        assert_eq!(n.begin(), None);
        assert!(n.pending(), "動くのを確かめるまで、前のものを残す");
        assert_eq!(n.apply(), None);
        n.confirm();
        assert!(!n.pending() && !d.join("runtime_prev").exists() && !d.join("PADDOCK_SCOUT.exe.prev").exists());
        assert_eq!(get(d.join("sw_nas_watch_data/config.json")), "cfg");
    }

    #[test]
    fn engine_fails_then_goes_back() {
        let (d, u) = setup("bad");
        u.apply().unwrap();
        let n = upd(&d, "2.0.0");
        assert_eq!(n.begin(), None);
        assert!(!n.asked());
        n.ask_roll_back("終了コード 1");
        assert!(n.asked());
        let why = n.begin().expect("次の起動で戻す");
        assert!(n.swap_back("2.0.0", &why));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe1".into(), "app1".into()));
        assert!(get(d.join("runtime/update_failed.txt")).contains("v2.0.0"));
        assert!(get(d.join("runtime/update_skip.json")).contains("2.0.0"));
        let o = upd(&d, "1.0.0"); // 前のバージョンの起動：ふつうに始まる
        assert_eq!(o.begin(), None);
        assert!(!o.pending() && !o.asked() && !d.join("runtime_bad").exists());
        assert_eq!(o.apply(), None);
        assert_eq!(get(d.join("sw_nas_watch_data/config.json")), "cfg");
    }

    #[test]
    fn window_never_appears_then_goes_back() {
        let (d, u) = setup("nowin");
        u.apply().unwrap();
        let n = upd(&d, "2.0.0");
        for _ in 0..TRIES {
            assert_eq!(n.begin(), None);
        }
        assert!(n.begin().is_some());
    }

    #[test]
    fn older_or_broken_package_is_dropped() {
        let (d, _u) = setup("old");
        let n = upd(&d, "3.0.0");
        assert_eq!(n.apply(), None);
        assert!(!d.join("runtime_update").exists());
        let (d, u) = setup("lack");
        fs::remove_file(d.join("runtime_update/files").join(EXE)).unwrap();
        assert_eq!(u.apply(), None);
        assert_eq!(get(d.join(EXE)), "exe1");
        assert!(get(d.join("runtime/update_failed.txt")).contains("足りません"));
    }

    /// 新しい exe が、起動してすぐ終わる・ウイルス対策ソフトに消された：前のものに戻す
    #[test]
    fn new_exe_does_not_run() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let sh = |body: &str| {
                let (d, u) = setup("dies");
                put(d.join("runtime_update/files").join(EXE), &format!("#!/bin/sh\n{}\n", body));
                fs::set_permissions(d.join("runtime_update/files").join(EXE), fs::Permissions::from_mode(0o755)).unwrap();
                u.apply().unwrap();
                (d, u)
            };
            let (_d, u) = sh("exit 3");
            assert!(!u.relaunch_new(&[], Duration::from_secs(10)), "すぐ終わったら false");
            let (d, u) = sh("touch runtime_alive.txt; sleep 3");
            let t0 = Instant::now();
            assert!(u.relaunch_new(&[], Duration::from_secs(10)), "始まったら true");
            assert!(t0.elapsed() < Duration::from_secs(2) && !d.join("runtime_alive.txt").exists());
        }
        let (d, u) = setup("gone");
        u.apply().unwrap();
        fs::remove_file(d.join(EXE)).unwrap();
        assert!(!u.relaunch_new(&[], Duration::from_secs(1)));
        assert!(u.swap_back("2.0.0", "消された"));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe1".into(), "app1".into()));
        assert!(!d.join("runtime_step.txt").exists());
    }

    /// 入れ替えの途中で電源が切れた：どこで止まっても、次の起動で元に戻してから入れ替え直す
    #[test]
    fn power_loss_while_swapping() {
        // runtime をどけたところで止まった
        let (d, u) = setup("cut1");
        assert!(u.step("apply 2.0.0"));
        fs::rename(d.join("runtime"), d.join("runtime_prev")).unwrap();
        assert_eq!(u.begin(), None);
        assert_eq!(get(d.join("runtime/app").join(APP_PYC)), "app1");
        assert_eq!(u.apply().as_deref(), Some("2.0.0"));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe2".into(), "app2".into()));
        // 新しい runtime を置いたところ（exe はまだ前のもの）で止まった
        let (d, u) = setup("cut2");
        assert!(u.step("apply 2.0.0"));
        fs::rename(d.join("runtime"), d.join("runtime_prev")).unwrap();
        fs::rename(d.join("runtime_update/files/runtime"), d.join("runtime")).unwrap();
        assert_eq!(u.begin(), None);
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe1".into(), "app1".into()));
        assert_eq!(u.apply().as_deref(), Some("2.0.0"));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe2".into(), "app2".into()));
        assert!(!d.join("runtime_step.txt").exists());
    }

    /// 戻す途中で電源が切れた：次の起動で、続きから戻す
    #[test]
    fn power_loss_while_going_back() {
        // こわれた runtime をどけたところで止まった
        let (d, u) = setup("cut3");
        u.apply().unwrap();
        let n = upd(&d, "2.0.0");
        assert!(n.step("back"));
        fs::rename(d.join("runtime"), d.join("runtime_bad")).unwrap();
        let why = n.begin().expect("続けて戻す");
        assert!(n.swap_back("2.0.0", &why));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe1".into(), "app1".into()));
        // 前の runtime を戻したところ（exe はまだ新しいほう）で止まった
        let (d, u) = setup("cut4");
        u.apply().unwrap();
        let n = upd(&d, "2.0.0");
        assert!(n.step("back"));
        fs::rename(d.join("runtime"), d.join("runtime_bad")).unwrap();
        fs::rename(d.join("runtime_prev"), d.join("runtime")).unwrap();
        let why = n.begin().expect("続けて戻す");
        assert!(n.swap_back("2.0.0", &why));
        assert_eq!((get(d.join(EXE)), get(d.join("runtime/app").join(APP_PYC))), ("exe1".into(), "app1".into()));
        let o = upd(&d, "1.0.0");
        assert_eq!((o.begin(), o.apply(), o.pending()), (None, None, false));
        assert!(!d.join("runtime_step.txt").exists());
    }
}
