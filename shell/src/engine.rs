// エンジン（Python の処理）を起動して、応えるか・止まったかを見守る
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use tauri::{AppHandle, Manager};

use tauri_plugin_dialog::MessageDialogKind;

use crate::{dev_env, dlg, main_window, plain_message, post_quit, updater, AppDef, Shared};

// ---------------------------------------------------------------- ポート
/// このPCのポートで待ち受けているプログラムがあるか（応えないが動いている＝重い処理の最中、も見分けられる）。
/// 接続して確かめると、Windows では使っていないポートのたびに1秒ほど待たされるので、待ち受けの一覧を見る
pub fn port_busy(port: u16) -> bool {
    #[cfg(windows)]
    if let Some(v) = in_listeners(port) {
        return v;
    }
    connects(port)
}

fn connects(port: u16) -> bool {
    TcpStream::connect_timeout(&SocketAddr::from(([127, 0, 0, 1], port)), Duration::from_millis(800)).is_ok()
}

#[cfg(windows)]
fn in_listeners(port: u16) -> Option<bool> {
    use std::mem::{offset_of, size_of};
    use windows_sys::Win32::NetworkManagement::IpHelper::{
        GetExtendedTcpTable, MIB_TCP6ROW_OWNER_PID, MIB_TCPROW_OWNER_PID, TCP_TABLE_OWNER_PID_LISTENER,
    };
    use windows_sys::Win32::Networking::WinSock::{AF_INET, AF_INET6};
    /// 待ち受けの一覧（先頭の4バイトが件数、そのあとに行が並ぶ）
    fn table(af: u32) -> Option<Vec<u32>> {
        let mut n = 0u32;
        unsafe { GetExtendedTcpTable(std::ptr::null_mut(), &mut n, 0, af, TCP_TABLE_OWNER_PID_LISTENER, 0) };
        for _ in 0..5 {
            let mut b = vec![0u32; n as usize / 4 + 64];
            n = (b.len() * 4) as u32;
            match unsafe { GetExtendedTcpTable(b.as_mut_ptr().cast(), &mut n, 0, af, TCP_TABLE_OWNER_PID_LISTENER, 0) } {
                0 => return Some(b),
                122 => {} // 足りない（調べているあいだに増えた）：大きさを取り直してもう一度
                _ => return None,
            }
        }
        None
    }
    let same = |p: u32| u16::from_be(p as u16) == port;
    let v4 = table(AF_INET as u32)?;
    let (row, at, addr) = (
        size_of::<MIB_TCPROW_OWNER_PID>() / 4,
        offset_of!(MIB_TCPROW_OWNER_PID, dwLocalPort) / 4,
        offset_of!(MIB_TCPROW_OWNER_PID, dwLocalAddr) / 4,
    );
    for r in v4[1..].chunks_exact(row).take(v4[0] as usize) {
        // 0.0.0.0（--lan のとき）か 127.0.0.1。ほかのアドレスだけの待ち受けとはぶつからない
        if same(r[at]) && (r[addr] == 0 || r[addr] == u32::from_ne_bytes([127, 0, 0, 1])) {
            return Some(true);
        }
    }
    let v6 = table(AF_INET6 as u32).unwrap_or_else(|| vec![0]);
    let (row, at) = (size_of::<MIB_TCP6ROW_OWNER_PID>() / 4, offset_of!(MIB_TCP6ROW_OWNER_PID, dwLocalPort) / 4);
    if v6[1..].chunks_exact(row).take(v6[0] as usize).any(|r| same(r[at])) {
        return Some(connects(port)); // IPv6 の待ち受け：127.0.0.1 も受けるものかは、つないで確かめる
    }
    Some(false)
}

// ---------------------------------------------------------------- エンジンとのやりとり（このPCの中だけ・素の HTTP）
pub fn http(port: u16, method: &str, path: &str, headers: &[(&str, &str)], timeout: Duration) -> Option<(u16, String)> {
    if !port_busy(port) {
        return None;
    }
    let addr = SocketAddr::from(([127, 0, 0, 1], port));
    let mut s = TcpStream::connect_timeout(&addr, timeout).ok()?;
    s.set_read_timeout(Some(timeout)).ok()?;
    s.set_write_timeout(Some(timeout)).ok()?;
    let mut req = format!("{} {} HTTP/1.0\r\nHost: 127.0.0.1:{}\r\nConnection: close\r\n", method, path, port);
    for (k, v) in headers {
        req.push_str(&format!("{}: {}\r\n", k, v));
    }
    if method == "POST" {
        req.push_str("Content-Type: application/json\r\nContent-Length: 2\r\n\r\n{}");
    } else {
        req.push_str("\r\n");
    }
    s.write_all(req.as_bytes()).ok()?;
    let mut buf = Vec::new();
    let _ = s.take(1 << 20).read_to_end(&mut buf);
    let text = String::from_utf8_lossy(&buf).to_string();
    let code = text.split_whitespace().nth(1)?.parse::<u16>().ok()?;
    let body = text.split_once("\r\n\r\n").map(|x| x.1.to_string()).unwrap_or_default();
    Some((code, body))
}

/// 応えたエンジン
pub struct Pong {
    pub version: String,
    pub ppid: u32,   // エンジンを起動したプロセス（前のバージョンのウィンドウ・ランチャー）
    tip: String,     // いまの状態（タスクバーのアイコンの説明に出す）
    clients: u64,    // つながっている画面の数
}

/// エンジンが応えるか（ほかのアプリが同じポートを使っていたら None）
pub fn ping(app: &AppDef, port: u16) -> Option<Pong> {
    let (200, body) = http(port, "GET", "/api/ping", &[], Duration::from_millis(1500))? else { return None };
    let v = serde_json::from_str::<serde_json::Value>(&body).ok()?;
    let s = |k: &str| v.get(k).and_then(|x| x.as_str()).unwrap_or_default().to_string();
    let n = |k: &str| v.get(k).and_then(|x| x.as_u64()).unwrap_or(0);
    if s("app") != app.title {
        return None;
    }
    Some(Pong { version: s("version"), ppid: n("ppid") as u32, tip: s("tip"), clients: n("clients") })
}

/// プロセスが終わるのを待つ（最大 limit）。自分自身・分からないときは待たない
pub fn wait_exit(pid: u32, limit: Duration) {
    if pid == 0 || pid == std::process::id() {
        return;
    }
    #[cfg(windows)]
    unsafe {
        use windows_sys::Win32::Foundation::CloseHandle;
        use windows_sys::Win32::System::Threading::{OpenProcess, WaitForSingleObject, PROCESS_SYNCHRONIZE};
        let h = OpenProcess(PROCESS_SYNCHRONIZE, 0, pid);
        if !h.is_null() {
            WaitForSingleObject(h, limit.as_millis() as u32);
            CloseHandle(h);
        }
    }
    #[cfg(not(windows))]
    {
        let t0 = Instant::now();
        while Path::new(&format!("/proc/{}", pid)).exists() && t0.elapsed() < limit {
            thread::sleep(Duration::from_millis(300));
        }
    }
}

// ---------------------------------------------------------------- 起動
pub fn log_tail(path: &Path) -> String {
    let t = fs::read(path).map(|b| String::from_utf8_lossy(&b).to_string()).unwrap_or_default();
    let n = t.chars().count();
    let tail: String = t.chars().skip(n.saturating_sub(900)).collect();
    tail.trim().to_string()
}

/// エンジンに渡す起動オプション（--port と --no-browser は、こちらで付けるので除く）
fn pass_args(args: &[OsString]) -> Vec<OsString> {
    let (mut out, mut skip) = (Vec::new(), false);
    for a in args {
        let s = a.to_string_lossy();
        if std::mem::take(&mut skip) || s == "--no-browser" || s.starts_with("--port=") {
            continue;
        }
        if s == "--port" {
            skip = true;
            continue;
        }
        out.push(a.clone());
    }
    out
}

/// 同梱の Python と、エンジンのファイル
pub fn files(st: &Shared) -> Result<(PathBuf, PathBuf), String> {
    let rt = st.runtime();
    let (py, code): (PathBuf, PathBuf) = match (dev_env("PADDOCK_PYTHON"), dev_env("PADDOCK_APP")) {
        (Some(p), Some(a)) => (PathBuf::from(p), PathBuf::from(a)), // 開発・試験用
        _ => {
            let core = rt.join("python").join(st.app.core);
            let py = if core.is_file() { core } else { rt.join("python").join("python.exe") };
            (py, rt.join("app").join(st.app.pyc))
        }
    };
    if py.is_file() && code.is_file() {
        return Ok((py, code));
    }
    Err(format!(
        "runtime フォルダが見つかりません。\n\nZIPファイルを「すべて展開」してから、展開したフォルダの {} を起動してください。\n\n（{}）",
        st.app.exe,
        py.display()
    ))
}

/// エンジンを起動する（黒い画面を出さない）。fallback=true は、ウィンドウを使わずに Chrome / Edge で開くとき
pub fn spawn_engine(st: &Shared, fallback: bool) -> Result<(Child, PathBuf), String> {
    let app = st.app;
    let (py, code) = files(st)?;
    if !fallback && !port_busy(st.port) {
        let _ = fs::remove_file(st.key_file()); // 前に止まったときの鍵は使わない（動いているエンジンの鍵は消さない）
    }
    // 記録：ほかで書いている最中のもの（起動中のもう1つ）は消さない
    let mut logp = st.work.join("last_run.log");
    let mut out = None;
    for k in 1..=5 {
        if k > 1 {
            logp = st.work.join(format!("last_run_{}.log", k));
        } else {
            let _ = fs::rename(&logp, st.work.join("last_run.prev.log")); // 1つ前の記録も残す（止まった原因を見られるように）
        }
        if let Ok(f) = OpenOptions::new().write(true).create(true).truncate(true).open(&logp) {
            out = Some(f);
            break;
        }
    }
    let mut cmd = Command::new(&py);
    cmd.arg(&code);
    if fallback {
        cmd.args(&st.args);
        if !st.args.iter().any(|a| a.to_string_lossy().starts_with("--port")) {
            cmd.arg("--port").arg(st.port.to_string());
        }
    } else {
        cmd.arg("--port").arg(st.port.to_string()).args(pass_args(&st.args)).arg("--no-browser");
        cmd.env("SW_NAS_TRAY", "0"); // アイコンはこのウィンドウが出す
        cmd.env("SW_NAS_SHELL_KEYFILE", st.key_file());
    }
    cmd.env(app.home_env, &st.dir)
        .env("SW_NAS_AUTOQUIT", "1")
        .env("PYTHONIOENCODING", "utf-8")
        .env("PYTHONUNBUFFERED", "1")
        .env_remove("PADDOCK_WAIT_PID")
        .current_dir(&st.dir)
        .stdin(Stdio::null());
    match out {
        Some(f) => {
            let e = f.try_clone().map(Stdio::from).unwrap_or_else(|_| Stdio::null());
            cmd.stdout(Stdio::from(f)).stderr(e);
        }
        None => {
            cmd.stdout(Stdio::null()).stderr(Stdio::null());
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        cmd.creation_flags(0x0800_0000 | 0x0400_0000); // CREATE_NO_WINDOW・CREATE_DEFAULT_ERROR_MODE（no_error_box を引き継がない）
    }
    let child = cmd.spawn().map_err(|e| format!("エンジンを起動できませんでした（{}）", e))?;
    #[cfg(windows)]
    if app.ends {
        tie(&child);
    }
    Ok((child, logp))
}

/// このウィンドウが強制終了されたら、エンジンもいっしょに終わるようにする（閉じたら終わるアプリだけ。
/// 受付・コピーは、ウィンドウが落ちても続ける）。エンジンが開いたもの（Explorer など）は対象にしない
#[cfg(windows)]
fn tie(child: &Child) {
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::System::JobObjects::*;
    static JOB: std::sync::OnceLock<usize> = std::sync::OnceLock::new(); // このプロセスが終わるまで持ち続ける
    unsafe {
        let job = *JOB.get_or_init(|| {
            let h = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            let mut li: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = std::mem::zeroed();
            li.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK;
            let n = std::mem::size_of_val(&li) as u32;
            SetInformationJobObject(h, JobObjectExtendedLimitInformation, (&li as *const JOBOBJECT_EXTENDED_LIMIT_INFORMATION).cast(), n);
            h as usize
        });
        AssignProcessToJobObject(job as _, child.as_raw_handle() as _); // できなくても、動きには関係しない
    }
}

// ---------------------------------------------------------------- 見守る
/// エンジンを起動できなかった・止まった。入れ替えたばかりなら、前のバージョンに戻して起動し直す
fn engine_failed(app: &AppHandle, msg: String) {
    if let Some(st) = app.try_state::<Arc<Shared>>() {
        if let Some(u) = updater(&st).filter(|u| u.pending() && !u.asked()) {
            st.note("アップデート：新しいバージョンのエンジンが起動できないため、前のバージョンに戻します");
            stop_child(&st); // 応えないまま動いているエンジン（runtime の中のファイルを使っていると戻せない）
            let why = msg.split_whitespace().collect::<Vec<_>>().join(" ");
            u.ask_roll_back(&why.chars().take(300).collect::<String>());
            if u.relaunch(&st.args) {
                app.exit(0);
                return;
            }
        }
    }
    fail(app, msg);
}

fn fail(app: &AppHandle, msg: String) {
    let app2 = app.clone();
    let mut title = String::new();
    if let Some(st) = app.try_state::<Arc<Shared>>() {
        st.note(&format!("止まりました: {}", msg.lines().next().unwrap_or("")));
        title = format!("{} が止まりました", st.app.title);
    }
    dlg(app, msg).title(title).kind(MessageDialogKind::Error).show(move |_| app2.exit(1));
}

/// エンジンを起動して画面を開き、止まるまで見守る
pub fn start_and_watch(app: AppHandle, st: Arc<Shared>) {
    while boot(&app, &st) && watch(&app, &st) {
        // 閉じたあと、エンジンが終わる途中で開き直された：もう一度起動する
        st.note("開き直されたため、もう一度エンジンを起動します");
    }
}

/// エンジンを起動して、応えるまで待つ（同じバージョンがもう動いていれば、それにつなぐ）。起動できなければ、知らせて終わる（false）
fn boot(app: &AppHandle, st: &Arc<Shared>) -> bool {
    let (def, port) = (st.app, st.port);
    let mut logp = st.work.join("last_run.log");
    let mut spawned = false;
    let mut found = ping(def, port);
    if found.is_none() && port_busy(port) {
        // ポートは使われているがエンジンが応えない：少し待つ（重い処理の最中のエンジンかもしれない）
        let t0 = Instant::now();
        while found.is_none() && port_busy(port) && t0.elapsed() < Duration::from_secs(12) {
            thread::sleep(Duration::from_millis(500));
            found = ping(def, port);
        }
        if found.is_none() && port_busy(port) {
            fail(app, format!(
                "このPCのポート {} を、ほかのアプリが使っています。\n\nほかのアプリ（または前に起動した {}）を終了してから、もう一度起動してください。",
                port, def.title
            ));
            return false;
        }
    }
    if found.map(|p| p.version == def.version).unwrap_or(false) {
        st.note("エンジンはもう動いています（つなぎます）");
    } else {
        // バージョンの違うエンジンが動いていれば、新しいエンジンが入れ替える
        match spawn_engine(st, false) {
            Ok((c, lp)) => {
                logp = lp;
                *st.child.lock().unwrap() = Some(c);
                spawned = true;
            }
            Err(e) => {
                engine_failed(app, e);
                return false;
            }
        }
    }
    let t0 = Instant::now();
    while !ping(def, port).map(|p| p.version == def.version || !spawned).unwrap_or(false) {
        if st.no_window() {
            stop_child(st); // ウィンドウを使わない形で起動し直す
            return false;
        }
        if let Some(code) = child_exit(st) {
            if !code.success() {
                thread::sleep(Duration::from_millis(300));
                engine_failed(app, format!("（終了コード {:?}）\n\n{}\n\n記録: {}", code.code(), log_tail(&logp), logp.display()));
                return false;
            }
            spawned = false; // 0 で終わった：同じバージョンがもう動いている（それにつなぐ）
            if !port_busy(port) {
                app.exit(0); // 動いているものも無い（--help など）
                return false;
            }
        }
        if t0.elapsed() > Duration::from_secs(120) {
            engine_failed(app, format!("エンジンが応えません（ポート {}）。\n\n{}\n\n記録: {}", port, log_tail(&logp), logp.display()));
            return false;
        }
        thread::sleep(Duration::from_millis(100));
    }
    st.note(if spawned { "エンジンが起動しました" } else { "エンジンにつながりました" });
    st.engine_up.store(true, Ordering::SeqCst);
    navigate(app, st);
    confirm_update(st);
    true
}

/// 自分が起動したエンジンが終わっていれば、その終了コード
fn child_exit(st: &Shared) -> Option<ExitStatus> {
    let mut g = st.child.lock().unwrap();
    let e = g.as_mut().and_then(|c| c.try_wait().ok().flatten());
    if e.is_some() {
        *g = None; // 終わったものは持ち続けない
    }
    e
}

fn stop_child(st: &Shared) {
    if let Some(mut c) = st.child.lock().unwrap().take() {
        let _ = c.kill();
        let _ = c.wait();
    }
}

/// エンジンを見守る。
///   止まったとき：きちんと終わった（鍵のファイルが消えている：画面の［終了］・新しいバージョンへの入れ替え）なら、このウィンドウも閉じる。
///   鍵が残ったまま止まった（異常終了）なら起動し直す。応えないがポートは使っている（重い処理の最中）なら待つ。
/// 戻り値：もう一度エンジンを起動するか（false は、このウィンドウも終わる）
fn watch(app: &AppHandle, st: &Arc<Shared>) -> bool {
    let (def, port) = (st.app, st.port);
    let mut misses = 0u32;
    let mut up_since = Instant::now();
    let mut need_nav = false; // 起動し直したが、まだ画面を開き直せていない
    let mut tip = String::new();
    loop {
        thread::sleep(Duration::from_secs(2));
        if st.no_window() {
            leave(st);
            return false;
        }
        if let Some(p) = ping(def, port) {
            misses = 0;
            if need_nav {
                need_nav = false;
                navigate(app, st);
            }
            if p.tip != tip {
                tip = p.tip;
                if let Some(t) = app.tray_by_id("main") {
                    let _ = t.set_tooltip(Some(st.tooltip(&tip)));
                }
            }
            if up_since.elapsed() > Duration::from_secs(600) {
                st.restarts.store(0, Ordering::SeqCst); // 10 分動き続けたら数え直す
            }
            // 閉じてしばらくたち、ほかの PC も見ていない：エンジンに終わってもらう
            if st.ends_on_close() && p.clients == 0 && st.closed_long() && !st.quitting.load(Ordering::SeqCst) {
                if let Some((200, _)) = post_quit(st, Duration::from_secs(5)) {
                    st.note("ウィンドウが閉じられたため終了します");
                    st.ending.store(true, Ordering::SeqCst);
                    st.quitting.store(true, Ordering::SeqCst);
                }
            }
            continue;
        }
        // 自分が起動したエンジンが終わったのはすぐ分かる。応えないだけのときは、しばらく待つ
        let exit = child_exit(st);
        misses += 1;
        if exit.is_none() && misses < 3 {
            continue;
        }
        let gone = exit.is_some() || (st.child.lock().unwrap().is_none() && !port_busy(port));
        if gone {
            st.engine_up.store(false, Ordering::SeqCst);
        }
        if st.quitting.load(Ordering::SeqCst) {
            if st.ending.swap(false, Ordering::SeqCst) && !st.closed.load(Ordering::SeqCst) {
                st.quitting.store(false, Ordering::SeqCst);
                return true;
            }
            app.exit(0);
            return false;
        }
        if !gone {
            if misses.is_multiple_of(15) {
                st.note("エンジンが応えません（動いてはいます。待ちます）");
            }
            continue;
        }
        // きちんと終わったか：自分が起動したエンジンは終了コードも、外で動いていたエンジンは鍵のファイルで見分ける
        if exit.map(|c| c.success()).unwrap_or(true) && !st.key_file().exists() {
            st.note("エンジンが終了しました（画面の［終了］など）");
            let up = st.dir.join("runtime_update");
            if up.join("relaunch").is_file() && up.join("ready.json").is_file() {
                let _ = fs::remove_file(up.join("relaunch"));
                st.note("アップデート：起動し直して入れ替えます");
                if let Some(u) = updater(st) {
                    u.relaunch(&st.args); // 新しいほうは、このウィンドウが閉じてから入れ替えて始まる
                }
            }
            app.exit(0);
            return false;
        }
        // 異常終了：起動し直す（続けて 10 回まで）
        let logp = st.work.join("last_run.log");
        let n = st.restarts.fetch_add(1, Ordering::SeqCst) + 1;
        st.note(&format!("エンジンが止まったため起動し直します（{} 回目）", n));
        if n > 10 {
            engine_failed(app, format!("エンジンが何度も止まりました。\n\n{}\n\n記録: {}", log_tail(&logp), logp.display()));
            return false;
        }
        match spawn_engine(st, false) {
            Ok((c, _)) => *st.child.lock().unwrap() = Some(c),
            Err(e) => {
                fail(app, e);
                return false;
            }
        }
        let t1 = Instant::now();
        while ping(def, port).is_none() && t1.elapsed() < Duration::from_secs(60) {
            thread::sleep(Duration::from_millis(300));
        }
        misses = 0;
        up_since = Instant::now();
        if ping(def, port).is_some() {
            st.engine_up.store(true, Ordering::SeqCst);
            navigate(app, st);
        } else {
            need_nav = true; // 応えたら開き直す
        }
    }
}

/// ウィンドウを使わない形で起動し直すために、エンジンに終わってもらう。断られたとき（受け取りの途中など）は動かしたままにする
/// （このあと起動するエンジンが、動いているエンジンの画面を Chrome / Edge で開く）
fn leave(st: &Shared) {
    let mut gone = st.child.lock().unwrap().is_none();
    if !matches!(post_quit(st, Duration::from_secs(5)), Some((200, _))) {
        return;
    }
    let t0 = Instant::now();
    while (!gone || port_busy(st.port)) && t0.elapsed() < Duration::from_secs(30) {
        thread::sleep(Duration::from_millis(200));
        gone = gone || child_exit(st).is_some();
    }
}

/// このウィンドウが終わるとき：エンジンがまだ動いていれば（Windows の終了・サインアウト）、後片付けして終わってもらう
pub fn on_exit(st: &Shared) {
    if !st.engine_up.load(Ordering::SeqCst) || st.quitting.swap(true, Ordering::SeqCst) {
        return;
    }
    st.note("終了します（Windows の終了・サインアウト）");
    if let Some((200, _)) = post_quit(st, Duration::from_secs(2)) {
        let t0 = Instant::now();
        while port_busy(st.port) && t0.elapsed() < Duration::from_secs(3) {
            thread::sleep(Duration::from_millis(100));
        }
    }
}

/// アップデートで入れ替えたあと：画面まで出たのを確かめてから、前の exe・runtime を片付ける
fn confirm_update(st: &Arc<Shared>) {
    let st = Arc::clone(st);
    if !updater(&st).map(|u| u.pending()).unwrap_or(false) {
        return;
    }
    let hidden = st.has_arg("--no-browser"); // 画面を自動で開かない起動：エンジンが応えれば、動いたとみなす
    thread::spawn(move || {
        let t0 = Instant::now();
        while !hidden && !st.ipc_seen.load(Ordering::SeqCst) {
            if t0.elapsed() > Duration::from_secs(120) {
                st.note("アップデート：画面が出たのを確かめられません（前のバージョンを残しておきます）");
                return;
            }
            thread::sleep(Duration::from_millis(500));
        }
        if let Some(u) = updater(&st) {
            u.confirm();
            st.note(&format!("アップデート：v{} が動いたので、前のバージョンを片付けました", st.app.version));
        }
    });
}

/// 画面を開く。ウィンドウを閉じているあいだは開かない（開いたときに読み込む）
pub fn navigate(app: &AppHandle, st: &Shared) {
    let t0 = Instant::now();
    let w = loop {
        if st.closed.load(Ordering::SeqCst) || st.no_window() {
            return;
        }
        match main_window(app) {
            Some(w) => break w,
            None if t0.elapsed() > Duration::from_secs(60) => return st.note("ウィンドウがまだできていません"),
            None => thread::sleep(Duration::from_millis(50)), // エンジンのほうが先に応えた：ウィンドウができるのを待つ
        }
    };
    match tauri::Url::parse(&st.url()) {
        Ok(u) => {
            if let Err(e) = w.navigate(u) {
                st.note(&format!("画面を開けません: {}", e));
            }
        }
        Err(e) => st.note(&format!("URL: {}", e)),
    }
}

// ---------------------------------------------------------------- ウィンドウを使わないとき（WebView2 が無い・古い・準備が終わらない・--browser default）
/// Chrome / Edge（または既定のブラウザ）で開き、エンジンが止まるまで待つ（エラーで止まったら知らせる）
pub fn fallback_run(st: &Shared) {
    let title = st.app.title;
    let (mut c, logp) = match spawn_engine(st, true) {
        Ok(x) => x,
        Err(e) => return plain_message(title, &e),
    };
    fallback_confirm(st);
    let code = match c.wait() {
        Ok(code) if !code.success() => code.code(),
        _ => return,
    };
    st.note(&format!("エンジンがエラーで止まりました（{:?}）", code));
    if let Some(u) = updater(st).filter(|u| u.pending() && !u.asked()) {
        u.ask_roll_back(&format!("エンジンがエラーで止まりました（{:?}）", code)); // 前のバージョンに戻して起動し直す
        if u.relaunch(&st.args) {
            return;
        }
    }
    plain_message(title, &format!("{} が止まりました（終了コード {:?}）。\n\n{}\n\n記録: {}", title, code, log_tail(&logp), logp.display()));
}

/// ウィンドウを使わずに動いているとき：画面をもう一度開く（もう1つ起動したエンジンは、動いているエンジンの画面を開いて終わる）
pub fn reopen(st: &Arc<Shared>) {
    let st = Arc::clone(st);
    thread::spawn(move || {
        if ping(st.app, st.port).is_some() {
            if let Ok((mut c, _)) = spawn_engine(&st, true) {
                let _ = c.wait();
            }
        }
    });
}

/// エンジンが応えたら、入れ替えたバージョンが動いたとみなす
fn fallback_confirm(st: &Shared) {
    let (app, port) = (st.app, st.port);
    if let Some(u) = updater(st).filter(|u| u.pending()) {
        thread::spawn(move || {
            for _ in 0..60 {
                thread::sleep(Duration::from_secs(2));
                if ping(app, port).map(|p| p.version == app.version).unwrap_or(false) {
                    u.confirm();
                    u.log(&format!("v{} が動いたので、前のバージョンを片付けました", app.version));
                    return;
                }
            }
        });
    }
}
