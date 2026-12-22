// PADDOCK の3つのアプリ（SCOUT・SADDLE・GATE）で共通のウィンドウ（Tauri）
//
// 中身（監視・受付・コピー・PowerPoint 操作など）は Python のエンジン（runtime\app\*.pyc）。
// このウィンドウがエンジンを起動し、その画面（http://127.0.0.1:<ポート>/）を表示する。
//   ・タスクバー右下のアイコン（画面を開く・終了。GATE は「常に最前面」も）
//   ・ウィンドウを閉じても裏で動く。SCOUT だけは、閉じてしばらくするとエンジンも終わる（ほかの PC が見ているあいだは続ける）
//   ・2回目の起動は、開いているウィンドウを前に出すだけ
//   ・WebView2 が無い・古い・準備が終わらない PC では、これまでの形（Chrome / Edge ＋エンジンのアイコン）で動かす
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Child;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU8, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tauri::menu::{CheckMenuItem, Menu, MenuItem, PredefinedMenuItem};
use tauri::tray::{MouseButton, MouseButtonState, TrayIconBuilder, TrayIconEvent};
use tauri::webview::{Color, PermissionKind, PermissionResponse};
use tauri::{AppHandle, Manager, RunEvent, State, WebviewUrl, WebviewWindow, WebviewWindowBuilder, WindowEvent};
use tauri_plugin_dialog::{DialogExt, MessageDialogBuilder, MessageDialogButtons, MessageDialogKind};

mod engine;
mod top;
mod update;

use engine::{http, ping, port_busy, wait_exit};
use update::{vt, Upd};

/// アプリごとの違い
pub struct AppDef {
    pub title: &'static str,    // ウィンドウの題（/api/ping の app と同じ）
    pub version: &'static str,  // エンジンと同じバージョン
    pub exe: &'static str,      // 配布する exe の名前
    pub core: &'static str,     // 同梱の Python（アプリ名のついたもの）
    pub pyc: &'static str,      // エンジン（runtime\app\）
    pub port: u16,
    pub home_env: &'static str, // exe の場所をエンジンに渡す環境変数
    pub data: &'static str,     // 設定・記録のフォルダの名前
    pub dark: bool,             // 起動中の画面を暗くする
    pub pin: bool,              // 「常に最前面」を使う
    pub notify: bool,           // 通知を出す（題に未読の数も出す）
    pub ends: bool,             // ウィンドウを閉じたら、しばらくして終わる
    pub quit_ask: Option<&'static str>, // アイコンの［終了］で聞く文（None：聞かずに終わる）
}

/// ウィンドウを閉じてから終わるまで（SCOUT）
const CLOSE_WAIT: Duration = Duration::from_secs(20);

/// ウィンドウの準備（WebView2）を待つ時間。過ぎたら、これまでの形（Chrome / Edge）で開く。
/// PC の電源を入れて初めての起動では 20 秒ほどかかることがあるので、長めにする
const WINDOW_WAIT: Duration = Duration::from_secs(60);

/// ウィンドウの状態（Shared の window）
const MAKING: u8 = 0;
const MADE: u8 = 1;
const GAVE_UP: u8 = 2; // 作れなかった：これまでの形で動かしている

pub(crate) struct Shared {
    app: &'static AppDef,
    args: Vec<OsString>, // 起動オプション（エンジンに渡す）
    dir: PathBuf,        // exe の場所（runtime フォルダの親）
    work: PathBuf,       // このウィンドウの記録・鍵の置き場所（ふつうは runtime）
    data: PathBuf,       // 設定・記録のフォルダ
    swap: bool,          // アップデートの入れ替えができる場所か
    port: u16,
    top: top::Top,
    closed: AtomicBool,                // ウィンドウを閉じている（画面を読み込んでいない）
    closed_at: Mutex<Option<Instant>>, // 閉じた時刻
    ending: AtomicBool,                // 閉じられたので、エンジンに終了を頼んだ
    window: AtomicU8,                  // ウィンドウの状態（MAKING・MADE・GAVE_UP）
    quitting: AtomicBool,
    engine_up: AtomicBool, // エンジンが応えている
    ipc_seen: AtomicBool,  // 画面が出た（画面から呼ばれた）
    restarts: AtomicU32,
    child: Mutex<Option<Child>>,
    log: Mutex<Option<File>>, // ウィンドウ側の記録（shell.log）
    splash: Mutex<Option<tauri::Url>>, // 起動中の画面の場所
    selftest: bool,
}

impl Shared {
    fn runtime(&self) -> PathBuf {
        self.dir.join("runtime")
    }
    fn key_file(&self) -> PathBuf {
        self.work.join("shell.key")
    }
    fn url(&self) -> String {
        format!("http://127.0.0.1:{}/", self.port)
    }
    fn has_arg(&self, name: &str) -> bool {
        self.args.iter().any(|a| a == name)
    }
    /// 閉じたら終わるか（画面を自動で開かない起動のときは、閉じても動かし続ける）
    fn ends_on_close(&self) -> bool {
        self.app.ends && !self.has_arg("--no-browser")
    }
    /// ウィンドウを作れず、これまでの形（Chrome / Edge）で動かしているか
    fn no_window(&self) -> bool {
        self.window.load(Ordering::SeqCst) == GAVE_UP
    }
    /// ウィンドウができた（MADE）・あきらめた（GAVE_UP）を決める。先に決まったほうだけが true
    fn settle(&self, to: u8) -> bool {
        self.window.compare_exchange(MAKING, to, Ordering::SeqCst, Ordering::SeqCst).is_ok()
    }
    fn closed_long(&self) -> bool {
        self.closed.load(Ordering::SeqCst)
            && self.closed_at.lock().ok().and_then(|g| g.map(|t| t.elapsed() > CLOSE_WAIT)).unwrap_or(false)
    }
    fn tooltip(&self, tip: &str) -> String {
        let tip = if tip.is_empty() { "動作中（ウィンドウを閉じても動いています）" } else { tip };
        let (mut out, mut n) = (String::new(), 0);
        for c in format!("{} v{}\n{}", self.app.title, self.app.version, tip).chars() {
            n += c.len_utf16();
            if n > 126 {
                break; // Windows が受け取れるのは 127 文字まで
            }
            out.push(c);
        }
        out
    }
    fn note(&self, msg: &str) {
        if let Ok(mut g) = self.log.lock() {
            if let Some(f) = g.as_mut() {
                let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default();
                let _ = writeln!(f, "[{}.{:03}] {}", t.as_secs(), t.subsec_millis(), msg);
                let _ = f.flush();
            }
        }
    }
    fn save_settings(&self) {
        let j = serde_json::json!({ "pinned": self.top.pinned.load(Ordering::SeqCst) });
        let _ = fs::write(self.work.join("shell.json"), j.to_string());
    }
}

/// 開発・試験用の環境変数（配布するもの＝release ビルドでは読まない）
pub(crate) fn dev_env(k: &str) -> Option<String> {
    if cfg!(debug_assertions) {
        std::env::var(k).ok()
    } else {
        None
    }
}

fn exe_dir() -> PathBuf {
    if let Some(d) = dev_env("PADDOCK_DIR") {
        return PathBuf::from(d); // 開発・試験用
    }
    std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(Path::to_path_buf))
        .unwrap_or_else(|| PathBuf::from("."))
}

/// 記録・鍵の置き場所と、設定・記録のフォルダ、アップデートの入れ替えができるか。
/// exe を NAS に置いて起動したとき・書き込めない場所のときは、このPCの中のフォルダを使い（エンジンの pick_data_dir と同じ場所）、
/// 入れ替えはしない（NAS に書かない。何台かで同じ exe を起動しても、鍵や記録がぶつからない）
fn places(def: &AppDef, dir: &Path) -> (PathBuf, PathBuf, bool) {
    if !on_network(dir) && writable(dir) {
        return (dir.join("runtime"), dir.join(def.data), dev_env("PADDOCK_DIR").is_none());
    }
    match std::env::var_os("LOCALAPPDATA") {
        Some(l) => {
            let d = PathBuf::from(l).join("SEVENTHWELL").join(def.data);
            (d.clone(), d, false)
        }
        None => (dir.join("runtime"), dir.join(def.data), false),
    }
}

fn writable(d: &Path) -> bool {
    let p = d.join(".probe");
    let ok = fs::write(&p, "ok").is_ok();
    let _ = fs::remove_file(&p);
    ok
}

fn on_network(p: &Path) -> bool {
    #[cfg(windows)]
    {
        use std::path::{Component, Prefix};
        match p.components().next() {
            Some(Component::Prefix(x)) => match x.kind() {
                Prefix::UNC(..) | Prefix::VerbatimUNC(..) => true,
                Prefix::Disk(d) | Prefix::VerbatimDisk(d) => {
                    let root = [d as u16, b':' as u16, b'\\' as u16, 0];
                    unsafe { windows_sys::Win32::Storage::FileSystem::GetDriveTypeW(root.as_ptr()) == 4 } // DRIVE_REMOTE
                }
                _ => false,
            },
            _ => false,
        }
    }
    #[cfg(not(windows))]
    {
        let _ = p;
        false
    }
}

/// アップデートの入れ替え
pub(crate) fn updater(st: &Shared) -> Option<Upd> {
    if !st.swap {
        return None;
    }
    let name = std::env::current_exe().ok()?.file_name()?.to_owned();
    Some(Upd::new(&st.dir, name, st.app.version, st.app.exe, st.app.pyc))
}

/// 起動オプションの --port（--port 8791 / --port=8791）
fn port_arg(args: &[OsString]) -> Option<u16> {
    let mut it = args.iter().map(|a| a.to_string_lossy());
    while let Some(a) = it.next() {
        if a == "--port" {
            return it.next()?.parse().ok();
        }
        if let Some(v) = a.strip_prefix("--port=") {
            return v.parse().ok();
        }
    }
    None
}

/// ウィンドウを使わずに開く指定（--browser default）か
fn wants_browser(args: &[OsString]) -> bool {
    let mut it = args.iter().map(|a| a.to_string_lossy());
    while let Some(a) = it.next() {
        if a == "--browser" {
            return it.next().map(|v| v != "app").unwrap_or(false);
        }
        if let Some(v) = a.strip_prefix("--browser=") {
            return v != "app";
        }
    }
    false
}

/// Tauri を使わずに知らせる（起動の前・WebView2 が無いとき）
pub(crate) fn plain_message(title: &str, msg: &str) {
    #[cfg(windows)]
    {
        use windows_sys::Win32::UI::WindowsAndMessaging::{MessageBoxW, MB_ICONWARNING, MB_OK, MB_SETFOREGROUND, MB_TOPMOST};
        let w = |s: &str| s.encode_utf16().chain(std::iter::once(0)).collect::<Vec<u16>>();
        let (t, m) = (w(title), w(msg));
        unsafe {
            MessageBoxW(std::ptr::null_mut(), m.as_ptr(), t.as_ptr(), MB_OK | MB_ICONWARNING | MB_SETFOREGROUND | MB_TOPMOST);
        }
    }
    #[cfg(not(windows))]
    eprintln!("{}: {}", title, msg);
}

// ---------------------------------------------------------------- ウィンドウ
pub(crate) fn main_window(app: &AppHandle) -> Option<WebviewWindow> {
    app.get_webview_window("main")
}

pub(crate) fn show_main(app: &AppHandle) {
    let Some(w) = main_window(app) else { return };
    let _ = w.unminimize();
    let _ = w.show();
    let _ = w.set_focus();
    let st = app.state::<Arc<Shared>>();
    if st.closed.swap(false, Ordering::SeqCst) {
        st.note("ウィンドウを開きました");
        // エンジンが終わる途中なら、見守りの処理がもう一度起動してから画面を開く
        if st.engine_up.load(Ordering::SeqCst) && !st.quitting.load(Ordering::SeqCst) {
            engine::navigate(app, &st);
        }
    }
}

/// 閉じた：隠す（エンジンは動き続ける）。閉じたら終わるアプリは、画面も閉じる（画面とつながっている数で、終わってよいかを見るため）
fn hide_main(window: &tauri::Window, st: &Shared) {
    let _ = window.hide();
    if !st.app.ends {
        return st.note("ウィンドウを隠しました（タスクバーのアイコンから開けます）");
    }
    st.note("ウィンドウを閉じました");
    if let Ok(mut g) = st.closed_at.lock() {
        *g = Some(Instant::now());
    }
    st.closed.store(true, Ordering::SeqCst);
    let splash = st.splash.lock().ok().and_then(|g| g.clone());
    if let (Some(w), Some(u)) = (main_window(window.app_handle()), splash) {
        let _ = w.navigate(u);
    }
}

/// 画面の記録（WebView2 のフォルダ）は、設定のフォルダの中に置く（フォルダの外に何も残さないため）。
/// None は Windows のユーザーごとのフォルダ
fn webview_dir(st: &Shared) -> Option<PathBuf> {
    if st.app.pin {
        return None; // GATE は v1.12 からユーザーごとのフォルダ（発表順などの表示の記録を、そのまま使う）
    }
    let d = st.data.join("webview");
    let _ = fs::create_dir_all(&d);
    writable(&d).then_some(d)
}

fn build_window(app: &tauri::App, st: &Arc<Shared>) -> tauri::Result<()> {
    match dev_env("PADDOCK_WINDOW").as_deref() {
        Some("err") => return Err(tauri::Error::WebviewNotFound), // 開発・試験用：作れないとき
        Some("hang") => thread::sleep(WINDOW_WAIT * 3),           // 開発・試験用：準備が終わらないとき
        _ => {}
    }
    let def = st.app;
    // 起動中の画面：アプリの名前と明るさを渡す
    let splash = format!("index.html?{}{}", def.title.replace(' ', "%20"), if def.dark { "" } else { "&light" });
    let bg = if def.dark { Color(8, 9, 10, 255) } else { Color(243, 243, 241, 255) };
    let mut b = WebviewWindowBuilder::new(app, "main", WebviewUrl::App(splash.into()))
        .title(def.title)
        .inner_size(1400.0, 900.0)
        .min_inner_size(960.0, 600.0)
        .background_color(bg)
        .disable_drag_drop_handler() // 画面へのドロップ・並べ替えを、画面の側で受け取る
        .always_on_top(st.top.pinned.load(Ordering::SeqCst))
        .visible(!st.closed.load(Ordering::SeqCst));
    if !def.pin {
        b = b.zoom_hotkeys_enabled(true); // Ctrl と ＋・－ で表示の大きさを変えられる（ブラウザで開いていたときと同じ）
    }
    if def.notify {
        b = b
            .on_permission_request(|_, k| match k {
                PermissionKind::Notifications => PermissionResponse::Allow,
                _ => PermissionResponse::Default,
            })
            .on_document_title_changed(|w, t| {
                let _ = w.set_title(&t); // 未読の数・新着の点滅
            });
    }
    if let Some(d) = webview_dir(st) {
        b = b.data_directory(d);
    }
    let w = b.build()?;
    if let (Ok(mut g), Ok(u)) = (st.splash.lock(), w.url()) {
        *g = Some(u);
    }
    // 画面が小さい PC（1366×768 など）では、はみ出さない大きさにして真ん中へ（隣の画面＝プロジェクターにかからないように）
    if let Ok(Some(m)) = w.current_monitor() {
        let sf = m.scale_factor();
        let wa = m.work_area(); // タスクバーを除いた広さ
        let (mw, mh) = (wa.size.width as f64 / sf, wa.size.height as f64 / sf);
        if mw < 1440.0 || mh < 930.0 {
            let (nw, nh) = ((mw * 0.94).max(640.0).min(mw), (mh * 0.94).max(480.0).min(mh));
            let _ = w.set_min_size(Some(tauri::LogicalSize::new(nw.min(960.0), nh.min(600.0))));
            let _ = w.set_size(tauri::LogicalSize::new(nw, nh));
            let _ = w.center();
        }
    }
    if !st.closed.load(Ordering::SeqCst) {
        let _ = w.set_focus();
    }
    Ok(())
}

/// ウィンドウを出せなかった：エンジンに終わってもらい、これまでの形（Chrome / Edge）で動かし直す。
/// エンジンが終わるまで、このプロセスも残る
fn without_window(st: &Shared, why: &str, watcher: thread::JoinHandle<()>) {
    st.note(&format!("ウィンドウを出せませんでした（{}）。これまでの形（Chrome / Edge）で起動します", why));
    hide_own_windows();
    let _ = watcher.join(); // エンジンが終わるのを待つ（見守りの処理が終わらせる）
    engine::fallback_run(st);
    std::process::exit(0);
}

/// このプロセスのウィンドウを隠す（準備が終わらないウィンドウは、閉じるボタンも効かないため）
fn hide_own_windows() {
    #[cfg(windows)]
    {
        use windows_sys::core::BOOL;
        use windows_sys::Win32::Foundation::{HWND, LPARAM};
        use windows_sys::Win32::UI::WindowsAndMessaging::{EnumWindows, GetWindowThreadProcessId, IsWindowVisible, ShowWindowAsync, SW_HIDE};
        unsafe extern "system" fn hide(h: HWND, _: LPARAM) -> BOOL {
            let mut pid = 0;
            GetWindowThreadProcessId(h, &mut pid);
            if pid == std::process::id() && IsWindowVisible(h) != 0 {
                ShowWindowAsync(h, SW_HIDE);
            }
            1
        }
        unsafe { EnumWindows(Some(hide), 0) };
    }
}

/// タスクバー右下のアイコン
fn build_tray(app: &tauri::App, st: &Arc<Shared>) -> tauri::Result<()> {
    let def = st.app;
    let title = MenuItem::with_id(app, "title", format!("{} v{}（動作中）", def.title, def.version), false, None::<&str>)?;
    let sep = PredefinedMenuItem::separator(app)?;
    let open = MenuItem::with_id(app, "open", "画面を開く", true, None::<&str>)?;
    let quit = MenuItem::with_id(app, "quit", "終了", true, None::<&str>)?;
    let menu = Menu::with_items(app, &[&title, &sep, &open])?;
    if def.pin {
        let pin = CheckMenuItem::with_id(app, "pin", "常に最前面", true, st.top.pinned.load(Ordering::SeqCst), None::<&str>)?;
        menu.append(&pin)?;
        app.manage(top::PinItem(pin));
    }
    menu.append(&quit)?;
    let mut tb = TrayIconBuilder::with_id("main")
        .tooltip(st.tooltip("起動しています…"))
        .menu(&menu)
        .show_menu_on_left_click(false)
        .on_menu_event(|app, ev| match ev.id().as_ref() {
            "open" => show_main(app),
            "pin" => top::toggle_pinned(app),
            "quit" => ask_quit(app),
            _ => {}
        })
        .on_tray_icon_event(|tray, ev| {
            if let TrayIconEvent::Click { button: MouseButton::Left, button_state: MouseButtonState::Up, .. } = ev {
                show_main(tray.app_handle());
            }
        });
    if let Some(icon) = app.default_window_icon() {
        tb = tb.icon(icon.clone());
    }
    tb.build(app)?;
    Ok(())
}

// ---------------------------------------------------------------- 画面から呼ぶ
/// 画面が出た（画面の読み込みが終わったとき）
#[tauri::command]
fn ready(app: AppHandle, st: State<'_, Arc<Shared>>) {
    if !st.ipc_seen.swap(true, Ordering::SeqCst) {
        st.note("画面とつながりました（ipc）");
        if st.selftest && st.app.pin {
            let st = Arc::clone(&st);
            thread::spawn(move || top::selftest(app, st));
        }
    }
}

/// 通知をクリックした：ウィンドウを前に出す
#[tauri::command]
fn show(app: AppHandle) {
    show_main(&app);
}

// ---------------------------------------------------------------- 終了
/// 知らせるウィンドウ（メインのウィンドウの上に出す。隠れていたら先に出す）
pub(crate) fn dlg(app: &AppHandle, msg: impl Into<String>) -> MessageDialogBuilder<tauri::Wry> {
    show_main(app);
    let b = app.dialog().message(msg);
    match main_window(app) {
        Some(w) => b.parent(&w),
        None => b,
    }
}

fn ask_quit(app: &AppHandle) {
    let def = app.state::<Arc<Shared>>().app;
    let app2 = app.clone();
    let Some(msg) = def.quit_ask else {
        thread::spawn(move || do_quit(app2));
        return;
    };
    dlg(app, msg)
        .title(format!("{} を終了しますか？", def.title))
        .kind(MessageDialogKind::Warning)
        .buttons(MessageDialogButtons::OkCancelCustom("終了".into(), "キャンセル".into()))
        .show(move |ok| {
            if ok {
                thread::spawn(move || do_quit(app2));
            }
        });
}

/// エンジンに終了を頼む（このPCの鍵を付けて）
pub(crate) fn post_quit(st: &Shared, limit: Duration) -> Option<(u16, String)> {
    let key = fs::read_to_string(st.key_file()).unwrap_or_default();
    http(st.port, "POST", "/api/shell/quit", &[("X-SW-Shell", key.trim())], limit)
}

/// エンジンの返事の error の文
fn error_of(body: String) -> String {
    serde_json::from_str::<serde_json::Value>(&body)
        .ok()
        .and_then(|v| v.get("error").and_then(|e| e.as_str()).map(String::from))
        .unwrap_or(body)
}

fn do_quit(app: AppHandle) {
    let st = app.state::<Arc<Shared>>().inner().clone();
    let title = st.app.title;
    match post_quit(&st, Duration::from_secs(5)) {
        Some((200, _)) => {
            st.quitting.store(true, Ordering::SeqCst);
            st.note("終了：エンジンに終了を頼みました");
        }
        Some((409, body)) => {
            dlg(&app, error_of(body)).title(title).kind(MessageDialogKind::Info).show(|_| {});
            return;
        }
        None if ping(st.app, st.port).is_none() => {
            st.quitting.store(true, Ordering::SeqCst); // エンジンがもう止まっている
        }
        other => {
            st.note(&format!("終了を頼めませんでした: {:?}", other.map(|x| x.0)));
            dlg(&app, "終了できませんでした。画面の［終了］（電源のボタン）で終了してください。")
                .title(title)
                .kind(MessageDialogKind::Warning)
                .show(|_| {});
            return;
        }
    }
    // エンジンが止まるのを待ってから閉じる（最大 15 秒）
    let t0 = Instant::now();
    while t0.elapsed() < Duration::from_secs(15) && port_busy(st.port) {
        thread::sleep(Duration::from_millis(300));
    }
    if port_busy(st.port) {
        // まだ終わっていない（コピーの片付けなど）：ウィンドウは閉じずに待つ（エンジンが止まったら見守りの処理が閉じる）
        st.note("終了：エンジンがまだ動いています。止まるまで待ちます");
        return;
    }
    app.exit(0);
}

// ---------------------------------------------------------------- 起動
/// アップデートの入れ替え・戻し。true：別の exe を起動したので、この exe は終わる
fn swap_if_ready(st: &Shared) -> bool {
    let Some(u) = updater(st) else { return false };
    if let Some(why) = u.begin() {
        // 入れ替えたばかりのこのバージョンが動かなかった：前のバージョンに戻して起動する
        if u.swap_back(st.app.version, &why) && u.relaunch(&st.args) {
            return true;
        }
    }
    let Some(v) = u.apply() else { return false };
    if u.relaunch_new(&st.args, Duration::from_secs(20)) {
        return true; // 新しいバージョンが始まった
    }
    // 新しい exe を起動できない（ウイルス対策ソフトに止められた など）：前のものに戻して、このまま起動を続ける
    if u.swap_back(&v, "新しい exe を起動できませんでした") {
        return false;
    }
    plain_message(st.app.title, &format!("新しいバージョン（v{}）に入れ替えましたが、起動できませんでした。\nもう一度 {} を起動してください。", v, st.app.exe));
    true
}

/// 別のバージョンが動いているとき：前のバージョンなら先に終わってもらう（前のバージョンのウィンドウもいっしょに閉じる）。
/// 新しいバージョンなら、この古いバージョンは起動しない。戻り値：起動を続けてよいか
fn take_over(st: &Shared) -> bool {
    let (title, port, ver) = (st.app.title, st.port, st.app.version);
    let Some(p) = ping(st.app, port) else { return true };
    if p.version == ver {
        return true;
    }
    if vt(&p.version) > vt(ver) {
        plain_message(title, &format!("新しいバージョン（v{}）が動いています。この古いバージョン（v{}）は起動しません。\n新しいバージョンの {} を使ってください。", p.version, ver, st.app.exe));
        return false;
    }
    st.note(&format!("別のバージョン（v{}）が動いているため入れ替えます", p.version));
    match http(port, "POST", "/api/handover", &[("X-SW-Handover", ver)], Duration::from_secs(5)) {
        Some((200, _)) => {
            let t0 = Instant::now();
            while port_busy(port) && t0.elapsed() < Duration::from_secs(40) {
                thread::sleep(Duration::from_millis(300));
            }
            if port_busy(port) {
                plain_message(title, &format!("前のバージョン（v{}）が終わりません。\nタスクバー右下のアイコン（または前のバージョンの画面の［終了］）で終了してから、もう一度起動してください。", p.version));
                return false;
            }
            wait_exit(p.ppid, Duration::from_secs(30)); // 前のバージョンのウィンドウが閉じるのを待つ（同じものが2つにならないように）
            true
        }
        Some((409, body)) => {
            plain_message(title, &format!("前のバージョン（v{}）が動いているため、入れ替えられませんでした。\n{}", p.version, error_of(body)));
            false
        }
        _ => {
            plain_message(title, &format!("{} の前のバージョン（v{}）が裏で動いています。\n前のバージョンの画面の［終了］（電源のボタン）で終了してから、もう一度起動してください。", title, p.version));
            false
        }
    }
}

/// ウィンドウの表示に使う部品（WebView2）が使えるか。通知を出すアプリは、通知に対応したバージョン（128）から
fn webview_ok(def: &AppDef) -> bool {
    #[cfg(windows)]
    {
        let major = tauri::webview_version().ok().and_then(|v| v.split('.').next()?.parse::<u32>().ok());
        major.is_some_and(|m| !def.notify || m >= 128)
    }
    #[cfg(not(windows))]
    {
        let _ = def;
        true
    }
}

/// 思わぬ止まり方をしたときも記録に残す
fn log_panics(path: PathBuf) {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(&path) {
            let _ = writeln!(f, "[panic] {}", info);
        }
        prev(info);
    }));
}

/// 起動できない exe を起動しようとしたとき（入れ替えた exe が壊れている など）に、Windows の確認の画面が出て止まらないようにする
/// （エラーとして受け取り、前のバージョンに戻す）
fn no_error_box() {
    #[cfg(windows)]
    unsafe {
        use windows_sys::Win32::System::Diagnostics::Debug::{SetErrorMode, SEM_FAILCRITICALERRORS};
        SetErrorMode(SEM_FAILCRITICALERRORS);
    }
}

pub fn run(def: &'static AppDef, mut context: tauri::Context) {
    no_error_box();
    let dir = exe_dir();
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    let port = port_arg(&args).or_else(|| dev_env("PADDOCK_PORT").and_then(|p| p.parse().ok())).unwrap_or(def.port);
    let (work, data, swap) = places(def, &dir);
    let pinned = def.pin
        && fs::read_to_string(work.join("shell.json"))
            .or_else(|_| fs::read_to_string(dir.join("runtime").join("shell.json")))
            .ok()
            .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
            .and_then(|v| v.get("pinned").and_then(|b| b.as_bool()))
            .unwrap_or(true); // 既定：常に最前面
    let mut st = Shared {
        app: def,
        dir,
        work,
        data,
        swap,
        port,
        top: top::Top::new(pinned),
        closed: AtomicBool::new(args.iter().any(|a| a == "--no-browser")), // 画面を自動で開かない：アイコンだけで始める
        closed_at: Mutex::new(None),
        ending: AtomicBool::new(false),
        window: AtomicU8::new(MAKING),
        quitting: AtomicBool::new(false),
        engine_up: AtomicBool::new(false),
        ipc_seen: AtomicBool::new(false),
        restarts: AtomicU32::new(0),
        child: Mutex::new(None),
        log: Mutex::new(None),
        splash: Mutex::new(None),
        selftest: std::env::var("PADDOCK_SELFTEST").map(|v| v == "1").unwrap_or(false),
        args,
    };
    if let Some(pid) = std::env::var("PADDOCK_WAIT_PID").ok().and_then(|p| p.parse::<u32>().ok()) {
        // アップデートで起動し直したとき：始まったことを知らせて、前のウィンドウが閉じるのを待つ
        if let Some(u) = updater(&st) {
            u.alive();
        }
        wait_exit(pid, Duration::from_secs(30));
    }
    // エンジンが動いていないときだけ（ウィンドウを閉じても、裏でコピー中のことがある）
    if !port_busy(port) && swap_if_ready(&st) {
        return;
    }
    if let Err(e) = engine::files(&st) {
        return plain_message(def.title, &e); // ZIP の中から起動した など（何も書かずに終わる）
    }
    let _ = fs::create_dir_all(&st.work);
    let logp = st.work.join("shell.log");
    st.log = Mutex::new(OpenOptions::new().create(true).append(true).open(&logp).ok());
    log_panics(logp);
    let st = Arc::new(st);
    st.note(&format!("{} v{} 起動（ポート {}）", def.title, def.version, port));

    let browser = wants_browser(&st.args);
    if browser || !webview_ok(def) {
        if !browser {
            st.note(&format!("WebView2 が無い・古いため、これまでの形（Chrome / Edge）で起動します（{:?}）", tauri::webview_version()));
        }
        // すでに動いていれば、エンジンが自分で画面を開いて終わる
        return engine::fallback_run(&st);
    }
    if !take_over(&st) {
        return;
    }
    if port != def.port {
        // ポートを変えたもう1つは、別のアプリとして動かす（1つ目のウィンドウを前に出すだけにならないように）
        let id = format!("{}.p{}", context.config().identifier, port);
        context.config_mut().identifier = id;
    }

    let st2 = Arc::clone(&st);
    let built = tauri::Builder::default()
        .plugin(tauri_plugin_single_instance::init(|app, _argv, _cwd| {
            let st = app.state::<Arc<Shared>>();
            if st.no_window() {
                engine::reopen(&st);
            } else {
                show_main(app);
            }
        }))
        .plugin(tauri_plugin_dialog::init())
        .manage(Arc::clone(&st))
        .invoke_handler(tauri::generate_handler![
            ready,
            show,
            top::slide_opening,
            top::slide_open_failed,
            top::get_pinned,
            top::set_pinned
        ])
        .setup(move |app| {
            // エンジンの起動は、ウィンドウを作るのを待たずに始める
            let (handle, s) = (app.handle().clone(), Arc::clone(&st2));
            let watcher = thread::spawn(move || engine::start_and_watch(handle, s));
            // ウィンドウを作れない・いつまでも準備が終わらない（WebView2 が壊れている など）ときは、これまでの形で動かし直す
            let (tx, rx) = mpsc::channel();
            let s = Arc::clone(&st2);
            thread::spawn(move || {
                let why = match rx.recv_timeout(WINDOW_WAIT) {
                    Ok(None) => return, // できた
                    Ok(Some(e)) => e,
                    Err(_) => format!("{} 秒たっても準備が終わりません", WINDOW_WAIT.as_secs()),
                };
                if s.settle(GAVE_UP) {
                    without_window(&s, &why, watcher);
                }
            });
            let made = build_window(app, &st2);
            let ok = made.is_ok() && st2.settle(MADE);
            let _ = tx.send(made.err().map(|e| e.to_string()));
            if !ok {
                if let Some(w) = main_window(app.handle()) {
                    let _ = w.hide(); // あきらめたあとにできた：もう Chrome / Edge で開いている
                }
                return Ok(());
            }
            st2.note("ウィンドウができました");
            build_tray(app, &st2)?;
            if st2.app.pin {
                let (handle, s) = (app.handle().clone(), Arc::clone(&st2));
                thread::spawn(move || top::top_loop(handle, s));
            }
            Ok(())
        })
        .on_window_event(|window, event| {
            let st = window.state::<Arc<Shared>>();
            match event {
                WindowEvent::CloseRequested { api, .. } if !st.quitting.load(Ordering::SeqCst) => {
                    api.prevent_close();
                    hide_main(window, &st);
                }
                WindowEvent::Focused(_) => top::on_focus(&st, window, event),
                _ => {}
            }
        })
        .build(context);
    match built {
        Ok(app) => app.run(move |_, ev| {
            if let RunEvent::Exit = ev {
                engine::on_exit(&st);
            }
        }),
        Err(e) => {
            st.note(&format!("ウィンドウの準備ができませんでした（{}）。これまでの形で起動します", e));
            engine::fallback_run(&st);
        }
    }
}
