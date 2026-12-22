// 常に最前面（GATE だけ）
//   ・スライド・ファイルを開くときは外し、開いたウィンドウを前に出せるようにする。GATE に戻ると戻す
//   ・同じ画面に全画面のウィンドウ（スライドショーなど）があるあいだは、最前面をやめて後ろへ回る
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use tauri::menu::CheckMenuItem;
use tauri::{AppHandle, Manager, State, WebviewWindow, WindowEvent};

use crate::{main_window, Shared};

#[derive(Default)]
pub struct Top {
    pub pinned: AtomicBool,             // 常に最前面（設定）
    dropped: AtomicBool,                // 開くために一時的に最前面を外している
    blurred: AtomicBool,                // 外したあと、ほかのウィンドウに移った
    applied: AtomicBool,                // いま実際に最前面にしているか
    suppressed: AtomicBool,             // 全画面のウィンドウのために、最前面をやめている
    dropped_at: Mutex<Option<Instant>>, // 最前面を外した時刻
}

impl Top {
    pub fn new(pinned: bool) -> Top {
        Top { pinned: AtomicBool::new(pinned), applied: AtomicBool::new(pinned), ..Default::default() }
    }
}

/// タスクバーのアイコンのメニューの「常に最前面」
pub struct PinItem(pub CheckMenuItem<tauri::Wry>);

const DROP_LIMIT: Duration = Duration::from_secs(20); // 外したあと、この時間で最前面に戻す
pub const DROP_GRACE: Duration = Duration::from_secs(8); // 外した直後は、GATE に戻っても最前面にしない（開いたウィンドウが出てくるまで）

/// 最前面にしてよいか：設定がオン・開いている最中でない・同じ画面に全画面のウィンドウが無い
fn want_top(st: &Shared, hwnd: isize) -> (bool, isize) {
    if !st.top.pinned.load(Ordering::SeqCst) || st.top.dropped.load(Ordering::SeqCst) {
        return (false, 0);
    }
    let fs = fullscreen_beside(hwnd);
    (fs == 0, fs)
}

fn hwnd_of(w: &tauri::Window) -> isize {
    #[cfg(windows)]
    {
        w.hwnd().map(|h| h.0 as isize).unwrap_or(0)
    }
    #[cfg(not(windows))]
    {
        let _ = w;
        0
    }
}

/// いま実際に最前面か（Windows ではウィンドウの状態をじかに読む。ずれても次の見直しで直る）
fn is_top(st: &Shared, w: &tauri::Window) -> bool {
    #[cfg(windows)]
    {
        let _ = st;
        let h = hwnd_of(w);
        h != 0 && topmost(h)
    }
    #[cfg(not(windows))]
    {
        let _ = w;
        st.top.applied.load(Ordering::SeqCst)
    }
}

#[cfg(windows)]
fn topmost(h: isize) -> bool {
    use windows_sys::Win32::UI::WindowsAndMessaging::{GetWindowLongPtrW, GWL_EXSTYLE, WS_EX_TOPMOST};
    unsafe { (GetWindowLongPtrW(h as _, GWL_EXSTYLE) as u32 & WS_EX_TOPMOST) != 0 }
}

/// 最前面を、あるべき状態にそろえる（メインのスレッドで呼ぶ）
fn refresh_top(st: &Shared, w: &tauri::Window) {
    let h = hwnd_of(w);
    let (on, fs) = want_top(st, h);
    if is_top(st, w) != on {
        let _ = w.set_always_on_top(on);
    }
    // 全画面のウィンドウが出たとき（1回だけ）：GATE をその下へ回す（最前面をやめただけでは、スライドショーの上に残るため）
    let sup = fs != 0;
    if sup && !st.top.suppressed.swap(true, Ordering::SeqCst) {
        st.note("全画面のウィンドウがあるため、最前面をやめて後ろへ回します");
        place_below(h, fs);
    } else if !sup {
        st.top.suppressed.store(false, Ordering::SeqCst);
    }
    st.top.applied.store(on, Ordering::SeqCst);
}

#[cfg(windows)]
fn place_below(gate: isize, other: isize) {
    use windows_sys::Win32::UI::WindowsAndMessaging::{SetWindowPos, SWP_NOACTIVATE, SWP_NOMOVE, SWP_NOSIZE};
    if gate != 0 && other != 0 {
        unsafe {
            SetWindowPos(gate as _, other as _, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        }
    }
}

#[cfg(not(windows))]
fn place_below(_gate: isize, _other: isize) {}

/// GATE と同じ画面に、全画面のウィンドウ（PowerPoint のスライドショー・動画の全画面など）があるか（あればそのウィンドウ、無ければ 0）。
/// あれば最前面にしない（演者が自分で始めたスライドショーの上にも GATE を重ねない）
#[cfg(windows)]
fn fullscreen_beside(gate: isize) -> isize {
    use windows_sys::core::BOOL;
    use windows_sys::Win32::Foundation::{HWND, LPARAM, RECT};
    use windows_sys::Win32::Graphics::Dwm::{DwmGetWindowAttribute, DWMWA_CLOAKED};
    use windows_sys::Win32::Graphics::Gdi::{GetMonitorInfoW, MonitorFromWindow, MONITORINFO, MONITOR_DEFAULTTONEAREST};
    use windows_sys::Win32::UI::WindowsAndMessaging::*;
    if gate == 0 {
        return 0;
    }
    struct Ctx {
        gate: isize,
        grect: RECT,
        found: isize,
    }
    unsafe extern "system" fn cb(h: HWND, l: LPARAM) -> BOOL {
        let c = &mut *(l as *mut Ctx);
        if h as isize == c.gate || IsWindowVisible(h) == 0 || IsIconic(h) != 0 {
            return 1;
        }
        let ex = GetWindowLongPtrW(h, GWL_EXSTYLE) as u32;
        if ex & (WS_EX_TOOLWINDOW | WS_EX_TRANSPARENT) != 0 {
            return 1; // 重ね表示の道具（録画・オーバーレイなど）は数えない
        }
        let mut cloaked: u32 = 0;
        if DwmGetWindowAttribute(h, DWMWA_CLOAKED as u32, &mut cloaked as *mut u32 as *mut _, 4) == 0 && cloaked != 0 {
            return 1; // 見えていない（別の仮想デスクトップなど）
        }
        let mut cls = [0u16; 64];
        let n = GetClassNameW(h, cls.as_mut_ptr(), 64);
        let name = String::from_utf16_lossy(&cls[..n.max(0) as usize]);
        if matches!(name.as_str(), "Progman" | "WorkerW" | "Shell_TrayWnd" | "Shell_SecondaryTrayWnd") {
            return 1; // デスクトップ・タスクバー
        }
        let style = GetWindowLongPtrW(h, GWL_STYLE) as u32;
        if IsZoomed(h) != 0 && style & WS_CAPTION == WS_CAPTION {
            return 1; // 最大化しただけの普通のウィンドウ（編集中の PowerPoint・Explorer など）
        }
        let mut r: RECT = std::mem::zeroed();
        if GetWindowRect(h, &mut r) == 0 {
            return 1;
        }
        // そのウィンドウのある画面を、まるごと覆っているか
        let mut mi: MONITORINFO = std::mem::zeroed();
        mi.cbSize = std::mem::size_of::<MONITORINFO>() as u32;
        if GetMonitorInfoW(MonitorFromWindow(h, MONITOR_DEFAULTTONEAREST), &mut mi) == 0 {
            return 1;
        }
        let m = mi.rcMonitor;
        if !(r.left <= m.left && r.top <= m.top && r.right >= m.right && r.bottom >= m.bottom) {
            return 1;
        }
        // その画面と GATE のウィンドウが重なっているか（GATE が2つの画面にまたがっていても見つける）
        let g = &c.grect;
        if g.left < m.right && g.right > m.left && g.top < m.bottom && g.bottom > m.top {
            c.found = h as isize;
            return 0;
        }
        1
    }
    unsafe {
        let mut grect: RECT = std::mem::zeroed();
        if GetWindowRect(gate as HWND, &mut grect) == 0 {
            return 0;
        }
        let mut c = Ctx { gate, grect, found: 0 };
        EnumWindows(Some(cb), &mut c as *mut Ctx as LPARAM);
        c.found
    }
}

#[cfg(not(windows))]
fn fullscreen_beside(_gate: isize) -> isize {
    0
}

/// 最前面の状態を 1 秒ごとに見直す（全画面のウィンドウが出た・消えた）。そろえるのはメインのスレッドで
/// （開く前の「外す」・設定の切り替え・フォーカスの処理と順番がずれないように）
pub fn top_loop(app: AppHandle, st: Arc<Shared>) {
    loop {
        thread::sleep(Duration::from_secs(1));
        let (a, s2) = (app.clone(), Arc::clone(&st));
        let _ = app.run_on_main_thread(move || {
            if let Some(w) = main_window(&a) {
                // 外したまま GATE に戻らなかった（ほかの PC からの操作で開いた など）：しばらくしたら戻す
                let late = s2.top.dropped_at.lock().ok().and_then(|g| g.map(|t| t.elapsed() > DROP_LIMIT)).unwrap_or(false);
                if s2.top.dropped.load(Ordering::SeqCst) && late {
                    s2.note("最前面に戻します（開いてからしばらくたったため）");
                    restore_pin(&s2, &w);
                } else {
                    refresh_top(&s2, &w.as_ref().window());
                }
            }
        });
    }
}

/// 開く前：常に最前面を外し、エンジン（別のプロセス）が開いたウィンドウを前に出せるようにする
fn drop_for_open(st: &Shared, w: &WebviewWindow) {
    if st.top.pinned.load(Ordering::SeqCst) {
        st.top.dropped.store(true, Ordering::SeqCst);
        // GATE が前にいないときに開いた（ほかの PC からの操作など）：もう「ほかのウィンドウに移った」とみなす
        st.top.blurred.store(!w.is_focused().unwrap_or(true), Ordering::SeqCst);
        if let Ok(mut g) = st.top.dropped_at.lock() {
            *g = Some(Instant::now());
        }
        let _ = w.set_always_on_top(false);
    }
    #[cfg(windows)]
    unsafe {
        // いま前にいるのはこのウィンドウなので、ほかのプロセスが前に出ることを許せる
        windows_sys::Win32::UI::WindowsAndMessaging::AllowSetForegroundWindow(u32::MAX); // ASFW_ANY
    }
}

fn restore_pin(st: &Shared, w: &WebviewWindow) {
    forget_drop(st);
    refresh_top(st, &w.as_ref().window());
}

fn forget_drop(st: &Shared) {
    st.top.dropped.store(false, Ordering::SeqCst);
    st.top.blurred.store(false, Ordering::SeqCst);
    if let Ok(mut g) = st.top.dropped_at.lock() {
        *g = None;
    }
}

/// ウィンドウから離れた・戻った
pub fn on_focus(st: &Shared, w: &tauri::Window, event: &WindowEvent) {
    if !st.top.dropped.load(Ordering::SeqCst) {
        return;
    }
    match event {
        WindowEvent::Focused(false) => st.top.blurred.store(true, Ordering::SeqCst),
        WindowEvent::Focused(true) => {
            // 開いたスライドから GATE に戻った → 常に最前面に戻す
            let early = st.top.dropped_at.lock().ok().and_then(|g| g.map(|t| t.elapsed() < DROP_GRACE)).unwrap_or(false);
            if st.top.blurred.load(Ordering::SeqCst) && !early {
                forget_drop(st);
                refresh_top(st, w);
            }
        }
        _ => {}
    }
}

/// タスクバーのアイコンのメニューから切り替えた：画面のボタンにも反映させる
pub fn toggle_pinned(app: &AppHandle) {
    let st = app.state::<Arc<Shared>>();
    let on = !st.top.pinned.load(Ordering::SeqCst);
    set_pinned(on, app.clone(), st);
    if let Some(w) = main_window(app) {
        let _ = w.eval("window.dispatchEvent(new Event('paddock-pin'))");
    }
}

// ---------------------------------------------------------------- 画面から呼ぶ
#[tauri::command]
pub fn slide_opening(window: WebviewWindow, st: State<'_, Arc<Shared>>) {
    st.note("open: 最前面を外す");
    drop_for_open(&st, &window);
}

/// 開けなかったとき：すぐ最前面に戻す
#[tauri::command]
pub fn slide_open_failed(window: WebviewWindow, st: State<'_, Arc<Shared>>) {
    if st.top.dropped.load(Ordering::SeqCst) {
        restore_pin(&st, &window);
    }
}

#[tauri::command]
pub fn get_pinned(st: State<'_, Arc<Shared>>) -> bool {
    st.top.pinned.load(Ordering::SeqCst)
}

#[tauri::command]
pub fn set_pinned(on: bool, app: AppHandle, st: State<'_, Arc<Shared>>) -> bool {
    let st: Arc<Shared> = Arc::clone(&st);
    st.top.pinned.store(on, Ordering::SeqCst);
    st.top.dropped.store(false, Ordering::SeqCst);
    st.save_settings();
    let (a, s2) = (app.clone(), Arc::clone(&st));
    let _ = app.run_on_main_thread(move || {
        if let Some(w) = main_window(&a) {
            refresh_top(&s2, &w.as_ref().window());
        }
    });
    if let Some(item) = app.try_state::<PinItem>() {
        let _ = item.0.set_checked(on);
    }
    on
}

// ---------------------------------------------------------------- 試験（PADDOCK_SELFTEST=1）：Windows の CI で確かめる
pub fn selftest(app: AppHandle, st: Arc<Shared>) {
    let Some(w) = main_window(&app) else { return };
    let mut lines = vec!["IPC_OK".to_string()];
    thread::sleep(Duration::from_millis(800));
    lines.push(format!("PINNED={}", st.top.pinned.load(Ordering::SeqCst)));
    #[cfg(windows)]
    {
        use windows_sys::Win32::UI::WindowsAndMessaging::{GetForegroundWindow, GetWindowTextW};
        let hwnd = hwnd_of(&w.as_ref().window());
        lines.push(format!("TOPMOST_BEFORE={}", topmost(hwnd)));
        drop_for_open(&st, &w);
        thread::sleep(Duration::from_millis(300));
        lines.push(format!("TOPMOST_DURING_OPEN={}", topmost(hwnd)));
        let _ = std::process::Command::new("notepad.exe").spawn();
        thread::sleep(Duration::from_secs(3));
        let fg = unsafe { GetForegroundWindow() } as isize;
        let mut buf = [0u16; 256];
        let n = unsafe { GetWindowTextW(fg as _, buf.as_mut_ptr(), 256) };
        lines.push(format!("FOREGROUND_IS_GATE={}", fg == hwnd));
        lines.push(format!("FOREGROUND_TITLE={}", String::from_utf16_lossy(&buf[..n.max(0) as usize])));
        // GATE に戻る（開いたウィンドウが出てくるまでの猶予のあと）→ 最前面に戻る
        thread::sleep(DROP_GRACE);
        let _ = w.set_focus();
        thread::sleep(Duration::from_millis(1500));
        lines.push(format!("TOPMOST_AFTER_RETURN={}", topmost(hwnd)));
    }
    #[cfg(not(windows))]
    {
        drop_for_open(&st, &w);
        lines.push(format!("DROPPED={}", st.top.dropped.load(Ordering::SeqCst)));
        restore_pin(&st, &w);
        lines.push(format!("RESTORED={}", !st.top.dropped.load(Ordering::SeqCst)));
    }
    let _ = std::fs::write(st.work.join("selftest.txt"), lines.join("\n") + "\n");
    st.note("試験の結果を書きました");
}
