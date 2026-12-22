// PADDOCK SCOUT（NAS の演者フォルダの監視）のウィンドウ。動きは3つのアプリで共通（shell）
#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

static APP: paddock_shell::AppDef = paddock_shell::AppDef {
    title: "PADDOCK SCOUT",
    version: env!("CARGO_PKG_VERSION"),
    exe: "PADDOCK_SCOUT.exe",
    core: "PADDOCK_SCOUT_core.exe",
    pyc: "sw_nas_watch.pyc",
    port: 8790,
    home_env: "SW_NAS_WATCH_HOME",
    data: "sw_nas_watch_data",
    dark: false,
    pin: false,
    notify: true,
    ends: true,
    quit_ask: None,
};

fn main() {
    paddock_shell::run(&APP, tauri::generate_context!());
}
