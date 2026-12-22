// PADDOCK SADDLE（学会の受付PC用）のウィンドウ。動きは3つのアプリで共通（shell）
#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

static APP: paddock_shell::AppDef = paddock_shell::AppDef {
    title: "PADDOCK SADDLE",
    version: env!("CARGO_PKG_VERSION"),
    exe: "PADDOCK_SADDLE.exe",
    core: "PADDOCK_SADDLE_core.exe",
    pyc: "sw_nas_reception.pyc",
    port: 8795,
    home_env: "SW_NAS_RECEPTION_HOME",
    data: "sw_nas_reception_data",
    dark: false,
    pin: false,
    notify: true,
    ends: false,
    quit_ask: Some("もう一度起動するまで、受け付けられません。"),
};

fn main() {
    paddock_shell::run(&APP, tauri::generate_context!());
}
