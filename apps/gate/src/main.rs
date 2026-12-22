// PADDOCK GATE（会場の発表PC用）のウィンドウ。動きは3つのアプリで共通（shell）
#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

static APP: paddock_shell::AppDef = paddock_shell::AppDef {
    title: "PADDOCK GATE",
    version: env!("CARGO_PKG_VERSION"),
    exe: "PADDOCK_GATE.exe",
    core: "PADDOCK_GATE_core.exe",
    pyc: "sw_nas_operator.pyc",
    port: 8797,
    home_env: "SW_NAS_OPERATOR_HOME",
    data: "sw_nas_operator_data",
    dark: true,
    pin: true,
    notify: false,
    ends: false,
    quit_ask: Some("コピーも止まります（コピー中のファイルは次に起動したときにやり直します）。"),
};

fn main() {
    paddock_shell::run(&APP, tauri::generate_context!());
}
