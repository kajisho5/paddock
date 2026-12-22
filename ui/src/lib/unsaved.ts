/* 設定の「まだ保存していない」しるし。入力欄に触ると自動で付く（SettingsBody の onInput）。
   ボタンで中身を変える所は edited() を呼ぶ。押すとすぐ反映される欄（アップデート・連携）は apart で外す */
let on = false;
export const edited = () => { on = true; };
export const saved = () => { on = false; };
export const unsaved = () => on;
const stop = (e: React.SyntheticEvent) => e.stopPropagation();
export const apart = { onInput: stop, onChange: stop };
