/* アップデート：新しいバージョンを裏で取ってきて、次の起動（または［終了して入れ替える］）で入れ替える（3つのアプリで共通） */
import { useRef, useState } from "react";
import { api } from "../api";
import { APP_TITLE, IS_OP, IS_RX } from "../boot";
import { usePoll } from "../lib/poll";
import { apart } from "../lib/unsaved";
import { store, toast, useApp } from "../store";

/* 用意ができたら1回だけ知らせる */
export function useUpdateToast() {
  const shown = useRef("");
  usePoll(async () => {
    if (!store.S?.local || store.S.os !== "win") return;
    const u = await api<any>("/api/update", undefined, { ms: 8000 });
    if (!u.ready || u.ready === shown.current) return;
    shown.current = u.ready;
    toast(`${APP_TITLE} の新しいバージョン v${u.ready} の用意ができました。次に起動したときに入れ替わります（［設定］→${IS_OP ? "［詳細］→" : ""} アップデート から今すぐ入れ替えることもできます）`, 10000);
  }, 60000, 5000);
}

export function UpdateSettings() {
  const s = useApp();
  const [u, setU] = useState<any>(null); const [busy, setBusy] = useState(false);
  usePoll(() => api<any>("/api/update", undefined, { ms: 8000 }).then(setU), 3000);
  if (!u || (!IS_OP && s.S?.os !== "win")) return null;   // SCOUT・SADDLE の Mac には無い
  const post = async (b: any) => { setBusy(true); try { setU(await api<any>("/api/update", b)); } catch (e: any) { toast(e.message, 7000); } setBusy(false); };
  const apply = async () => {
    const care = IS_OP ? "\n発表中・コピー中でないことを確かめてから進めてください。" : IS_RX ? "\n受け取りの途中でないことを確かめてから進めてください。" : "";
    if (!confirm(`${APP_TITLE} を終了して、v${u.ready} に入れ替えます。\n入れ替えたあと自動で起動し直します（30秒ほど）。${care}`)) return;
    try { await api<any>("/api/update/apply", {}); store.quit = true; store.emit(); }
    catch (e: any) { toast(e.message, 8000); }
  };
  const st: Record<string, string> = { idle: "まだ確かめていません", checking: "確かめています…", downloading: `新しいバージョン v${u.latest} を取ってきています（${u.pct}%）`,
    ready: `v${u.ready} の用意ができました。次に ${APP_TITLE} を起動したときに入れ替わります`, latest: "いまのバージョンが最新です", error: u.msg || "確かめられませんでした" };
  return <div {...apart}><h3>アップデート</h3>
    <p className="hint" style={{ margin: "0 0 8px" }}>インターネットにつながっているとき、新しいバージョンを裏で取ってきて用意します。<b>入れ替えは次に起動したとき</b>（または下の［終了して入れ替える］を押したとき）だけ{IS_OP ? "で、発表中に勝手に止まったり入れ替わったりはしません" : "です"}。動かなければ、前のバージョンに自動で戻します。設定・記録はそのまま引き継ぎます。NAS には何もしません。</p>
    <div className="grid2" id="updSet">
      <span>いまのバージョン</span><span>v{u.cur}</span>
      <span>自動で取ってくる</span><span><label className="lbl"><input type="checkbox" id="updAuto" checked={!!u.auto} disabled={busy || !u.able} onChange={(e) => post({ auto: e.target.checked })} />新しいバージョンがあれば裏で取ってくる（6時間ごとに確かめる）</label></span>
      <span>状態</span><span id="updSt" className={u.state === "error" ? "warn" : ""}>{u.able ? st[u.state] || u.state : u.why}</span>
      <span /><span style={{ display: "flex", gap: 8, flexWrap: "wrap" }}>
        <button id="updCheck" disabled={busy || !u.able || u.state === "checking" || u.state === "downloading"} onClick={() => post({ check: true })}>今すぐ確かめる</button>
        {u.ready && <button className="pri" id="updApply" onClick={apply}>終了して v{u.ready} に入れ替える…</button>}</span>
    </div></div>;
}
