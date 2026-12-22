/* OPERATOR：演者のスライドを開く（このPCのコピーから。NASのファイルは開かない） */
import { shellBeforeOpen, shellOpenFailed } from "../lib/shell";
import { useState } from "react";
import { api } from "../api";
import { IS_OP } from "../boot";
import type { Config, Folder, FolderItem } from "../types";
import { setDblHandler, store, toast, useApp } from "../store";
import { CPL } from "../components/Bits";
import { Icon } from "../components/Icons";
import { cx } from "../lib/util";
import { Modal } from "../components/Modal";
import { edited } from "../lib/unsaved";

export interface OpenCfg { enabled: boolean; dest: string; dbl: "file" | "show" | "folder"; multi: "newest" | "folder"; got?: boolean; got_src?: string; got_auto?: boolean; got_when?: "copy" | "recv"; enter?: "file" | "show" | "now" }
export const OPEN: { settings: OpenCfg; dest: { id: string; label: string } | null } = { settings: { enabled: true, dest: "", dbl: "file", multi: "newest" }, dest: null };
export function openLoad() { return api<any>("/api/op/open/settings").then((j) => { OPEN.settings = j.settings; OPEN.dest = j.dest; store.emit(); }).catch(() => {}); }

export async function opOpen(root: string, group: string, rel: string, how: "file" | "show" | "folder"): Promise<boolean> {
  if (!store.S?.local) { toast("開くのは、このアプリを動かしているPCでのみできます", 4000); return false; }
  try {
    await shellBeforeOpen();   // Tauri の窓：常に最前面を外して、開いた窓を前に出せるように
    const j: any = await api("/api/op/open", { root, group, rel: rel || "", how });
    toast((j.what === "folder" ? "フォルダを開いています（" + j.dest + "）" : j.what === "show" ? "スライドショーで開いています: " + j.name + "（" + j.dest + "）" : "開いています: " + j.name + "（" + j.dest + "）") + (j.msg ? "\n" + j.msg : ""), j.msg ? 7000 : 3000);
    return true;
  } catch (e: any) { shellOpenFailed(); toast(e.message, 8000); return false; }
}
if (IS_OP) {
  openLoad();
  /* 演者をダブルクリック → 設定に合わせて、発表ファイル（またはフォルダ）をこのPCのコピーから開く */
  setDblHandler((root, group) => {
    if (!OPEN.settings.enabled) { toast("ダブルクリックで開くには、［設定］→「演者のスライドを開く」をオンにしてください", 7000); return; }
    opOpen(root, group, "", OPEN.settings.dbl);
  });
}
/* NAS の演者フォルダをエクスプローラーで開く（確かめてから）。開いているあいだ、受付側がそのフォルダを変更できないことがある */
export const NASOPEN: { root: string; group: string; name: string } = { root: "", group: "", name: "" };
export function nasOpenAsk(root: string, group: string, name: string) {
  if (!store.S?.local) { toast("開くのは、このアプリを動かしているPCでのみできます", 4000); return; }
  NASOPEN.root = root; NASOPEN.group = group; NASOPEN.name = name; store.modal = "nasopen"; store.emit();
}
export function NasOpenDialog() {
  const s = useApp(); if (s.modal !== "nasopen") return null;
  const close = () => { s.modal = null; s.emit(); };
  const go = async () => {
    close();
    try { await shellBeforeOpen(); const j: any = await api("/api/op/nas/open", { root: NASOPEN.root, group: NASOPEN.group }); toast("NAS のフォルダを開いています。見終わったらすぐ閉じてください（" + j.path + "）", 7000); }
    catch (e: any) { shellOpenFailed(); toast(e.message, 8000); }
  };
  return <Modal onClose={close} id="nasOpenDlg"><div className="dlg nasdlg" role="alertdialog" aria-labelledby="nasOpenH">
    <h2 id="nasOpenH">NAS のフォルダを開きますか？</h2>
    <p className="desc">「{NASOPEN.name}」の NAS 上のフォルダを、エクスプローラーで開きます。</p>
    <ul className="nasnote">
      <li><b>見終わったら、すぐにエクスプローラーを閉じてください。</b>開いているあいだは、受付（PC受付など）がこのフォルダの名前変更・削除をできないことがあります。</li>
      <li>NAS 上のファイルを動かしたり、消したり、開いて上書き保存したりしないでください（受付のデータが変わります）。スライドを使うときは、このPCのコピー（［発表ファイルを開く］［フォルダを開く］）を使ってください。</li>
      <li>Windows の設定によっては、フォルダを表示しただけで NAS に「Thumbs.db」が作られることがあります。</li>
    </ul>
    <div className="foot"><span /><span style={{ display: "flex", gap: 8 }}><button id="bNasCancel" onClick={close} autoFocus>キャンセル</button><button className="pri" id="bNasOpen" onClick={go}>開く</button></span></div>
  </div></Modal>;
}
export const opNewest = (F: Folder) => (OPEN.settings.enabled && F.op && F.op.pres ? F.op.pres.newest : "");

/* 演者画面の上：大きな［スライドショー］［開く］（発表ファイルが決まるとき） */
export function OpOpenHead({ F }: { F: Folder }) {
  useApp(); const st = OPEN.settings; const d = OPEN.dest;
  if (!st.enabled || !F.group || !F.op || !d) return null;
  return <div className="opbig">
    <button className="big go" onClick={() => opOpen(F.root, F.group, "", "show")} title="発表ファイルをスライドショーで開きます（このPCのコピーから）"><Icon n="play" /><span><b>スライドショー</b><small>{d.label}のコピーから</small></span></button>
    <button className="big" onClick={() => opOpen(F.root, F.group, "", "file")} title="発表ファイルを開きます（PowerPoint など）"><Icon n="file" /><span><b>発表ファイルを開く</b><small>{st.multi === "newest" ? "2つ以上なら後から入ったほう" : "2つ以上ならフォルダ"}</small></span></button>
  </div>;
}
export function OpFolderButton({ F }: { F: Folder }) {
  const st = OPEN.settings; const d = OPEN.dest;
  if (!st.enabled || !F.group || !F.op || !d) return null;
  return <button className="pri" data-oo="folder" title={"この演者のフォルダを、このPCのコピー（" + d.label + "）から Explorer で開きます"} onClick={() => opOpen(F.root, F.group, "", "folder")}><Icon n="folder" />フォルダを開く（{d.label}）</button>;
}
const SHOW = [".pptx", ".ppsx", ".pptm", ".ppsm", ".ppt", ".pps"];
export const OpFileButtons = {
  Head({ F }: { F: Folder }) { const d = OPEN.dest; return OPEN.settings.enabled && F.op && d ? <th>開く（{d.label}）</th> : null; },
  Cell({ F, it }: { F: Folder; it: FolderItem }) {
    const d = OPEN.dest; if (!OPEN.settings.enabled || !F.op || !d) return null;
    if (it.d || it.mk) return <td />;
    const st = it.cp && it.cp[d.id] ? it.cp[d.id][0] : ""; const ok = st === "ok" || st === "edited" || st === "old";
    const ext = (it.p.match(/\.[^./]+$/) || [""])[0].toLowerCase(); const show = SHOW.includes(ext);
    const why = ok ? "" : "（" + (CPL[st] || ["コピー待ち"])[0] + "。コピーが終わると開けます）";
    return <td style={{ whiteSpace: "nowrap" }}>
      <button className="ghost oo" data-oo="file" disabled={!ok} title={"このPCのコピーを開く" + why} onClick={(e) => { e.stopPropagation(); opOpen(F.root, F.group, it.p, "file"); }}>開く</button>
      {show && <> <button className={cx("ghost oo", "show")} data-oo="show" disabled={!ok} title={"スライドショーで開く" + why} onClick={(e) => { e.stopPropagation(); opOpen(F.root, F.group, it.p, "show"); }}>スライドショー</button></>}
    </td>;
  },
};

/* 設定画面：「演者のスライドを開く」 */
let draft: OpenCfg | null = null;
/* 会場取得の目印画像：自分の画像を選ぶ・見本を見る（読むだけ。選んだ画像を NAS に置くのはチェックを入れたときだけ） */
function GotSrc({ v, set }: { v: string; set: (v: string) => void }) {
  const [chk, setChk] = useState<{ ok: boolean; msg: string; img: boolean; n: number } | null>(null);
  const check = async (p: string) => {
    try { const j: any = await api("/api/op/got/check", { path: p }); setChk({ ok: true, msg: p.trim() ? "使えます：" + j.name : "同梱の画像を置きます：" + j.name, img: !!j.img, n: Date.now() }); }
    catch (e: any) { setChk({ ok: false, msg: e.message, img: false, n: Date.now() }); }
  };
  const pick = async () => {
    try { const j: any = await api("/api/pick", { file: "image" }); if (j.path) { set(j.path); check(j.path); edited(); } }
    catch (e: any) { toast(e.message, 5000); }
  };
  return <span className="gotsrc">
    <span className="row"><input type="text" id="ooGotSrc" placeholder="空のとき：04_会場取得.jpg（同梱）" value={v} onChange={(e) => { set(e.target.value); setChk(null); }} onBlur={() => { const t = v.trim().replace(/^["'“”]+|["'“”]+$/g, "").trim(); if (t !== v) set(t); check(t); }} />
      <button className="ghost" id="ooGotPick" onClick={pick}>画像を選ぶ…</button>
      {v && <button className="ghost" id="ooGotReset" onClick={() => { set(""); check(""); edited(); }}>同梱に戻す</button>}
      {!chk && <button className="ghost" id="ooGotTry" onClick={() => check(v)}>見本を見る</button>}</span>
    {chk && <span className={cx("gotchk", chk.ok ? "ok" : "ng")} id="ooGotChk">
      {chk.ok && chk.img && <img src={"/api/op/got/img?p=" + encodeURIComponent(v) + "&t=" + chk.n} alt="置く目印画像の見本" />}
      <span>{chk.msg}</span></span>}
    <small className="hint">自分の画像を使うときは［画像を選ぶ…］。名前が「会場取得」「取得済」「会場確認済」などの目印として読めるもの（例：17_会場取得.jpg）。読めない名前のときは使えません（受付から目印として見えないため）。選んだ画像はコピーせず、その場所から読みます</small></span>;
}
export function OpenSettings({ c }: { c: Config }) {
  const [st, setSt] = useState<OpenCfg>(() => (draft = { ...OPEN.settings }));
  const set = (p: Partial<OpenCfg>) => { const n: OpenCfg = { ...st, ...p }; draft = n; setSt(n); };
  const ds = (c.op.dests || []).filter((d) => d.id && String(d.path || "").trim());
  return <div id="opOpenSet"><h3>演者のスライドを開く</h3>
    <p style={{ margin: 0 }}><label className="lbl"><input type="checkbox" id="ooOn" checked={st.enabled} onChange={(e) => set({ enabled: e.target.checked })} />演者をダブルクリック・演者画面の［スライドショー］［開く］で、発表ファイルを開けるようにする</label></p>
    <div className="grid2" style={{ marginTop: 10 }}>
      <span>開くコピー</span><span><select id="ooDest" value={st.dest} onChange={(e) => set({ dest: e.target.value })}><option value="">自動（このPCのフォルダのコピー先）</option>{ds.map((x) => <option key={x.id} value={x.id}>{x.label}（{x.path}）</option>)}</select></span>
      <span>ダブルクリックしたとき</span><span className="checks col">
        <label><input type="radio" name="ooDbl" value="file" checked={st.dbl === "file"} onChange={() => set({ dbl: "file" })} />発表ファイルを開く（PowerPoint など）</label>
        <label><input type="radio" name="ooDbl" value="show" checked={st.dbl === "show"} onChange={() => set({ dbl: "show" })} />発表ファイルをスライドショーで開く（PowerPoint のとき）</label>
        <label><input type="radio" name="ooDbl" value="folder" checked={st.dbl === "folder"} onChange={() => set({ dbl: "folder" })} />演者フォルダを開く（Explorer）</label></span>
      <span>GATE で Enter を押したとき</span><span className="checks col">
        <label><input type="radio" name="ooEnter" value="file" checked={(st.enter || "file") === "file"} onChange={() => set({ enter: "file" })} />選んでいる演者の発表ファイルを開く（編集画面）</label>
        <label><input type="radio" name="ooEnter" value="show" checked={st.enter === "show"} onChange={() => set({ enter: "show" })} />選んでいる演者の発表ファイルをスライドショーで開く</label>
        <label><input type="radio" name="ooEnter" value="now" checked={st.enter === "now"} onChange={() => set({ enter: "now" })} />選んでいる演者を発表中にする（Shift＋Enter はいつでも発表中にする）</label></span>
      <span>発表ファイルが2つ以上あるとき</span><span className="checks col">
        <label><input type="radio" name="ooMulti" value="newest" checked={st.multi !== "folder"} onChange={() => set({ multi: "newest" })} />後から入ったほうを開く（差し替えが後から届いたとき用。どちらか決められないときはフォルダ）</label>
        <label><input type="radio" name="ooMulti" value="folder" checked={st.multi === "folder"} onChange={() => set({ multi: "folder" })} />フォルダを開く（どれを使うか目で選ぶ）</label></span>
    </div>
    <h3 style={{ marginTop: 18 }}>会場取得のチェック</h3>
    <p style={{ margin: 0 }}><label className="lbl"><input type="checkbox" id="ooGot" checked={!!st.got} onChange={(e) => set({ got: e.target.checked })} />演者の横にチェックを出し、チェックを入れたら NAS の演者フォルダに「会場取得」の目印画像を置く</label></p>
    <p style={{ margin: "6px 0 0 24px" }}><label className="lbl"><input type="checkbox" id="ooGotAuto" checked={!!st.got_auto} disabled={!st.got} onChange={(e) => set({ got_auto: e.target.checked })} />自動で置く：演者のデータがこのPCのコピー先すべてにコピーし終わったら、チェックを自動で入れる</label></p>
    <p className="checks col" style={{ margin: "4px 0 0 48px" }}>
      <label><input type="radio" name="ooGotWhen" value="copy" checked={st.got_when !== "recv"} disabled={!st.got || !st.got_auto} onChange={() => set({ got_when: "copy" })} />このPCへのコピーが終わったら</label>
      <label><input type="radio" name="ooGotWhen" value="recv" checked={st.got_when === "recv"} disabled={!st.got || !st.got_auto} onChange={() => set({ got_when: "recv" })} />コピーが終わり、さらに受付済の目印（「受付済」「事前預り」など）が入ってから</label></p>
    <p className="hint" style={{ margin: "2px 0 0 24px" }}>NAS への受信が終わり、このPCに届いたことを確かめてから置きます（NAS に届いただけでは置きません）。差し替えがあったときも、新しいデータのコピーが終わったら置き直します。手でチェックを外したときや、PC受付などが目印を消したときは、そのデータのあいだは付け直しません。</p>
    <div className="grid2" style={{ marginTop: 10 }}>
      <span>置く目印画像</span><GotSrc v={st.got_src || ""} set={(v) => set({ got_src: v })} />
    </div>
    <p className="hint"><b>この設定をオンにしたときだけ、GATE は NAS に書き込みます</b>（目印画像を1枚置く・自分で置いたものを消す、だけ。ほかのファイルには触れません。同じ名前のファイルがあれば置きません）。<br />
      チェックは「NAS の演者フォルダに会場取得の目印があるか」で決まります。PC受付などが目印を消せばチェックは外れます。チェックのあとで演者のデータが差し替わったら、GATE が置いた目印を消して「更新あり」にします（確かめてもう一度チェック）。</p>
    <p className="hint">開くのは、<b>このPCのコピー先にコピーが終わったファイル</b>です。NAS上のファイルは開きません（会場側の作業や、受付での差し替えに影響を出さないため）。コピー中・コピー待ちのときは開かずに知らせます。<br />コピー先を追加・変更したときは、［保存］してからもう一度開くと「開くコピー」に出ます。</p>
  </div>;
}
export async function openSettingsSave() {
  if (!draft) { setTimeout(() => openLoad(), 800); return; }   // コピー先を変えたときも「開くコピー」を読み直す
  const j: any = await api("/api/op/open/settings", draft); OPEN.settings = j.settings; OPEN.dest = j.dest; draft = null;
  setTimeout(() => openLoad(), 800);
}
