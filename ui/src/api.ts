import { TOKEN } from "./boot";

/* サーバーとのやりとり。POST にはトークンを付ける（このPCの画面からの操作だけ受け付けるため）
   ms：この時間で返事が無ければあきらめる（くり返し聞くもの用）。ctl：呼んだ側から取り消すとき */
export async function api<T = any>(path: string, body?: unknown, opt: { ms?: number; ctl?: AbortController } = {}): Promise<T> {
  const o: RequestInit = body === undefined ? { cache: "no-store" }
    : { method: "POST", headers: { "Content-Type": "application/json", "X-SW-Token": TOKEN }, body: JSON.stringify(body) };
  const ctl = opt.ctl || (opt.ms ? new AbortController() : undefined); if (ctl) o.signal = ctl.signal;
  const tm = ctl && opt.ms ? window.setTimeout(() => ctl.abort(), opt.ms) : 0;
  try { return await call<T>(path, o); } finally { clearTimeout(tm); }
}
async function call<T>(path: string, o: RequestInit): Promise<T> {
  const r = await fetch(path, o);
  let j: any = {};
  try { j = await r.json(); } catch { /* */ }
  if (r.status === 403 && j.error === "token") { location.reload(); throw new Error("reload"); }
  if (!r.ok) throw new Error(j.error || "HTTP " + r.status);
  return j as T;
}
export const enc = encodeURIComponent;
