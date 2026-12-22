/* 決まった間隔でくり返し聞く。前の返事が返ってくるまで、次を送らない。
   ブラウザは同じ相手への通信を6本までしか同時に行わないので、返事の遅い通信をためると画面全体の操作が止まってしまうため */
import { useEffect } from "react";
export function usePoll(fn: () => Promise<unknown>, ms: number, first = 0) {
  useEffect(() => {
    let stop = false; let t = 0;
    const run = async () => { try { await fn(); } catch { /* 次の回で聞き直す */ } if (!stop) t = window.setTimeout(run, ms); };
    t = window.setTimeout(run, first);
    return () => { stop = true; clearTimeout(t); };
  }, []);
}
