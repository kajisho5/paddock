"""メインPCとバックアップPCで発表中をそろえる"""
import os
import socket
import time
import types
import unittest

from helper import G, ROOT, Tmp, W, until

CODE = "kakuu-code"


def free_port():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


class Pair(unittest.TestCase):
    def setUp(self):
        self.t = Tmp()
        self.on = []

    def tearDown(self):
        for p in self.on:
            p.stop = True
            p.cfg = dict(p.cfg, enabled=False)
            p._restart()
        self.t.close()

    def pc(self, name, me, peer, venue="第1会場"):
        d = os.path.join(self.t.dir, name)
        os.makedirs(d, exist_ok=True)
        store = W.LocalStore(d)
        store.write_json("pair.json", {"enabled": True, "peer": "127.0.0.1:%d" % peer, "code": CODE, "port": me})
        mgr = types.SimpleNamespace(store=store, cfg={"op": {"enabled": True, "root": ROOT, "venue": venue}}, log=print)
        st = G.Stage(mgr)
        p = G.Pair(mgr, st, d)
        self.on.append(p)
        return st, p

    def test_peer_starts_later(self):
        """相手がまだ起動していないあいだに送っていても、相手があとから起動したら、両方向でそろう
        （Windows では、届かなかった知らせのエラーで受け取りが止まっていた）"""
        a, b = free_port(), free_port()
        s1, p1 = self.pc("main", a, b)
        for i in range(4):
            s1.set(ROOT, "第1会場/S01/%03d_架空" % i, "done")
            time.sleep(0.3)
        time.sleep(3.5)
        s2, _p2 = self.pc("backup", b, a)
        until(lambda: len(s2.get()["st"]) == 4, 20, "メイン → バックアップ")
        s2.set(ROOT, "第1会場/S01/009_架空", "now")
        until(lambda: s1.get()["st"].get(ROOT + "|第1会場/S01/009_架空", {}).get("st") == "now", 20, "バックアップ → メイン")
        self.assertGreater(p1.last_rx, 0)

    def test_many_presenters(self):
        """演者が多く、名前が長くても、全員分そろう（いちばん新しい操作は、すぐ届く）"""
        a, b = free_port(), free_port()
        s1, p1 = self.pc("main", a, b)
        s2, _p2 = self.pc("backup", b, a)
        long = "第1会場/S%02d_0900-1030_架空一般演題セッション_とても長い名前の架空領域における基礎と臨床/%03d_架空演者_架空大学医学部附属架空病院"
        keys = [long % (i // 10, i) for i in range(400)]
        now = time.time()
        with s1.lock:
            s1.st = {ROOT + "|" + k: {"st": "done", "ts": now - 1000 + i} for i, k in enumerate(keys)}
        s1.set(ROOT, keys[7], "now")
        until(lambda: s2.get()["st"].get(ROOT + "|" + keys[7], {}).get("st") == "now", 6, "いちばん新しい操作")
        until(lambda: len(s2.get()["st"]) == 400, 90, "400人分")
        self.assertTrue(all(len(str(x).encode("utf-8")) < 3000 for x in p1._parts(ROOT, "第1会場")))

    def test_other_day_is_not_sent(self):
        """いま見ている会場・日の記録だけを送る"""
        s1, p1 = self.pc("main", free_port(), free_port(), "1日目/第1会場")
        s1.set(ROOT, "1日目/第1会場/S01/001_架空", "done")
        s1.set(ROOT, "2日目/第1会場/S01/001_架空", "done")
        self.assertEqual([k for x in p1._parts(ROOT, "1日目/第1会場") for k in x], ["1日目/第1会場/S01/001_架空"])


if __name__ == "__main__":
    unittest.main()
