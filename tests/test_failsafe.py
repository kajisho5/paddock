"""NAS が落ちた・応えない・電源が落ちた など、現場で起きることのあと、続けて使えること"""
import glob
import json
import os
import threading
import time
import unittest

from helper import DEST, G, ROOT, Tmp, W, rename, until

A = "第1会場/S01/001_架空A"
DAYS = [{"label": "1日目", "venue": "1日目/第1会場"}, {"label": "2日目", "venue": "2日目/第1会場"}]


class Stall:
    """NAS（root の下）へのアクセスが返ってこない状態を作る"""
    NAMES = ("stat", "scandir", "open", "remove", "listdir")

    def __init__(self, root):
        self.root, self.go = root, threading.Event()
        self.go.set()
        self.keep = {n: getattr(os, n) for n in self.NAMES}
        for n in self.NAMES:
            setattr(os, n, self._wrap(self.keep[n]))
        import builtins
        self.builtins, self.open = builtins, builtins.open
        builtins.open = self._wrap(self.open)

    def _wrap(self, f):
        def g(p=".", *a, **k):
            if isinstance(p, str) and p.startswith(self.root):
                self.go.wait(60)
            return f(p, *a, **k)
        return g

    def stop(self):
        self.go.clear()

    def restore(self):
        self.go.set()
        for n, f in self.keep.items():
            setattr(os, n, f)
        self.builtins.open = self.open


def took(fn):
    t = time.monotonic()
    fn()
    return time.monotonic() - t


class Failsafe(unittest.TestCase):
    def setUp(self):
        self.t = Tmp()
        self.opened = []
        self.keep_open, G.OPEN_FN = G.OPEN_FN, lambda path, how: self.opened.append(path)
        self.stall = None

    def tearDown(self):
        if self.stall:
            self.stall.restore()
        G.OPEN_FN = self.keep_open
        self.t.close()

    @unittest.skipIf(W.IS_WIN, "os の関数を差し替えて再現するため（Windows は別の関数で開く）")
    def test_nas_stops_answering(self):
        """NAS が応えなくなっても、画面への返事が止まらず、このPCのスライドを開ける"""
        self.t.talk(A), self.t.talk(A, "連絡.txt", "架空のメモ".encode("utf-8"))
        self.t.talk(A, "発表2.pptx", b"slide2", 60)
        self.stall = Stall(self.t.nas)
        g = self.t.gate(settings={"got": True, "multi": "newest"})
        until(lambda: g.copied(A) and g.copied(A, "発表2.pptx"), what="コピー")
        self.stall.stop()
        th = threading.Thread(target=lambda: self.assertRaises(ValueError, g.got.set, ROOT, A, True), daemon=True)
        th.start()
        time.sleep(0.3)
        self.assertLess(took(g.got.get), 1, "会場取得の状態")
        self.assertLess(took(lambda: g.mgr.folder_payload(ROOT, A)), 4, "演者の中身")
        self.assertLess(took(lambda: g.opener.open(ROOT, A, "", "file")), 3, "スライドを開く")
        self.assertEqual(len(self.opened), 1)
        self.assertLess(took(lambda: g.stage.set(ROOT, A, "now")), 1, "次の人へ")
        w = g.mgr.watchers[ROOT]
        w.scan_at = time.monotonic() - 30
        self.assertGreater(w.status()["stall"], 0, "応えないことを画面に出す")
        th.join(12)
        self.stall.go.set()
        until(lambda: os.path.exists(self.t.path(A + "/04_会場取得.jpg")), what="応えが戻ったら目印を置く")

    def test_start_without_nas(self):
        """NAS が落ちているときに起動し直しても、コピー済みのスライドが「開ける」と出る"""
        self.t.talk(A)
        g = self.t.gate()
        until(lambda: g.copied(A), what="コピー")
        time.sleep(1)
        g.stop()
        rename(self.t.nas, self.t.nas + "_off")
        g = self.t.gate()
        self.assertIn(A, g.groups(), "前回の一覧がすぐ出る")
        until(lambda: g.mgr.copier.pres_states(A).get(DEST) == "ok", 15, "NAS が無くても、コピー済みと分かる")
        g.opener.open(ROOT, A, "", "show")
        self.assertEqual(os.path.basename(self.opened[-1]), "発表.pptx")
        rename(self.t.nas + "_off", self.t.nas)
        self.t.talk(A, data=b"new slide", age=5)
        until(lambda: g.copied(A) and os.path.getsize(self.opened[-1]) == 9, 40, "NAS が戻ったら続きをコピーする")

    @unittest.skipIf(W.IS_WIN, "os の関数を差し替えて再現するため")
    def test_config_check_does_not_wait_for_nas(self):
        """NAS が応えなくても、設定の確認（起動・日の切り替え）が終わる"""
        self.t.talk(A)
        g = self.t.gate()
        g.stop()
        self.stall = Stall(self.t.nas)
        self.stall.stop()
        W.SLOW.jobs.clear()
        self.assertLess(took(lambda: W.validate_cfg(json.loads(json.dumps(g.cfg)), g.data)), 6)

    def test_broken_files_come_back(self):
        """電源断で保存したファイルが壊れても、控えから戻る。消したファイルは戻さない"""
        s = W.LocalStore(self.t.dir)
        for name in ("config.json", "present.json", "got_marks.json"):
            good = {"v": name, "日本語": 1}
            s.write_json(name, good)
            for b in (b"", b'{"v": "conf', b"\0" * 40):
                with open(s.path(name), "wb") as f:
                    f.write(b)
                self.assertEqual(s.read_json(name, None), good, "%s が %r のとき" % (name, b[:12]))
                self.assertTrue(glob.glob(s.path(name) + ".broken-*"))
                s.write_json(name, good)
            os.remove(s.path(name))
            self.assertIsNone(s.read_json(name, None), "消したものは戻さない")

    def test_changes_on_other_day_are_reported(self):
        """別の日を見ているあいだの差し替えも、戻したときに「差替」と変更ログに出る"""
        a = "1日目/第1会場/S01/001_架空A"
        self.t.talk(a), self.t.talk("2日目/第1会場/S01/001_架空B")
        g = self.t.gate(venue="1日目/第1会場", depth=4, days=DAYS, day="1日目")
        until(lambda: g.copied(a), what="コピー")
        g.day("2日目")
        until(lambda: g.copied("2日目/第1会場/S01/001_架空B"), what="2日目のコピー")
        self.t.talk(a, data=b"new slide", age=10)
        g.day("1日目")
        until(lambda: g.mgr.track.get(ROOT + "|" + a, {}).get("n") == 1, what="差替の回数")
        ev = until(lambda: [e for e in list(g.mgr.events) if e.get("repl")], what="変更ログ")
        self.assertTrue(ev[-1]["while_stopped"])


if __name__ == "__main__":
    unittest.main()
