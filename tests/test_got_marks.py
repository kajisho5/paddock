"""会場取得の目印：GATE が NAS に置いた目印を、消してはいけないときに消さないこと"""
import os
import time
import unittest

from helper import ROOT, Tmp, put, rename, until

MARK = "04_会場取得.jpg"
DAYS = [{"label": "1日目", "venue": "1日目/第1会場"}, {"label": "2日目", "venue": "2日目/第1会場"}]
AUTO = {"got": True, "got_auto": True}


class GotMarks(unittest.TestCase):
    def setUp(self):
        self.t = Tmp()

    def tearDown(self):
        self.t.close()

    def mark(self, group):
        return os.path.exists(self.t.path(group + "/" + MARK))

    def test_day_switch_keeps_marks(self):
        """日を切り替えても、前の日に置いた目印は NAS に残る"""
        a, b = "1日目/第1会場/S01/001_架空A", "2日目/第1会場/S01/001_架空B"
        self.t.talk(a), self.t.talk(b)
        g = self.t.gate(venue="1日目/第1会場", depth=4, days=DAYS, day="1日目", settings=AUTO)
        until(lambda: self.mark(a), what="1日目の目印")
        g.day("2日目")
        until(lambda: self.mark(b), what="2日目の目印")
        time.sleep(2)
        self.assertTrue(self.mark(a), "1日目の目印が NAS から消えた")
        self.assertEqual(g.got.get()["upd"], {})

    def test_replaced_while_other_day(self):
        """別の日を見ているあいだに差し替わったら、戻したときに目印を外す（自動ではないとき）"""
        a = "1日目/第1会場/S01/001_架空A"
        self.t.talk(a), self.t.talk("2日目/第1会場/S01/001_架空B")
        g = self.t.gate(venue="1日目/第1会場", depth=4, days=DAYS, day="1日目", settings={"got": True})
        until(lambda: g.copied(a), what="コピー")
        g.got.set(ROOT, a, True)
        g.day("2日目")
        until(lambda: g.copied("2日目/第1会場/S01/001_架空B"), what="2日目のコピー")
        self.t.talk(a, data=b"new slide", age=10)
        g.day("1日目")
        until(lambda: g.got.get()["upd"], what="更新あり")
        self.assertFalse(self.mark(a))

    def test_off_never_touches_nas(self):
        """設定をオフにしたら、データが変わっても NAS の目印に触らない"""
        a = "第1会場/S01/001_架空A"
        self.t.talk(a)
        g = self.t.gate(settings={"got": True})
        until(lambda: g.copied(a), what="コピー")
        g.got.set(ROOT, a, True)
        g.opener.set(dict(g.opener.settings, got=False))
        self.t.talk(a, data=b"new slide", age=10)
        until(lambda: g.copied(a) and g.groups()[a]["size"] == 9, what="差し替えのコピー")
        time.sleep(2)
        self.assertTrue(self.mark(a), "オフなのに NAS の目印を消した")

    def test_follows_renamed_folder(self):
        """演者フォルダの名前が変わっても、置いた目印として扱う（差し替えで「更新あり」になる）"""
        a, b = "第1会場/S01/002_架空A", "第1会場/S01/005_架空A"
        self.t.talk(a)
        g = self.t.gate(settings={"got": True})
        until(lambda: g.copied(a), what="コピー")
        g.got.set(ROOT, a, True)
        until(lambda: g.groups().get(a, {}).get("mk_got"), what="一覧に目印が出る")
        rename(self.t.path(a), self.t.path(b))
        until(lambda: ROOT + "|" + b in g.got.get()["mine"], what="記録が新しい名前に移る")
        self.t.talk(b, data=b"new slide", age=10)
        until(lambda: ROOT + "|" + b in g.got.get()["upd"], what="更新あり")
        self.assertFalse(self.mark(b))

    def test_auto_restores_marks_lost_by_day_switch(self):
        """v1.12.22 までの日の切り替えで消えた目印（「更新あり」だけが残り、データは置いたときのまま）を、自動で置き直す"""
        a = "第1会場/S01/001_架空A"
        self.t.talk(a)
        g = self.t.gate(settings=AUTO)
        until(lambda: self.mark(a) and g.got.get()["mine"], what="目印")
        with g.got.io, g.got.lock:
            g.got.mine.clear()
            os.remove(self.t.path(a + "/" + MARK))
            g.got.upd[ROOT + "|" + a] = time.time()
        until(lambda: self.mark(a), what="置き直し")
        until(lambda: g.got.get()["upd"] == {}, what="「更新あり」が消える")

    def test_removed_by_others_is_not_put_again(self):
        """PC受付などが目印を消したら（データは同じ）、自動でも付け直さない"""
        a = "第1会場/S01/001_架空A"
        self.t.talk(a)
        g = self.t.gate(settings=AUTO)
        until(lambda: self.mark(a) and a + "/" + MARK in g.mgr.watchers[ROOT].current, what="目印")
        os.remove(self.t.path(a + "/" + MARK))
        until(lambda: not g.got.get()["mine"], what="チェックが外れる")
        time.sleep(3)
        self.assertFalse(self.mark(a), "ほかの人が消した目印を付け直した")

    def test_two_gates_no_false_alarm(self):
        """メイン・バックアップの2台とも自動で置く設定でも、「置けませんでした」と知らせない"""
        ps = ["第1会場/S01/%03d_架空%d" % (i, i) for i in range(1, 13)]
        for p in ps:
            self.t.talk(p)
        gs = [self.t.gate(n, settings=AUTO) for n in ("main", "backup")]
        errs = set()

        def done():
            errs.update(g.got.get()["auto_err"] for g in gs)
            return all(self.mark(p) for p in ps) and all(len(g.got.auto) == len(ps) for g in gs)
        until(done, what="全員の目印")
        self.assertEqual(errs - {""}, set())

    def test_not_in_list_is_not_removed(self):
        """一覧に目印が見えていないとき（一覧が欠けている・追いついていない）は、データが変わったと決めない"""
        a = "第1会場/S01/001_架空A"
        self.t.talk(a)
        g = self.t.gate(settings={"got": True})
        until(lambda: g.copied(a), what="コピー")
        g.got.set(ROOT, a, True)
        w = g.mgr.watchers[ROOT]
        until(lambda: a + "/" + MARK in w.current, what="一覧に目印が出る")
        g.mgr.watchers[ROOT].stop_now()
        w.join(5)
        with w.lock:
            w.current = {k: v for k, v in w.current.items() if not k.startswith(a + "/")}
        time.sleep(1.5)
        self.assertTrue(self.mark(a), "一覧が欠けているだけなのに、NAS の目印を消した")

    def test_own_marks_stay_out_of_log(self):
        """GATE が置いた目印は変更ログに出さない。差し替えは出す"""
        a = "第1会場/S01/001_架空A"
        self.t.talk(a)
        g = self.t.gate(settings=AUTO)
        until(lambda: self.mark(a) and g.copied(a, MARK), what="目印")
        self.t.talk(a, data=b"new slide", age=10)
        until(lambda: any(e.get("repl") for e in g.mgr.events), what="差し替えの行")
        until(lambda: self.mark(a), what="置き直し")
        time.sleep(2)
        noise = [e for e in g.mgr.events if MARK in str(e.get("detail")) and "発表.pptx" not in str(e.get("detail"))]
        self.assertEqual(noise, [])
        old = [f for _p, _d, fs in os.walk(os.path.join(g.dest, "_差し替え前")) for f in fs]
        self.assertEqual(old, ["発表.pptx"], "「_差し替え前」に目印の画像まで残っている")


if __name__ == "__main__":
    unittest.main()
