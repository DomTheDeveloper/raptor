"""Regression checks for release and edit boundaries."""

import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core import lint, releases, search
from core.build import build, get_record, receipt
from core.plan import digest, dumps


class Sandbox(unittest.TestCase):
    def setUp(self):
        w = tempfile.TemporaryDirectory()
        self.addCleanup(w.cleanup)
        self.root = Path(w.name)
        self.src = self.root / "f.rap"
        self.program = self.root / "out"
        self.src.write_text("def f(x: int, y: int, z: int) -> int:\n    return x*y+x*z\n")
        env = patch.dict(os.environ, RAPTOR_CACHE=str(self.root / "cache"))
        env.start()
        self.addCleanup(env.stop)


class Publication(Sandbox):
    def test_compile_and_replay_time_excluded(self):
        now = 0
        seen, saved = [], []

        def attempt(_, i):
            nonlocal now
            now += 10
            return str(i), [], 9-i

        def release(state):
            nonlocal now
            seen.append(state["cursor"])
            now += 10**12

        state = search.initial()
        with patch.object(search.polynomial, "explore", attempt):
            elapsed = search.advance("", state, 50, clock=lambda: now,
                                     milestone=release, every=2, checkpoint=saved.append)
        self.assertEqual(seen, [2, 4])
        self.assertEqual([row["spent_ns"] for row in saved], [20, 40])
        self.assertEqual((elapsed, state["spent_ns"], state["cursor"]), (50, 50, 5))

    def test_partial_publication_rolls_back(self):
        old = self.program
        new = self.root / "new"
        for path in (old, new):
            path.write_text(path.name)
            receipt(path).write_text(path.name)
        replace = os.replace

        def fail_receipt(src, dst):
            if dst == receipt(old):
                raise OSError("disk full")
            replace(src, dst)

        with patch("os.replace", fail_receipt), self.assertRaises(OSError):
            releases.install(new, old)
        self.assertEqual(old.read_text(), "out")
        self.assertEqual(receipt(old).read_text(), "out")

    def test_no_search_on_invalid_program(self):
        self.src.write_text("def f(x: int) -> int:\n    return 5 / x\n")
        with patch.object(search, "advance") as optimizer, self.assertRaises(ValueError):
            build([self.src], self.program, {}, budget=12345)
        optimizer.assert_not_called()
        self.assertFalse(self.program.exists())

    def test_cancel_and_failed_replay(self):
        def interrupt(*args, **kwargs):
            self.assertTrue(os.access(self.program, os.X_OK))
            self.assertEqual(get_record(self.program)["source_text"], [self.src.read_text()])
            raise KeyboardInterrupt

        with patch.object(search, "advance", interrupt), self.assertRaises(KeyboardInterrupt):
            build([self.src], self.program, {}, budget=1_000_000)
        initial = get_record(self.program)
        with patch.object(releases, "verify", side_effect=ValueError("replay mismatch")), \
                self.assertRaisesRegex(ValueError, "replay mismatch"):
            build([self.src], self.program, {}, budget=30*10**9)
        self.assertEqual(get_record(self.program), initial)

    def test_guard_both_source_and_newer_output(self):
        self.program.write_bytes(b"first")
        ir = dict(schema="raptor.ir.1", profile="general", abi="integer",
                  sources=[digest(self.src.read_bytes())])
        first = dict(request=dict(sources=ir["sources"], options={}), ir=ir,
                     source_text=[self.src.read_text()],
                     schema="raptor.build.1", plan_hash=digest(dumps(ir)),
                     binary=digest(self.program.read_bytes()))
        receipt(self.program).write_bytes(dumps(first))
        paths = [self.src]
        releases.unchanged(paths, self.program, first)
        original = self.src.read_bytes()
        self.src.write_bytes(original + b"\n")
        with self.assertRaisesRegex(ValueError, "source changed"):
            releases.unchanged(paths, self.program, first)
        self.src.write_bytes(original)
        self.program.write_bytes(b"new")
        receipt(self.program).write_bytes(dumps(dict(first, binary=digest(b"new"))))
        with self.assertRaisesRegex(ValueError, "another build"):
            releases.unchanged(paths, self.program, first)
        self.assertEqual(self.program.read_bytes(), b"new")


class Lint(Sandbox):
    def test_render_all_winning_orders_for_readers(self):
        source = ("def f(a: int, b: int, c: int, d: int, e: int) -> int:\n"
                  "    return a*e+b*e+c*e+d*e\n")
        for index in range(97, 103):
            winner = search.polynomial.explore(source, index)
            item = lint.suggest(lint.RETURN.match(source), winner)
            self.assertEqual(item["after"], "e * (a + b + c + d)")
            self.assertEqual(item["evidence"]["points"], 32)
            self.assertEqual(item["cost_after"], 6)

    def test_preview_backup_and_preserve_spelling(self):
        original = (b"# first\r\ndef f(x: int, d: nonzero int) -> int:\r\n"
                    b"    return (x*d) / d  # keep me\r\n"
                    b"def g(a: int) -> int:\r\n    return a * 1 + 0")
        self.src.write_bytes(original)
        self.src.chmod(0o640)
        preview = lint.lint_file(self.src)
        self.assertEqual(self.src.read_bytes(), original)
        self.assertFalse(preview["applied"])
        self.assertEqual([i["code"] for i in preview["findings"]], ["RAP102", "RAP101"])
        report = lint.lint_file(self.src, fix=True)
        self.assertEqual(report["diff"], preview["diff"])
        self.assertEqual(self.src.read_bytes(),
                         original.replace(b"(x*d) / d", b"x").replace(b"a * 1 + 0", b"a"))
        self.assertEqual(self.src.stat().st_mode & 0o777, 0o640)
        self.assertEqual(Path(report["backup"]).read_bytes(), original)
        self.assertFalse(lint.lint_file(self.src, fix=True)["applied"])

    def test_never_touch_wrapped_or_unsafe(self):
        self.src.write_text("def f(x: u8) -> int:\n    return x * 1\n")
        self.assertFalse(lint.lint_file(self.src, fix=True)["applied"])
        original = "def f(x: int, d: int) -> int:\n    return (x * d) / d\n"
        self.src.write_text(original)
        with self.assertRaises(ValueError):
            lint.lint_file(self.src, fix=True)
        self.assertEqual(self.src.read_text(), original)

    def test_edit_conflicts(self):
        raw, info = self.src.read_bytes(), self.src.stat()
        backup = self.src.with_name("f.rap.bak")
        backup.write_bytes(b"existing")
        with self.assertRaises(FileExistsError):
            lint.replace_checked(self.src, raw, b"new", info)
        self.assertEqual(backup.read_bytes(), b"existing")
        self.src.write_bytes(b"edited")
        with self.assertRaises(ValueError):
            lint.replace_checked(self.src, raw, b"new", info)
        self.assertEqual(self.src.read_bytes(), b"edited")
        alias = self.root / "alias.rap"
        alias.symlink_to(self.src)
        with self.assertRaises(ValueError):
            lint.lint_file(alias, fix=True)


if __name__ == "__main__":
    unittest.main()
