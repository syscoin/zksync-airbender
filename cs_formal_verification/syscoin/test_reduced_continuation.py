"""Regression tests for the reduced reader. Only the in-memory source changes."""

import re
import runpy
import unittest
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = runpy.run_path(str(HERE / "check_reduced_continuation.py"))


@lru_cache(None)
def source(path):
    return path.read_text(encoding="utf-8")


class Correspondence(unittest.TestCase):
    def compare(self, read=source):
        return MODULE["check"](ROOT, require_schedules=True, read=read)

    def mismatch(self, path, pattern, replacement):
        original = source(path)
        changed, count = re.subn(pattern, replacement, original, count=1)
        self.assertEqual(count, 1, f"Missing edit site in {path}")
        self.assertNotEqual(changed, original)
        with self.assertRaises(MODULE["Mismatch"]):
            self.compare(lambda p: changed if p == path else source(p))

    def test_baseline(self):
        self.compare()
        self.compare(lambda p: ("-- " if p.suffix == ".lean" else "// ") +
                     "DESCS 123usize\n" + source(p))

    def test_generated_readers(self):
        for _, kind, _ in MODULE["FAMILIES"]:
            base = ROOT / "verifier/src/generated" / kind / "native140"
            for file, pattern, replacement in (
                ("mod", "constants::GKR_ADDRS", "constants::CAP_SIZE"),
                ("constants", r"(GKR_ADDRS: usize = )\d+usize", r"\g<1>1usize"),
                ("gkr", r"(const DESCS:[^\n]+\n)([^\n]+\n)([^\n]+\n)", r"\1\3\2"),
                ("gkr", r"(const DIM_REDUCE_INDICES_4:[^\n]+\n\s*)(\d+usize), (\d+usize)", r"\1\3, \2"),
                ("whir", "INITIAL_NUM_QUERIES: usize = 328usize", "INITIAL_NUM_QUERIES: usize = 329usize"),
            ):
                with self.subTest(kind=kind, pattern=pattern):
                    self.mismatch(base / (file + ".rs"), pattern, replacement)

    def test_lean_consumers(self):
        proofs = HERE / "proofs"
        reader = proofs / MODULE["LEAN_FILE"]
        for tag, kind, _ in MODULE["FAMILIES"]:
            with self.subTest(kind=kind):
                self.mismatch(reader, rf"\[{tag}3,{tag}2,", f"[{tag}2,{tag}3,")
                self.mismatch(proofs / "NativeWorkWidths.lean",
                              rf"(\.{kind} => widths 11 \[⟨1,7,)21,", r"\g<1>20,")
        self.mismatch(reader, r"gkrOps p \+\+ whirOps", "whirOps ++ gkrOps p")
        self.mismatch(proofs / "NativeWorkAppDenseWhir.lean", "⟨1,7,11,21,328,", "⟨1,7,11,21,327,")
        self.mismatch(proofs / "NativeUnifiedLayers.lean", r"\(23-j,4\+j\)", "(22-j,4+j)")


if __name__ == "__main__":
    unittest.main()
