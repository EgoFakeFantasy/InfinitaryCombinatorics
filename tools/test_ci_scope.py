"""Regression checks for the PR selector, including cross-project changes."""
import unittest
from unittest.mock import patch

import ci_scope as ci
from check_bridge import scoped_audit


class ScopeTest(unittest.TestCase):
    def test_project_boundaries(self):
        cases = [
            (["Jensen/Jensen.lean"], ("constructible", True, False, True)),
            (["Jensen/Row.lean"], ("constructible", True, False, False)),
            (["Forcing/CountableSupport/R.lean"], ("boolean", False, True, False)),
            (["Principles/Suslin/Line.lean"], ("sources", False, False, True)),
            (["InfinitaryCombinatorics/PCF/Row.lean"], ("all", False, False, False)),
            (["CheckInnerModel.lean"], ("inner-model", False, False, False)),
            (["InfinitaryCombinatorics/InnerModel.lean"], ("inner-model", False, False, False)),
            (["InfinitaryCombinatorics/InnerModel/StarTests.lean"], ("inner-model", False, False, False)),
            (["CheckInnerModel.lean", "CheckBoolean.lean"], ("all", False, False, False)),
            (["Checks/Names/MAD.lean"], ("all", False, False, False)),
            (["CheckConstructible.lean"], ("constructible", False, False, False)),
            (["InfinitaryCombinatorics/Forcing/Boolean/A.lean"], ("boolean", False, False, False)),
            (["README.en.md"], ("sources", False, False, False)),
            (["Jensen/X.lean", "Forcing/CountableSupport/X.lean"], ("all", True, True, False)),
            (["Jensen/Y.lean", "Audit.lean"], ("all", True, False, False)),
        ]
        for files, result in cases:
            with self.subTest(files=files):
                self.assertEqual(ci.select(files, "base"), result)

    def test_fallbacks(self):
        for path in ("lean-toolchain", "Jensen/lake-manifest.json", ".github/workflows/lean.yml",
                     "verify.ps1", "tools/ci_scope.py", "new-project/X.lean"):
            self.assertEqual(ci.select([path], "base"), ci.FULL)
        with patch.dict("os.environ", GITHUB_EVENT_NAME="push"):
            self.assertEqual(ci.plan(), ci.FULL)

    def test_pr_merge_diff(self):
        with patch.dict("os.environ", GITHUB_EVENT_NAME="pull_request", PR_BASE="base"):
            with patch.object(ci, "git", return_value=b"merge unexpected head"):
                self.assertEqual(ci.plan(), ci.FULL)
            with patch.object(ci, "git", side_effect=[b"merge base head", b"Jensen/Test.lean\0"]):
                self.assertEqual(ci.plan(), ("constructible", True, False, False))

    def test_pin_changes_are_global(self):
        file = "Jensen/lakefile.toml"
        old = b'name="icJensen"\n[[require]]\nrev="a"\n'
        with patch.object(ci, "git", return_value=old), patch.object(ci.Path, "read_text") as read:
            read.return_value = old.decode() + '[[lean_lib]]\nname="Next"\n'
            self.assertEqual(ci.select([file], "base"), ("constructible", True, False, False))
            read.return_value = old.decode().replace('"a"', '"b"')
            self.assertEqual(ci.select([file], "base"), ci.FULL)

    def test_audit_keeps_kernel_check(self):
        for bridge in ("constructible", "boolean", "inner-model"):
            src = scoped_audit(bridge)
            self.assertIn("import Checks.Names\n", src)
            self.assertIn("collectAxioms name", src)
            self.assertIn("for name in selected do", src)
            self.assertNotIn("import Formalizations", src)


if __name__ == "__main__":
    unittest.main()
