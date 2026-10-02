"""Namespace regressions for matching actual kernel guards to their build evidence."""

import unittest
from pathlib import Path

import snapshot_reusable
from validate_checked_calls import checked_exports


class CheckedExports(unittest.TestCase):
    def test_identifier_suffixes_are_not_omitted(self):
        code = """
namespace FormalRV.Example
#verify_clean compile?
#verify_clean compile!
#verify_clean compile'
end FormalRV.Example
"""
        self.assertEqual(checked_exports(code), ["FormalRV.Example.compile?",
                         "FormalRV.Example.compile!", "FormalRV.Example.compile'"])

    def test_unsupported_guard_syntax_fails_closed(self):
        with self.assertRaisesRegex(ValueError, "refusing to omit"):
            checked_exports('#verify_clean «unusual name»\n')

    def test_sibling_namespaces_do_not_share_the_first_prefix(self):
        code = """
namespace FormalRV.First
#verify_clean Capsule.ite
end FormalRV.First
namespace FormalRV.Second
#verify_clean Packet.ite
end FormalRV.Second
"""
        self.assertEqual(checked_exports(code),
                         ["FormalRV.First.Capsule.ite", "FormalRV.Second.Packet.ite"])

    def test_sections_nested_namespaces_and_absolute_guards(self):
        code = """
namespace FormalRV.Outer
section
namespace Inner
#verify_clean local_rule
#verify_clean _root_.FormalRV.Shared.rule
end Inner
end
#verify_clean outer_rule
end FormalRV.Outer
"""
        self.assertEqual(checked_exports(code), ["FormalRV.Outer.Inner.local_rule",
                         "FormalRV.Shared.rule", "FormalRV.Outer.outer_rule"])

    def test_actual_guarded_packet_export(self):
        source = Path(__file__).resolve().parents[2] / "QParamSpecPPM/GuardedProgramBranches.lean"
        exports = checked_exports(snapshot_reusable.without_comments(
            source.read_text(encoding="utf-8-sig")))
        self.assertEqual(exports, [
            "FormalRV.QParamSpecPPM.GuardedRegionComposition.Capsule.envelope",
            "FormalRV.QParamSpecPPM.GuardedRegionComposition.Capsule.ite",
            "FormalRV.QParamSpecPPM.ScopedGuardedPacket.Packet.ite",
        ])


if __name__ == "__main__":
    unittest.main()
