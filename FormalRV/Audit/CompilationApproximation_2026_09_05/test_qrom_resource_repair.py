import unittest

from repair_qrom_resource_guards import apply_equations


class ResourceRepairTests(unittest.TestCase):
    def setUp(self):
        self.old = [f"define ppm0_{c}_unaryQROMSegCoh(d, W) = old_{c}" for c in
                    ["Meas", "Frame", "MagicT"]]
        self.new = [line.split(" = ")[0] + " = (if d = 0 then (Σ j < W . 6) else 1)"
                    for line in self.old]
        self.before = ("unchanged α\r\n" + "\r\n".join(self.old) + "\r\nunchanged Σ\n").encode("utf-8")
        self.equations = ("\n".join(self.new) + "\n").encode("utf-8")

    def test_preserves_unicode_and_unrelated_bytes(self):
        after, changes = apply_equations(self.before, self.equations)
        self.assertEqual(len(changes), 3)
        for old, new in zip(self.old, self.new, strict=True):
            after = after.replace(new.encode("utf-8"), old.encode("utf-8"))
        self.assertEqual(after, self.before)

    def test_idempotent(self):
        after, _ = apply_equations(self.before, self.equations)
        self.assertEqual(apply_equations(after, self.equations), (after, []))

    def test_rejects_ambiguous_definition(self):
        with self.assertRaisesRegex(ValueError, "one saved Meas"):
            apply_equations(self.before + self.old[0].encode("utf-8"), self.equations)


if __name__ == "__main__":
    unittest.main()
