import unittest

from apply_recursive_qrom_rows import TARGETS, checked_entries, replace_rows


class RecursiveRowsTests(unittest.TestCase):
    row = "resource { meas: (2 ^ d), frame: W, magicT: 0, synthEps: 0, bound: upper }"
    raw = ("# α resource { ignored }\r\nspec first:\n  requires 0 < d\r\n"
           "  resource { meas: 49 }\n\nspec untouched:\r\n  resource { meas: 2 }\r\n").encode()

    def test_preserves_other_bytes_and_line_endings(self):
        updated, changes = replace_rows(self.raw, {"first": self.row})
        self.assertEqual(updated, self.raw.replace(b"resource { meas: 49 }", self.row.encode()))
        self.assertEqual(len(changes), 1)
        self.assertEqual(replace_rows(updated, {"first": self.row})[0], updated)

    def test_missing_and_duplicate_rows_rejected(self):
        for raw in (b"spec first:\n", self.raw + b"spec first:\n",
                    self.raw.replace(b"  requires 0 < d", b"  resource { meas: 3 }")):
            with self.assertRaises(ValueError):
                replace_rows(raw, {"first": self.row})

    def test_injected_line_and_multiline_input_rejected(self):
        with self.assertRaises(ValueError):
            replace_rows(self.raw, {"first": self.row + "\nprogram[]:"})
        with self.assertRaises(ValueError):
            replace_rows(self.raw.replace(b"meas: 49 }", b"meas: 49\n  }"), {"first": self.row})

    def test_closed_target_set_and_no_duplicate_entries(self):
        entries = [{"path": p, "unit": u, "row": self.row}
                   for p, units in TARGETS.items() for u in units]
        self.assertEqual(set(checked_entries(entries)), set(TARGETS))
        for bad in (entries[:-1], entries + [entries[0]],
                    entries + [{"path": "../escape.qppm", "unit": "program", "row": self.row}]):
            with self.assertRaises(ValueError):
                checked_entries(bad)


if __name__ == "__main__":
    unittest.main()
