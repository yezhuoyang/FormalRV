import unittest

from apply_qrom_resource_summary import summarize


class SummaryTests(unittest.TestCase):
    def fixture(self):
        heads = [f"define ppm0_{c}_unaryQROMSegCoh(d, W) = "
                 for c in ("Meas", "Frame", "MagicT")]
        raw_lines = [h + "(if d = 0 then 0 else 1)" for h in heads]
        summary = "\n".join(h + "(2 ^ d)" for h in heads).encode("utf-8")
        # The same text in a comment must not be replaced; preserve mixed line endings.
        raw = ("# α Σ " + raw_lines[0] + "\r\n" + raw_lines[0] + "\n" +
               raw_lines[1] + "\r\n" + raw_lines[2] + "\nresource { synthEps: 0 }\n")
        return raw.encode("utf-8"), summary

    def test_only_definition_lines_change(self):
        raw, equations = self.fixture()
        out, changes = summarize(raw, equations)
        self.assertEqual(out.splitlines(keepends=True)[0], raw.splitlines(keepends=True)[0])
        self.assertEqual(out.splitlines(keepends=True)[-1], raw.splitlines(keepends=True)[-1])
        self.assertEqual(out.count(b"\r\n"), raw.count(b"\r\n"))
        self.assertEqual(len(changes), 3)
        self.assertEqual(summarize(out, equations)[0], out)

    def test_parameter_change_is_refused(self):
        raw, equations = self.fixture()
        with self.assertRaises(ValueError):
            summarize(raw, equations.replace(b"(d, W)", b"(W, d)", 1))

    def test_duplicate_definition_is_refused(self):
        raw, equations = self.fixture()
        with self.assertRaises(ValueError):
            summarize(raw + raw.splitlines(keepends=True)[1], equations)

    def test_recursion_is_refused(self):
        raw, equations = self.fixture()
        with self.assertRaises(ValueError):
            summarize(raw, equations.replace(b"(2 ^ d)",
                b"ppm0_Meas_unaryQROMSegCoh(d, W)", 1))


if __name__ == "__main__":
    unittest.main()
