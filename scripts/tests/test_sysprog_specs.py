"""Negative controls for the specification coverage gate, using a shipped valid listing."""
from pathlib import Path
import importlib.util
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
module = importlib.util.spec_from_file_location("coverage", ROOT / "scripts/artifact_checks/check_sysprog_specs.py")
coverage = importlib.util.module_from_spec(module)
module.loader.exec_module(coverage)
VALID = coverage.stage_text(ROOT / "FormalRV/Examples/FTQVM/space_efficient.sysprog")


class CoverageControls(unittest.TestCase):
    def test_legacy_profiles_are_reported_separately_from_syntax(self):
        source = coverage.stage_text(ROOT / 'FormalRV/Examples/GadgetServices/disjoint.sysprog')
        self.assertEqual(coverage.inspect(source)['gadgets_without_service_profiles'], [])
        legacy = source.replace(', gates: 1 total, factories: 0 total, decoders: 0 total, '
            'classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, '
            'ancilla_bandwidth: 0 qubits/us', '', 1)
        result = coverage.inspect(legacy)
        self.assertFalse(result['errors'])
        self.assertEqual(result['gadgets_without_service_profiles'], ['pulse'])

    def test_partial_gadget_service_profile_is_refused(self):
        source = coverage.stage_text(ROOT / 'FormalRV/Examples/GadgetServices/disjoint.sysprog')
        self.assertFalse(coverage.inspect(source)['errors'])
        invalid = source.replace(', ancilla_bandwidth: 0 qubits/us', '', 1)
        self.assertTrue(any('incomplete service profile' in error
                            for error in coverage.inspect(invalid)['errors']))

    def test_program_erasure_is_refused(self):
        source = "program[q: 1]:\n  frame X data[0]\nresource { frames: 1 }\n"
        empty = "program[data: 9]:\n  skip\n"
        self.assertTrue(coverage.check_program_body(source, empty))
        self.assertEqual(coverage.check_program_body(empty, empty), [])
        self.assertTrue(coverage.check_program_body(empty, source))

    def test_missing_or_duplicate_program_is_refused(self):
        program = "program[data: 9]:\n  skip\n"
        for invalid in ("", "program[data: 9]:\n", program + program):
            self.assertTrue(coverage.check_program_body(program, invalid))

    def test_valid_reference(self):
        self.assertEqual(coverage.inspect(VALID)["errors"], [])

    def test_ancilla_bandwidth_is_required(self):
        old = ", ancilla_bandwidth: 64 qubits/us"
        self.assertIn(old, VALID)
        self.assertTrue(any("ancilla_bandwidth" in error for error in
                            coverage.inspect(VALID.replace(old, "", 1))["errors"]))

    def test_ancilla_bandwidth_dimension(self):
        self.assertEqual(coverage.machine_quantity("ancilla_bandwidth", "64 qubits/us"), 64)
        for value in ("64", "64 total", "64 bits/us", "64 ns"):
            with self.assertRaises(ValueError):
                coverage.machine_quantity("ancilla_bandwidth", value)

    def test_missing_machine(self):
        source = "\n".join(line for line in VALID.splitlines() if not line.startswith("machine {"))
        self.assertTrue(coverage.inspect(source)["errors"])

    def test_missing_program_budget(self):
        self.assertTrue(coverage.inspect(VALID.replace("qubits: 137 total, ", "", 1))["errors"])

    def test_new_gadget_needs_its_own_budget(self):
        self.assertTrue(coverage.inspect(VALID + "\ngadget uncovered() spans 1 ns:\n")["errors"])

    def test_duplicate_or_unknown_value_cannot_vanish(self):
        for value in ("qubits: 9739 total, qubits: 9739 total", "qubits: ?? total", "qubits: -1 total"):
            with self.subTest(value=value):
                self.assertTrue(coverage.inspect(VALID.replace("qubits: 9739 total", value))["errors"])

    def test_changed_timing_is_refused(self):
        # No `#` header by default: the machine block is the timing source.  A `# holds` header
        # that is present is still read, and a machine that disagrees with it is refused.
        machine = coverage.inspect(VALID)["machine"]
        holds = "# holds " + " ".join(f"{hold}={machine[key]}" for key, hold in coverage.TIMINGS.items())
        with_holds = holds + "\n" + VALID
        base = set(coverage.inspect(VALID)["errors"])
        self.assertEqual(set(coverage.inspect(with_holds)["errors"]), base)
        changed = with_holds.replace("gate1q_ns: 25000", "gate1q_ns: 1")
        self.assertTrue(set(coverage.inspect(changed)["errors"]) - base)

    def test_missing_factory_workspace(self):
        source = VALID.replace("workspace_qubits: 128 total, ", "")
        self.assertTrue(coverage.inspect(source)["errors"])

    def test_generated_reverse_gadget_name(self):
        source = VALID.replace("zzCheck", "!rev!zzCheck")
        self.assertEqual(coverage.inspect(source)["errors"], [])

    def test_missing_compiler_input_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            self.assertTrue(coverage.check_input(Path(directory) / "absent.machine",
                                                 coverage.inspect(VALID)))

    def test_missing_units_fail_by_name(self):
        for key, value in (("qubits", "9739 total"), ("gate1q_ns", "25000 ns"),
                           ("classical_data_bandwidth", "64 bits/us")):
            changed = VALID.replace(f"{key}: {value}", f"{key}: {value.split()[0]}")
            self.assertTrue(any("missing unit" in error for error in coverage.inspect(changed)["errors"]))

    def test_wrong_dimension_and_unknown_units(self):
        for text, message in (("9 ns", "wrong dimension"), ("9 qubits", "unknown unit")):
            with self.assertRaisesRegex(ValueError, message):
                coverage.machine_quantity("qubits", text)
        with self.assertRaisesRegex(ValueError, "wrong dimension"):
            coverage.machine_quantity("qubit_routing_bandwidth", "16 bits/us")

    def test_exact_microseconds(self):
        self.assertEqual(coverage.machine_quantity("route_latency_ns", "1 us"), 1000)
        self.assertEqual(coverage.machine_quantity("gate2q_ns", "1500 us"), 1500000)
        self.assertEqual(coverage.inspect(VALID.replace("gate1q_ns: 25000 ns",
                                                       "gate1q_ns: 25 us"))["errors"], [])
        with self.assertRaises(ValueError):
            coverage.machine_quantity("gate1q_ns", "0.5 us")

    def test_multiline_machine(self):
        changed = VALID.replace("qubits: 9739 total, ", "qubits: 9739 total,\n  ", 1)
        self.assertEqual(coverage.inspect(changed)["errors"], [])

    def test_flat_spec_is_refused(self):
        source = VALID + "\nspec { zzCheck_peak_qubits_max: 3 }\n"
        self.assertTrue(any("expected spec name:" in error for error in coverage.inspect(source)["errors"]))

    def test_wrong_spec_target_is_refused(self):
        source = VALID.replace("spec zzCheck:", "spec absentGadget:")
        self.assertTrue(any("no matching gadget" in error for error in coverage.inspect(source)["errors"]))

    def test_duplicate_named_spec_is_refused(self):
        source = VALID + "\nspec zzCheck:\n  resource { qubits: 3 total, runtime: 2925000 ns }\n"
        self.assertTrue(any("duplicate spec" in error for error in coverage.inspect(source)["errors"]))

    def test_resource_clause_needs_indentation_and_units(self):
        for source in (VALID.replace("  resource {", "resource {", 1),
                       VALID.replace("runtime: 123175000 ns", "runtime: 123175000", 1)):
            self.assertTrue(coverage.inspect(source)["errors"])


if __name__ == "__main__":
    unittest.main()
