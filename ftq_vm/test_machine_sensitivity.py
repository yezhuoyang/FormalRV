"""An active witness for every field, including simultaneous factory and caller service use."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.machine_sensitivity import (SOURCE, CAPACITY_CONTROLS, LATENCY_HEADERS,
                                        EXPECTED_PEAKS, EXPECTED_ERRORS, changed_text, baseline)
from ftq_vm.sysprog import VMError, parse_source, execute


class MachineSensitivityTests(unittest.TestCase):
    def test_mixed_workload_hand_peaks(self):
        result = baseline()
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (6, 23800))
        self.assertEqual(result['service_peaks'], EXPECTED_PEAKS)
        # The opaque parent contract reserves more than its momentary internal traffic.
        self.assertEqual(result['reserved_service_peaks']['classical_data_bandwidth'], 40)

    def test_all_machine_fields_are_live_constraints(self):
        original = parse_source(SOURCE)
        changes = dict(CAPACITY_CONTROLS)
        changes.update({name: original.machine[name] + 1 for name in LATENCY_HEADERS})
        self.assertEqual(set(changes), set(original.machine))
        # Factory holds (owner decision 2026-10-07): a magic request is held for its factory's own
        # `latency`; magic_state_latency_ns applies only to a factory contract without one, and this
        # reader requires a latency in every factory contract, so the field is not live here.
        changes.pop('magic_state_latency_ns', None)
        for parameter, value in changes.items():
            with self.subTest(parameter=parameter), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'mutation.sysprog'
                path.write_text(changed_text(parameter, value), encoding='utf-8')
                mutated = parse_source(path)
                self.assertEqual(mutated.body, original.body)
                self.assertEqual(mutated.gadgets, original.gadgets)
                self.assertEqual(mutated.specs, original.specs)
                self.assertEqual({k for k in original.machine
                                  if original.machine[k] != mutated.machine[k]}, {parameter})
                with self.assertRaises(VMError) as caught:
                    execute(mutated)
                # Refusal must come from execution or its resource contracts, not header mismatch.
                self.assertEqual(caught.exception.info['code'], EXPECTED_ERRORS[parameter])
                if parameter in EXPECTED_PEAKS:
                    self.assertEqual(caught.exception.info['resource'], parameter)
                    self.assertEqual(caught.exception.info['required'], EXPECTED_PEAKS[parameter])
                    self.assertEqual(caught.exception.info['capacity'], value)


if __name__ == '__main__':
    unittest.main()
