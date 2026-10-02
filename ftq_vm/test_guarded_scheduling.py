"""Audit every syntactic branch of the compiler's guarded scheduling fixtures."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardedScheduling'


class GuardedSchedulingTests(unittest.TestCase):
    def source(self, name):
        return read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')

    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'guarded.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path))

    def test_all_paths_match_hand_upper_bounds(self):
        for name, count, time, qubits in [
            ('fast', 4, 2500, 4), ('gates_one', 4, 3500, 4),
            ('decoder_one', 4, 3200, 4), ('classical_four', 4, 2800, 4),
            ('closed_private', 2, 3500, 5), ('nested', 3, 3000, 4),
            ('opaque', 4, 2500, 4),
        ]:
            with self.subTest(name=name):
                result = self.run_text(self.source(name))
                self.assertTrue(result['resource_admitted'])
                self.assertEqual(result['paths_checked'], count)
                self.assertEqual(max(p['final_time_ns'] for p in result['paths']), time)
                self.assertEqual(max(p['peak_qubits'] for p in result['paths']), qubits)

    def test_capacities_change_admission(self):
        for field, old, new in [('max_parallel_gates', '2 total', '1 total'),
                                ('decoders', '2 total', '1 total'),
                                ('classical_data_bandwidth', '8 bits/us', '4 bits/us')]:
            with self.subTest(resource=field):
                text = self.source('fast').replace(f'{field}: {old}', f'{field}: {new}', 1)
                with self.assertRaises(VMError) as error:
                    self.run_text(text)
                self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
                self.assertEqual(error.exception.info['resource'], field)

    def test_one_gate_phase_boundary_is_exact(self):
        text = self.source('gates_one')
        self.assertIn('@2000 ns  c[1] -> pauli_frame_update', text)
        self.assertIn('@2500 ns  H  data[3]', text)
        # Move the complete second selector/guard scope 1 ns earlier. Its selector
        # still finishes before its H, but the two H windows overlap for 1 ns.
        text = text.replace('@2000 ns  c[1]', '@1999 ns  c[1]')
        text = text.replace('@2500 ns  H  data[3]', '@2499 ns  H  data[3]')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'max_parallel_gates')

    def test_opaque_calls_keep_full_service_reservations(self):
        text = self.source('opaque').replace('max_parallel_gates: 2 total',
                                              'max_parallel_gates: 1 total')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'CALL_SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'max_parallel_gates')

    def test_selector_remains_mandatory_on_skipped_paths(self):
        text = self.source('fast').replace('  @1000 ns  c[0] -> pauli_frame_update\n', '')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'GUARD_SELECTOR_SERVICE')

    def test_body_waits_for_the_selector(self):
        text = self.source('fast').replace('@1500 ns  H  data[2]', '@1499 ns  H  data[2]')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'GUARD_NOT_READY')

    def test_positive_ancilla_bandwidth_is_required_on_taken_path(self):
        text = self.source('closed_private').replace('ancilla_bandwidth: 2 qubits/us',
                                                      'ancilla_bandwidth: 0 qubits/us')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'ancilla_bandwidth')

    def test_private_allocation_must_be_released(self):
        original = self.source('closed_private')
        self.assertEqual(original.count('release_ancilla'), 1)
        text = '\n'.join(line for line in original.splitlines() if 'release_ancilla' not in line)
        with self.assertRaises(VMError):
            self.run_text(text)

    def test_optional_work_does_not_justify_an_all_path_lower_bound(self):
        text = self.source('fast').replace('runtime_min: 700 ns', 'runtime_min: 2500 ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_skipped_gadget_still_owns_its_whole_window(self):
        text = self.source('opaque') + '  @1500 ns  H  data[2]\n'
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'CALL_OWNERSHIP')

    def test_selector_latency_moves_the_dependency_fence(self):
        text = self.source('fast').replace('pauli_frame_update_ns: 500 ns',
                                            'pauli_frame_update_ns: 501 ns')
        text = text.replace('pauli_frame_update=500', 'pauli_frame_update=501')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'GUARD_NOT_READY')

    def test_conditional_transfer_cannot_supply_a_later_guard(self):
        text = self.source('fast').replace('@1500 ns  H  data[2]',
                                            '@1500 ns  c[1] -> pauli_frame_update')
        text = text.replace('  @1000 ns  c[1] -> pauli_frame_update\n', '')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'GUARD_SELECTOR_SERVICE')

    def test_repeated_selector_keys_require_repeated_traffic(self):
        text = self.source('fast').replace('when c[0]:', 'when c[0], c[0]:')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'GUARD_SELECTOR_SERVICE')
        line = '  @1000 ns  c[0] -> pauli_frame_update\n'
        result = self.run_text(text.replace(line, line + line))
        self.assertTrue(result['resource_admitted'])
        self.assertEqual(result['maximum_path_time_ns'], 2500)

    def test_selector_loop_preserves_scopes_and_all_completion_times(self):
        header = self.source('fast').split('program[data:', 1)[0]
        header = header.replace('runtime: 2500 ns', 'runtime: 3000 ns')
        text = header + '''program[data: 4, ancilla: 2, c: 2, syndrome: 0]:
  @0 ns measure basis=Z data[0] -> c[0]
  @0 ns measure basis=Z data[1] -> c[1]
  @300 ns c[0] -> decode_syndrome rounds=1
  @300 ns c[1] -> decode_syndrome rounds=1
  for 0 <= i < 2 every 500 ns:
    @1000 ns c[i] -> pauli_frame_update
  when c[0], c[1]:
    @2000 ns H data[2]
'''
        result = self.run_text(text)
        self.assertEqual(result['paths_checked'], 2)
        self.assertEqual(result['maximum_path_time_ns'], 3000)
        self.assertEqual(result['maximum_path_qubits'], 4)
        with self.assertRaises(VMError) as error:
            self.run_text(text.replace('@2000 ns H', '@1999 ns H'))
        self.assertEqual(error.exception.info['code'], 'GUARD_NOT_READY')


if __name__ == '__main__':
    unittest.main()
