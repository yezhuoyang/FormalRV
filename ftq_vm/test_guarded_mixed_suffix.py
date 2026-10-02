"""Nested guarded contracts interleave with variable-length caller frame-update loops."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/GuardedInstrument/mixed_suffix.sysprog')


class GuardedMixedSuffixTests(unittest.TestCase):
    def audit(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mixed.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path))

    def reject(self, changes, code):
        text = read_program(SOURCE).replace('\r\n', '\n')
        for old, new in changes:
            self.assertIn(old, text)
            text = text.replace(old, new)
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)

    def test_all_paths_and_empty_loop(self):
        for count in (0, 1, 2, 3):
            with self.subTest(count=count):
                finish = 4000 * count + 250 * (count + count // 2)
                text = (read_program(SOURCE).replace('\r\n', '\n')
                        .replace('witness n=3', f'witness n={count}')
                        .replace('runtime_min: 6000 ns', f'runtime_min: {2000 * count} ns')
                        .replace('runtime: 13000 ns', f'runtime: {finish} ns'))
                result = self.audit(text)
                self.assertTrue(result['resource_admitted'])
                self.assertEqual(result['paths_checked'], 2 ** (2 * count))
                self.assertTrue(all(path['final_time_ns'] == finish for path in result['paths']))
                self.assertEqual(result['maximum_reserved_until_ns'], finish)
                self.assertEqual(result['maximum_path_qubits'], 1)
                self.assertEqual(result['maximum_reserved_qubits'], 1)
                self.assertEqual(result['lower_bound_evidence']['time_ns'],
                                 500 + 2000 * count if count else 0)

    def test_classical_bandwidth(self):
        self.reject([('classical_data_bandwidth: 4 bits/us',
                      'classical_data_bandwidth: 3 bits/us')], 'SERVICE_CAPACITY')

    def test_decoder_count(self):
        self.reject([('decoders: 1 total', 'decoders: 0 total')], 'SERVICE_CAPACITY')

    def test_gate_slot_is_reserved_even_when_guard_skips(self):
        self.reject([('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total')],
                    'CALL_SERVICE_CAPACITY')

    def test_decoder_latency(self):
        self.reject([('decoder_latency_ns: 1000 ns', 'decoder_latency_ns: 1001 ns')],
                    'DECODE_REQUIRED')

    def test_frame_latency(self):
        self.reject([('pauli_frame_update_ns: 250 ns', 'pauli_frame_update_ns: 251 ns')],
                    'GUARD_NOT_READY')

    def test_future_caller_record_is_not_available(self):
        self.reject([('c[2*i+j] -> pauli_frame_update',
                      'c[2*i+j+2] -> pauli_frame_update')], 'RECORD_NOT_READY')

    def test_faster_decoder_changes_the_lower_bound(self):
        text = (read_program(SOURCE).replace('\r\n', '\n')
                .replace('react=1000', 'react=750')
                .replace('decode_syndrome=1000', 'decode_syndrome=750')
                .replace('decoder_latency_ns: 1000 ns', 'decoder_latency_ns: 750 ns')
                .replace('runtime_min: 6000 ns', 'runtime_min: 6250 ns')
                .replace('runtime_min: 2000 ns', 'runtime_min: 1500 ns')
                .replace('runtime_min: 1000 ns', 'runtime_min: 750 ns'))
        result = self.audit(text)
        # The VM reserves integral bits/us for each operation: a 750 ns one-bit decoder
        # reserves 2 bits/us, hence 1500 units of work instead of 1000. Six such decoders
        # raise the rounded classical-work floor to 6250 ns despite shorter decoder work.
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 6250)
        self.assertEqual(result['maximum_path_time_ns'], 13000)
        self.assertTrue(all(path['lower_bound_evidence']['service_time_ns']['decoders'] == 4500
                            for path in result['paths']))
        self.assertTrue(all(path['lower_bound_evidence']['service_time_ns']
                            ['classical_data_bandwidth'] == 6250 for path in result['paths']))


if __name__ == '__main__':
    unittest.main()
