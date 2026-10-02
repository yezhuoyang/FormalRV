"""Independent path audits of symbolic compiler output with fresh private frames."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompactGuardedFrames'
CASES = [('fast', 3500, 4), ('gates_one', 7000, 3), ('decoder_one', 7000, 3),
         ('classical_four', 7000, 3), ('ancilla_one', 7000, 3), ('qubits_three', 7000, 3)]


class CompactGuardedFramesTests(unittest.TestCase):
    def source(self, name='fast'):
        return read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')

    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'frames.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path))

    def test_counts_and_machine_variants(self):
        for name, period, peak in CASES:
            for count in [0, 1, 2, 3]:
                with self.subTest(machine=name, count=count):
                    text = self.source(name).replace('witness n=2', f'witness n={count}')
                    result = self.run_text(text)
                    self.assertTrue(result['resource_admitted'])
                    self.assertEqual(result['paths_checked'], 4 ** count)
                    self.assertEqual(result['maximum_path_time_ns'], period * count)
                    self.assertEqual(result['maximum_reserved_until_ns'], period * count)
                    self.assertEqual(result['maximum_path_qubits'], peak if count else 2)
                    self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'], 700 * count)

    def test_each_iteration_gets_fresh_record_and_ancilla_arguments(self):
        result = self.run_text(self.source())
        for path in result['paths']:
            self.assertEqual([o['scope']['slot'] for o in path['guard_occurrences']], [0, 1, 2, 3])
        text = self.source().replace('guardedCell(0, 2*i)', 'guardedCell(0, 0)')
        text = text.replace('guardedCell(1, i*2 + 1)', 'guardedCell(1, 1)')
        with self.assertRaises(VMError):
            self.run_text(text)

    def test_reduced_service_supply_rejects_the_parallel_plan(self):
        for field, old, new in [('max_parallel_gates', '2 total', '1 total'),
                                ('decoders', '2 total', '1 total'),
                                ('classical_data_bandwidth', '8 bits/us', '4 bits/us'),
                                ('ancilla_bandwidth', '2 qubits/us', '1 qubits/us')]:
            with self.subTest(resource=field):
                text = self.source().replace(f'{field}: {old}', f'{field}: {new}', 1)
                with self.assertRaises(VMError) as error:
                    self.run_text(text)
                expected = ('SERVICE_CAPACITY' if field in ['decoders', 'classical_data_bandwidth']
                            else 'CALL_SERVICE_CAPACITY')
                self.assertEqual(error.exception.info['code'], expected)
                self.assertEqual(error.exception.info['resource'], field)

    def test_private_storage_cannot_escape_the_gadget(self):
        text = '\n'.join(line for line in self.source().splitlines()
                         if 'release_ancilla' not in line)
        with self.assertRaises(VMError):
            self.run_text(text)


if __name__ == '__main__':
    unittest.main()
