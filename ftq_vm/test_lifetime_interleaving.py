import tempfile
import unittest
from pathlib import Path
from ftq_vm.lifetime_interleaving_cases import CASES, DEST
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program


class LifetimeInterleavingTests(unittest.TestCase):
    def test_hand_and_local_peaks(self):
        for name, row in CASES.items():
            with self.subTest(name=name):
                result = execute(parse_source(DEST / f'{name}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns'],
                                  result['reserved_until_ns']), row[7:10])
                self.assertEqual([call['peak_qubits'] for call in result['calls']], row[10])

    def reject(self, name, before, after, code, extra=()):
        source = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(before, source)
        for old, new in extra:
            self.assertIn(old, source)
            source = source.replace(old, new, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'control.sysprog'
            path.write_text(source.replace(before, after, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
            self.assertEqual(caught.exception.info['code'], code, caught.exception.info)

    def test_private_footprints_cannot_alias(self):
        self.reject('private_staggered', 'call preparePair(2)', 'call preparePair(0)',
                    'DEPENDENCY_ORDER')

    def test_borrowed_footprints_cannot_share_idle_gaps(self):
        self.reject('borrowed_parallel', 'call pulse(0)', 'call pulse(1)', 'CALL_OWNERSHIP')

    def test_both_private_peaks_count(self):
        self.reject('private_parallel', 'qubits: 8 total', 'qubits: 3 total', 'QUBIT_CAPACITY')

    def test_both_factory_workspaces_count(self):
        self.reject('factory_parallel', 'qubits: 8 total', 'qubits: 5 total', 'QUBIT_CAPACITY')

    def test_service_composition_is_additional_to_ownership(self):
        self.reject('factory_parallel', 'factories: 2 total', 'factories: 1 total',
                    'SERVICE_CAPACITY')

    def test_loop_calls_keep_whole_footprints(self):
        self.reject('borrowed_parallel',
                    '  @0 ns  call pulse(1)\n  @500 ns  call pulse(0)\n',
                    '  for 0 <= i < 2 every 500 ns:\n    @0 ns  call pulse(1)\n',
                    'CALL_OWNERSHIP')

    def test_nested_calls_keep_whole_footprints(self):
        self.reject('../GadgetServices/nested', 'call pulse(1)', 'call pulse(0)',
                    'CALL_OWNERSHIP')

    def test_outside_primitive_cannot_enter_a_call_gap(self):
        self.reject('borrowed_parallel', '@500 ns  call pulse(0)', '@500 ns  H  data[1]',
                    'CALL_OWNERSHIP')

    def test_program_cannot_claim_one_local_peak(self):
        self.reject('private_parallel', 'resource { qubits: 4 total, runtime: 1100 ns }',
                    'resource { qubits: 2 total, runtime: 1100 ns }', 'PROGRAM_BUDGET')


if __name__ == '__main__':
    unittest.main()
