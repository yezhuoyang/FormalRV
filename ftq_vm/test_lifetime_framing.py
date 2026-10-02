import tempfile
import unittest
from pathlib import Path
from ftq_vm.lifetime_frame_cases import CASES, DEST
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program


class LifetimeFramingTests(unittest.TestCase):
    def test_caller_and_local_peaks(self):
        for name, (_, _, peak, finish, horizon, local_peak) in CASES.items():
            with self.subTest(name=name):
                result = execute(parse_source(DEST / f'{name}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns'],
                                  result['reserved_until_ns']), (peak, finish, horizon))
                self.assertEqual(result['calls'][0]['peak_qubits'], local_peak)

    def reject(self, name, before, after, code):
        text = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(before, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'control.sysprog'
            path.write_text(text.replace(before, after, 1), encoding='utf-8')
            with self.assertRaises(VMError) as error:
                execute(parse_source(path))
            self.assertEqual(error.exception.info['code'], code, error.exception.info)

    def test_caller_qubits_count_alongside_private_work(self):
        self.reject('private_frame', 'qubits: 8 total', 'qubits: 4 total', 'QUBIT_CAPACITY')

    def test_factory_workspace_does_not_hide_caller_data(self):
        self.reject('factory_frame', 'qubits: 8 total', 'qubits: 4 total', 'QUBIT_CAPACITY')

    def test_callee_cannot_allocate_a_live_caller_identity(self):
        self.reject('retained_frame', 'call preparePair(2)', 'call preparePair(0)',
                    'DOUBLE_ALLOCATION')

    def test_released_caller_history_remains_in_program_peak(self):
        self.reject('history_frame', 'resource { qubits: 5 total, runtime: 2100 ns }',
                    'resource { qubits: 2 total, runtime: 2100 ns }', 'PROGRAM_BUDGET')


if __name__ == '__main__':
    unittest.main()
