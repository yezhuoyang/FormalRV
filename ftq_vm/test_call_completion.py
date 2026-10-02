import tempfile
import unittest
from pathlib import Path
from ftq_vm.call_completion_cases import CASES, DEST
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program


class CallCompletionTests(unittest.TestCase):
    def test_source_return_horizons(self):
        for name, (_, _, peak, finish, horizon) in CASES.items():
            with self.subTest(name=name):
                result = execute(parse_source(DEST / f'{name}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns'],
                                  result['reserved_until_ns']), (peak, finish, horizon))

    def reject(self, name, before, after, code):
        text = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(before, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'control.sysprog'
            path.write_text(text.replace(before, after, 1), encoding='utf-8')
            with self.assertRaises(VMError) as error:
                execute(parse_source(path))
            self.assertEqual(error.exception.info['code'], code, error.exception.info)

    def test_primitive_completion_does_not_discharge_program_runtime(self):
        self.reject('late_return', 'runtime: 1500 ns', 'runtime: 600 ns', 'PROGRAM_BUDGET')

    def test_empty_callee_still_has_a_return_deadline(self):
        self.reject('empty_call', 'runtime: 1500 ns', 'runtime: 0 ns', 'PROGRAM_BUDGET')

    def test_empty_nested_callee_cannot_outlive_parent(self):
        self.reject('nested_empty', '() spans 2000 ns:', '() spans 1000 ns:', 'CALL_SPAN')

    def test_callee_runtime_spec_bounds_parameterized_span(self):
        self.reject('parameter_span', 'runtime: 2000 ns', 'runtime: 1000 ns', 'GADGET_BUDGET')


if __name__ == '__main__':
    unittest.main()
