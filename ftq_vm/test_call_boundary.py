"""Independent runtime checks of ownership transfer with another gadget still active."""
import json
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallBoundary'


class CallBoundaryTests(unittest.TestCase):
    def run_text(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'boundary.sysprog'
            path.write_text(source, encoding='utf-8')
            return execute(parse_source(path))

    def test_hand_bounds_and_output_transfer(self):
        for row in json.loads((EXAMPLES / 'expected.json').read_text(encoding='utf-8')):
            with self.subTest(name=row['name']):
                result = execute(parse_source(EXAMPLES / (row['name'] + '.sysprog')))
                for key in ('peak_qubits', 'final_time_ns', 'reserved_peak_qubits',
                            'reserved_until_ns'):
                    self.assertEqual(result[key], row[key])
                self.assertEqual(len(result['calls']), 2)
                self.assertEqual([call['returned_ancilla_qubits'] for call in result['calls']],
                                 [1, 1])

    def test_caller_cannot_take_output_before_return(self):
        source = read_program(EXAMPLES / 'ancilla_outputs.sysprog').replace('\r\n', '\n')
        source = source.replace('@1000 ns  H  ancilla[0]', '@999 ns  H  ancilla[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_shared_borrowed_input_refused(self):
        source = read_program(EXAMPLES / 'ancilla_outputs.sysprog').replace('\r\n', '\n')
        source = source.replace('call work(1, 1)', 'call work(0, 1)')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_unreleased_factory_workspace_is_not_a_single_output(self):
        source = read_program(EXAMPLES / 'magic_outputs.sysprog').replace('\r\n', '\n')
        source = source.replace('  @6000 ns  release_ancilla  count=2  ancilla[base + 1:base + 2]\n', '')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'ANCILLA_LEAK')

    def test_factory_workspace_counts_toward_machine_qubits(self):
        source = read_program(EXAMPLES / 'magic_outputs.sysprog').replace('\r\n', '\n')
        source = source.replace('machine { qubits: 8 total', 'machine { qubits: 7 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertIn(caught.exception.info['code'], ('QUBIT_CAPACITY', 'CALL_MEMORY'))


if __name__ == '__main__':
    unittest.main()
