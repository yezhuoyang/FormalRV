"""Independent audits of caller work while a gadget retains its borrowed/private footprint."""
import json
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallerExecution'


class CallerExecutionTests(unittest.TestCase):
    def run_text(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'caller.sysprog'
            path.write_text(source, encoding='utf-8')
            return execute(parse_source(path))

    def test_hand_bounds_and_historical_peak(self):
        for row in json.loads((EXAMPLES / 'expected.json').read_text(encoding='utf-8')):
            with self.subTest(name=row['name']):
                result = execute(parse_source(EXAMPLES / (row['name'] + '.sysprog')))
                for key in ('peak_qubits', 'final_time_ns', 'reserved_peak_qubits',
                            'reserved_until_ns'):
                    self.assertEqual(result[key], row[key])
                self.assertEqual(result['calls'][0]['peak_qubits'], 2)

    def test_borrowed_qubit_remains_locked_after_its_gate_finishes(self):
        source = read_program(EXAMPLES / 'active_private.sysprog').replace('\r\n', '\n')
        source = source.replace('@2200 ns  H  data[1]', '@2200 ns  H  data[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_caller_cannot_use_ready_private_ancilla(self):
        source = read_program(EXAMPLES / 'active_private.sysprog').replace('\r\n', '\n')
        source = source.replace('@2000 ns  H  ancilla[1]', '@2000 ns  H  ancilla[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'DEPENDENCY_ORDER')

    def test_released_private_identity_stays_reserved_until_return(self):
        source = read_program(EXAMPLES / 'active_private.sysprog').replace('\r\n', '\n')
        source = source.replace('@2200 ns  H  data[1]', '@3200 ns  H  ancilla[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_concurrent_caller_ancilla_counts_toward_machine(self):
        source = read_program(EXAMPLES / 'active_private.sysprog').replace('\r\n', '\n')
        source = source.replace('machine { qubits: 4 total', 'machine { qubits: 3 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertIn(caught.exception.info['code'], ('QUBIT_CAPACITY', 'CALL_MEMORY'))


if __name__ == '__main__':
    unittest.main()
