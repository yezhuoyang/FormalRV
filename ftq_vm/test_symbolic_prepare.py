"""Hand calculations and refusal controls for the symbolic Lean preparation family."""
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallMemory/symbolic_prepare.sysprog'


class SymbolicPrepareTests(unittest.TestCase):
    def test_synthesized_call_indices(self):
        """Audit the changing address and time used by the Lean proof-family instances."""
        text = read_program(SOURCE).replace('\r\n', '\n')
        header = 'program[data: 0, ancilla: n, c: 0, syndrome: 0]:'
        prefix = text.split(header)[0].replace('witness n=3', 'witness n=100000')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'instance.sysprog'
            for index in (0, 1, 7, 99999):
                with self.subTest(index=index):
                    path.write_text(prefix + header + '\n' +
                                    f'  @{index * 1100} ns  call prepare({index})\n',
                                    encoding='utf-8')
                    result = execute(parse_source(path))
                    self.assertEqual(result['operations'], 3)
                    self.assertEqual(result['peak_qubits'], 1)
                    self.assertEqual(result['reserved_peak_qubits'], 1)
                    self.assertEqual(result['final_time_ns'], (index + 1) * 1100)
                    self.assertEqual(result['reserved_until_ns'], (index + 1) * 1100)
                    self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 1)
                    self.assertEqual(result['calls'][0]['returned_ancilla_qubits'], 0)

    def test_iteration_family(self):
        source = parse_source(SOURCE)
        for n in (0, 1, 2, 3, 10, 1000):
            with self.subTest(n=n):
                result = execute(replace(source, witness={'n': n}))
                self.assertEqual(result['final_time_ns'], 1100 * n)
                self.assertEqual(result['peak_qubits'], min(n, 1))
                self.assertEqual(result['reserved_peak_qubits'], min(n, 1))
                self.assertEqual(result['reserved_until_ns'], 1100 * n)
                self.assertEqual(result['service_peaks']['ancilla_bandwidth'], min(n, 1))
                self.assertEqual(result['operations'], 3 * n)
                self.assertTrue(all(call['returned_ancilla_qubits'] == 0
                                    for call in result['calls']))

    def refuse(self, old, new):
        text = read_program(SOURCE).replace('\r\n', '\n')
        self.assertIn(old, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'changed.sysprog'
            path.write_text(text.replace(old, new, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        return caught.exception.info['code']

    def test_missing_release(self):
        self.assertIn(self.refuse('  @1100 ns  release_ancilla  count=1  ancilla[base]\n', ''),
                      ('GADGET_PRIVATE_LEAK', 'QUBIT_CAPACITY', 'LEAK'))

    def test_preparation_readiness(self):
        self.assertEqual(self.refuse('@1000 ns  H', '@999 ns  H'), 'QUBIT_BUSY')

    def test_preparation_bandwidth(self):
        self.assertEqual(self.refuse('ancilla_bandwidth: 1 qubits/us',
                                    'ancilla_bandwidth: 0 qubits/us'), 'SERVICE_CAPACITY')

    def test_overlap_cannot_reuse_one_physical_qubit(self):
        self.assertIn(self.refuse('every 1100 ns', 'every 1099 ns'),
                      ('QUBIT_CAPACITY', 'SERVICE_CAPACITY', 'CALL_QUBIT_CAPACITY'))

    def test_program_budget(self):
        self.assertEqual(self.refuse('runtime: 110000000 ns', 'runtime: 3299 ns'),
                         'PROGRAM_BUDGET')


if __name__ == '__main__':
    unittest.main()
