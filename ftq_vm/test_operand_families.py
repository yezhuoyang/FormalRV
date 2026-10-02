"""Independent admission of outputs compiled after source-family resolution."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/OperandFamilies'


class OperandFamilyTests(unittest.TestCase):
    def test_hand_resources(self):
        for latency in (70, 190):
            with self.subTest(latency=latency):
                result = execute(parse_source(EXAMPLES / f'frame{latency}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (5, latency))

    def test_machine_capacity_and_frame_latency(self):
        source = read_program(EXAMPLES / 'frame70.sysprog').replace('\r\n', '\n')
        changes = [('qubits: 5 total', 'qubits: 4 total'),
                   ('pauli_frame_update_ns: 70 ns', 'pauli_frame_update_ns: 71 ns')]
        with tempfile.TemporaryDirectory() as directory:
            for old, new in changes:
                with self.subTest(parameter=old):
                    path = Path(directory) / 'mutant.sysprog'
                    self.assertIn(old, source)
                    path.write_text(source.replace(old, new, 1), encoding='utf-8')
                    with self.assertRaises(VMError):
                        execute(parse_source(path))


if __name__ == '__main__':
    unittest.main()
