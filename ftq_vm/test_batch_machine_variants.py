"""Same nested program on distinct machines, plus single-field refusal checks."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GadgetServices'
CASES = [('fast_prepare', 400, 100, 3), ('gate_limited', 250, 900, 4),
         ('slow_prepare', 1750, 100, 1)]


class BatchMachineVariantTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def source(self, name):
        return read_program(ROOT / f'quantified_nested_{name}.sysprog').replace('\r\n', '\n')

    def test_hand_calculated_machine_dependent_times(self):
        for name, reset, gate, bandwidth in CASES:
            for left, right in [(0, 0), (0, 2), (3, 2), (11, 4)]:
                with self.subTest(machine=name, counts=(left, right)):
                    text = self.source(name).replace('witness n=3, m=2, epoch=0',
                                                     f'witness n={left}, m={right}, epoch=0')
                    result = self.run_text(text)
                    count = left + right
                    self.assertEqual(result['final_time_ns'], count * max(reset, gate))
                    self.assertEqual(result['reserved_until_ns'], count * max(reset, gate))
                    self.assertEqual(result['peak_qubits'], 2 if count else 1)
                    self.assertEqual(result['reserved_peak_qubits'], 2 if count else 1)
                    self.assertEqual(result['service_peaks']['ancilla_bandwidth'],
                                     (1000 + reset - 1) // reset if count else 0)
                    self.assertLessEqual(result['service_peaks']['ancilla_bandwidth'], bandwidth)

    def test_insufficient_capacity_refused_on_every_machine(self):
        for name, _, _, bandwidth in CASES:
            for field, value in [('ancilla_bandwidth', bandwidth - 1),
                                 ('max_parallel_gates', 0), ('qubits', 1)]:
                with self.subTest(machine=name, field=field):
                    text = self.source(name)
                    match = re.search(r'machine \{[^}]+\}', text)
                    changed = re.sub(rf'({field}: )\d+', rf'\g<1>{value}', match[0])
                    text = text[:match.start()] + changed + text[match.end():]
                    with self.assertRaises(VMError) as caught:
                        self.run_text(text)
                    self.assertIn(caught.exception.info['code'],
                                  ['SERVICE_CAPACITY', 'QUBIT_CAPACITY'])


if __name__ == '__main__':
    unittest.main()
