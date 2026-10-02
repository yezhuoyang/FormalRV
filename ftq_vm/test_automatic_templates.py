"""Independent text checks for the nested caller used by automatic Lean specialization."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

PATH = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallStorage/automatic_nested.sysprog'
SERVICES = ('factories', 'max_parallel_gates', 'decoders', 'classical_data_bandwidth',
            'qubit_routing_bandwidth', 'ancilla_bandwidth')


class AutomaticTemplateTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'nested.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_nested_transfers_and_descending_addresses(self):
        result = execute(parse_source(PATH))
        self.assertEqual(result['operations'], 16)
        self.assertEqual(result['peak_qubits'], 12)
        self.assertEqual(result['reserved_peak_qubits'], 12)
        self.assertEqual(result['final_time_ns'], 6000)
        self.assertTrue(all(value == 4 for value in result['service_peaks'].values()))
        self.assertTrue(all(value == 4 for value in result['reserved_service_peaks'].values()))

    def test_different_loop_instances_match_hand_calculation(self):
        for count in (0, 1, 2, 3, 5, 8):
            with self.subTest(count=count):
                text = read_program(PATH).replace('\r\n', '\n').replace('i < 4', f'i < {count}')
                text = text.replace('factories=4', f'factories={max(1, count)}')
                text = text.replace('qubits: 12 total', f'qubits: {3 * count} total')
                machine = re.search(r'machine \{[^}]+\}', text)
                declaration = machine[0]
                for name in SERVICES:
                    declaration = re.sub(r'\b' + name + r': \d+',
                                         name + f': {max(1, count)}', declaration)
                text = text[:machine.start()] + declaration + text[machine.end():]
                result = self.run_text(text)
                self.assertEqual(result['operations'], 4 * count)
                self.assertEqual(result['peak_qubits'], 3 * count)
                self.assertEqual(result['reserved_peak_qubits'], 3 * count)
                self.assertEqual(result['final_time_ns'], 6000 if count else 0)

    def test_every_shared_capacity_must_cover_all_four_calls(self):
        text = read_program(PATH).replace('\r\n', '\n')
        machine = re.search(r'machine \{[^}]+\}', text)
        for name in SERVICES:
            with self.subTest(service=name):
                declaration = re.sub(r'\b' + name + r': \d+', name + ': 3', machine[0])
                changed = text[:machine.start()] + declaration + text[machine.end():]
                if name == 'factories':
                    changed = changed.replace('factories=4', 'factories=3')
                with self.assertRaises(VMError) as caught:
                    self.run_text(changed)
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_nested_return_cannot_drop_output_ownership(self):
        text = read_program(PATH).replace('\r\n', '\n').replace(
            '    @6000 ns  release_ancilla  count=1  ancilla[100 - 3*i]\n', '')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'ANCILLA_LEAK')

    def test_nested_calls_cannot_share_their_private_factory_workspace(self):
        text = read_program(PATH).replace('\r\n', '\n').replace('with ancilla[base + 1:base + 2]',
                                                     'with ancilla[101:102]')
        with self.assertRaises(VMError):
            self.run_text(text)


if __name__ == '__main__':
    unittest.main()
