"""Local proof reuse must still satisfy whole-caller capacities and exclusive call footprints."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

PATH = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallStorage/rebound_pair.sysprog'


class ReboundPairTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'caller.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_concurrent_instances_have_summed_resources(self):
        result = execute(parse_source(PATH))
        self.assertEqual(result['operations'], 8)
        self.assertEqual(result['final_time_ns'], 6000)
        self.assertEqual(result['peak_qubits'], 6)
        self.assertEqual(result['reserved_peak_qubits'], 6)
        self.assertEqual(len(result['service_peaks']), 6)
        self.assertTrue(all(value == 2 for value in result['service_peaks'].values()))
        self.assertTrue(all(value == 2 for value in result['reserved_service_peaks'].values()))

    def test_sequential_calls_trade_time_for_qubits_and_services(self):
        result = execute(parse_source(PATH.with_name('rebound_pair_sequential.sysprog')))
        self.assertEqual(result['operations'], 8)
        self.assertEqual(result['final_time_ns'], 12000)
        self.assertEqual(result['peak_qubits'], 3)
        self.assertEqual(result['reserved_peak_qubits'], 3)
        self.assertTrue(all(value == 1 for value in result['service_peaks'].values()))
        self.assertTrue(all(value == 1 for value in result['reserved_service_peaks'].values()))

    def test_production_cannot_use_the_output_before_preparation_finishes(self):
        text = read_program(PATH).replace('\r\n', '\n').replace(
            '@1000 ns  ancilla[base] request_magic', '@999 ns  ancilla[base] request_magic')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'QUBIT_BUSY')
        self.assertEqual(caught.exception.info['time_ns'], 999)

    def test_each_shared_service_requires_two_slots_or_rate_units(self):
        text = read_program(PATH).replace('\r\n', '\n')
        match = re.search(r'machine \{[^}]+\}', text)
        for name in ('factories', 'max_parallel_gates', 'decoders', 'classical_data_bandwidth',
                     'qubit_routing_bandwidth', 'ancilla_bandwidth'):
            with self.subTest(service=name):
                machine = re.sub(r'\b' + name + r': \d+', name + ': 1', match[0])
                changed = text[:match.start()] + machine + text[match.end():]
                if name == 'factories':
                    changed = changed.replace('factories=2', 'factories=1')
                with self.assertRaises(VMError) as caught:
                    self.run_text(changed)
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_local_qubit_proofs_do_not_authorize_five_qubit_caller(self):
        text = read_program(PATH).replace('\r\n', '\n').replace('qubits: 8 total', 'qubits: 5 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')

    def test_rebinding_both_instances_to_same_base_is_rejected(self):
        text = read_program(PATH).replace('\r\n', '\n').replace('call produceMagic(40 + 3*i)',
                                                     'call produceMagic(40)')
        with self.assertRaises(VMError):
            self.run_text(text)

    def test_caller_must_release_each_returned_output(self):
        text = read_program(PATH).replace('\r\n', '\n')
        text = text.replace('    @6000 ns  release_ancilla  count=1  ancilla[40 + 3*i]\n', '')
        with self.assertRaises(VMError):
            self.run_text(text)


if __name__ == '__main__':
    unittest.main()
