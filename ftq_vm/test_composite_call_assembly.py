"""Text audits for proof-directed assembly of nested, mixed gadget callers."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/GadgetServices/composite_calls.sysprog')


def change_contract(text, name, before, after):
    prefix, rest = text.split(f'spec {name}:', 1)
    contract, suffix = rest.split('\n', 2)[1:]
    assert before in contract
    return prefix + f'spec {name}:\n' + contract.replace(before, after, 1) + '\n' + suffix


class CompositeCallAssemblyTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'composite.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_two_nested_mixed_calls(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual(result['operations'], 18)
        self.assertEqual(result['peak_qubits'], 4)
        self.assertEqual(result['reserved_peak_qubits'], 4)
        self.assertEqual(result['final_time_ns'], 3500)
        self.assertEqual(result['reserved_until_ns'], 4000)
        self.assertEqual(result['reserved_service_peaks']['ancilla_bandwidth'], 2)
        self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 2)
        self.assertEqual(len(result['calls']), 10)
        for call in result['calls']:
            self.assertEqual(call['returned_ancilla_qubits'], 0)

    def test_parent_cannot_understate_children(self):
        original = read_program(SOURCE).replace('\r\n', '\n')
        for name, before, after, code in (
            ('envelope', 'ancilla_bandwidth: 1', 'ancilla_bandwidth: 0',
             'GADGET_SERVICE_BUDGET'),
            ('batch', 'gates: 1', 'gates: 0', 'GADGET_SERVICE_BUDGET'),
            ('envelope', 'qubits: 2', 'qubits: 1', 'GADGET_BUDGET'),
            ('batch', 'qubits: 2', 'qubits: 1', 'GADGET_BUDGET'),
        ):
            with self.subTest(name=name, resource=before):
                with self.assertRaises(VMError) as caught:
                    self.run_text(change_contract(original, name, before, after))
                self.assertEqual(caught.exception.info['code'], code)

    def test_call_boundary_outlasts_physical_work(self):
        text = change_contract(read_program(SOURCE).replace('\r\n', '\n'), 'program',
                               'runtime: 4000 ns', 'runtime: 3999 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'PROGRAM_BUDGET')
        self.assertEqual(caught.exception.info['reserved_until_ns'], 4000)
        self.assertEqual(caught.exception.info['final_time_ns'], 3500)

    def test_outer_boundary_protects_idle_gap(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            '@0 ns  call envelope(1, 3)', '@3500 ns  call envelope(0, 3)')
        text = change_contract(text, 'program', 'runtime: 4000 ns', 'runtime: 7500 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_private_ancillas_are_released(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            '    @1000 ns  release_ancilla  count=1  ancilla[base + i]\n', '')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')
        text = text.replace('qubits: 4 total', 'qubits: 20 total')
        text = change_contract(text, 'batch', 'qubits: 2 total', 'qubits: 4 total')
        text = change_contract(text, 'envelope', 'qubits: 2 total', 'qubits: 4 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'ANCILLA_LEAK')


if __name__ == '__main__':
    unittest.main()
