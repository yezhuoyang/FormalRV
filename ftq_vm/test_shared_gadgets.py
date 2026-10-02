"""Independent audit of simultaneous disjoint gadget calls in one physical identity space."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT
from ftq_vm.test_complete_caller import recorded_density
from ftq_vm.test_physical_instrument_transport import replay
from ftq_vm.test_reset_coverage import density
from ftq_vm.test_caller_frame import marginal, matrix_error
from scripts.program_sources import read_program


def parallel_source():
    text = read_program(ROOT / 'declared_offset.sysprog').replace('\r\n', '\n')
    first, rest = text.split('spec preparePhase:', 1)
    for before, after in (
            ('qubits: 5 total', 'qubits: 8 total'),
            ('decoders: 1 total', 'decoders: 2 total'),
            ('classical_data_bandwidth: 10 bits/us', 'classical_data_bandwidth: 20 bits/us'),
            ('qubit_routing_bandwidth: 6 qubits/us', 'qubit_routing_bandwidth: 12 qubits/us'),
            ('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 4 qubits/us'),
            ('max_parallel_gates: 2 total', 'max_parallel_gates: 4 total')):
        first = first.replace(before, after)
    text = first + 'spec preparePhase:' + rest
    text = text.replace('(base) spans', '(base, record) spans')
    text = text.replace('syndrome[0]', 'syndrome[record]')
    text = text.replace('resource { qubits: 5 total', 'resource { qubits: 8 total')
    text = text.replace('program[data: 2, ancilla: 5, c: 1, syndrome: 1]',
                        'program[data: 2, ancilla: 8, c: 1, syndrome: 2]')
    return text.replace('call preparePhase(2)',
                        'call preparePhase(2, 0)\n  @0 ns  call preparePhase(5, 1)')


class SharedGadgetTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'parallel.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_disjoint_calls_overlap_without_doubling_runtime(self):
        result, ops = self.evaluate(parallel_source())
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3300, 8))
        self.assertEqual(result['reserved_peak_qubits'], 8)
        self.assertEqual(len(ops), 26)
        self.assertEqual({q for op in ops for reg, q in op.qubits}, set(range(2, 8)))

    def test_shared_services_must_cover_both_call_reservations(self):
        for before, after in (
                ('qubits: 8 total', 'qubits: 7 total'),
                ('decoders: 2 total', 'decoders: 1 total'),
                ('classical_data_bandwidth: 20 bits/us', 'classical_data_bandwidth: 19 bits/us'),
                ('qubit_routing_bandwidth: 12 qubits/us', 'qubit_routing_bandwidth: 11 qubits/us'),
                ('ancilla_bandwidth: 4 qubits/us', 'ancilla_bandwidth: 3 qubits/us'),
                ('max_parallel_gates: 4 total', 'max_parallel_gates: 3 total')):
            with self.subTest(field=before), self.assertRaises(VMError):
                self.evaluate(parallel_source().replace(before, after, 1))

    def test_call_boundary_aliases_and_record_collisions_fail(self):
        for args in ('4, 1', '5, 0'):
            with self.subTest(args=args), self.assertRaises(VMError):
                self.evaluate(parallel_source().replace('preparePhase(5, 1)',
                                                        f'preparePhase({args})'))

    def test_chronological_and_call_order_replay_agree_on_all_records(self):
        _, ops = self.evaluate(parallel_source())
        initial = {0: .5, 1 << 8: .5, 1 << 2: .5j, (1 << 2) | (1 << 9): .5}
        before = marginal(density([initial], 10), [8, 9], list(range(8)))
        self.assertGreater(abs(before[0][1]), .1)
        incoming = {('c', 7): True}
        call_order = recorded_density(replay(ops, initial, incoming)[-1], 10)
        time_order = recorded_density(replay(sorted(ops, key=lambda op: (op.start, op.order)),
                                            initial, incoming)[-1], 10)
        self.assertEqual(set(call_order), set(time_order))
        self.assertEqual(len(call_order), 4)  # Retain all public outcome combinations.
        expected = [[0j] * 1024 for _ in range(1024)]
        for i in range(4):
            for j in range(4):
                expected[i << 8][j << 8] = before[i][j]
        zero = [[0j] * 1024 for _ in range(1024)]
        for records in call_order:
            self.assertLess(matrix_error(call_order[records], time_order[records]), 1e-11)
            bits = dict(records)
            target = zero if bits[('syndrome', 0)] or bits[('syndrome', 1)] else expected
            self.assertLess(matrix_error(time_order[records], target), 1e-11)
            self.assertTrue(bits[('c', 7)])


if __name__ == '__main__':
    unittest.main()
