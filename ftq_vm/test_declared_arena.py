"""Declared identity bounds, relocated gadget footprints, and independent physical replay."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT
from ftq_vm.test_caller_frame import index, marginal, matrix_error
from ftq_vm.test_complete_caller import recorded_density
from ftq_vm.test_physical_instrument_transport import replay
from ftq_vm.test_reset_coverage import density
from scripts.program_sources import read_program


class DeclaredArenaTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'arena.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_identity_extent_is_not_peak_storage(self):
        text = read_program(ROOT / 'declared_offset.sysprog').replace('\r\n', '\n')
        for base in (0, 1, 2, 100000):
            with self.subTest(base=base):
                changed = text.replace('call preparePhase(2)', f'call preparePhase({base})')
                changed = changed.replace('program[data: 2, ancilla: 5,',
                                          f'program[data: 2, ancilla: {base + 3},')
                result, ops = self.evaluate(changed)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3300, 5))
                self.assertEqual(result['reserved_peak_qubits'], 5)
                self.assertEqual({q for op in ops for reg, q in op.qubits},
                                 {base, base + 1, base + 2})
                self.assertEqual(len(ops), 13)

    def test_caller_bound_and_callee_footprint_are_both_checked(self):
        text = read_program(ROOT / 'declared_offset.sysprog').replace('\r\n', '\n')
        for before, after, code in (
                ('call preparePhase(2)', 'call preparePhase(3)', 'REGISTER_BOUNDS'),
                ('gadget preparePhase[data: 0, ancilla: 3,',
                 'gadget preparePhase[data: 0, ancilla: 2,', 'GADGET_BOUNDS')):
            with self.subTest(code=code), self.assertRaises(VMError) as caught:
                self.evaluate(text.replace(before, after))
            self.assertEqual(caught.exception.info['code'], code)

    def test_relocation_retains_machine_sensitivity(self):
        text = read_program(ROOT / 'declared_offset.sysprog').replace('\r\n', '\n')
        for before, after in (
                ('qubits: 5 total', 'qubits: 4 total'),
                ('decoders: 1 total', 'decoders: 0 total'),
                ('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us'),
                ('qubit_routing_bandwidth: 6 qubits/us',
                 'qubit_routing_bandwidth: 5 qubits/us'),
                ('classical_data_bandwidth: 10 bits/us',
                 'classical_data_bandwidth: 9 bits/us')):
            with self.subTest(parameter=before), self.assertRaises(VMError):
                # Only mutate the machine field, retaining the admitted gadget obligation.
                self.evaluate(text.replace(before, after, 1))
        changed = text.replace('decoder_latency_ns: 200 ns', 'decoder_latency_ns: 201 ns')
        changed = changed.replace('react=200', 'react=201')
        changed = changed.replace('decode_syndrome=200', 'decode_syndrome=201')
        with self.assertRaises(VMError) as caught:
            self.evaluate(changed)
        self.assertEqual(caught.exception.info['code'], 'CALL_SPAN')

    def test_complete_relocated_replay_keeps_caller_coherence(self):
        source = parse_source(ROOT / 'declared_offset.sysprog')
        execute(source)
        ops = sorted(expand(source)[0], key=lambda op: (op.start, op.order))
        ports, caller = [2, 3, 4], [0, 1, 5, 6]
        # Unallocated identity coordinates 0,1 start at zero; data 0,1 occupy coordinates 5,6.
        initial = {0: .5, 1 << 5: .5, 1 << 2: .5,
                   (1 << 5) | (1 << 6) | (1 << 2): .5j}
        before = marginal(density([initial], 7), caller, ports)
        self.assertGreater(max(abs(before[a][b]) for a in range(16)
                               for b in range(16) if a != b), .1)
        actual = recorded_density(replay(ops, initial, {('c', 7): True})[-1], 7)
        expected = [[0j] * 128 for _ in range(128)]
        for a in range(16):
            for b in range(16):
                expected[index(a, 0, caller, ports)][index(b, 0, caller, ports)] = before[a][b]
        self.assertEqual(len(actual), 2)
        for records, matrix in actual.items():
            self.assertIn((('c', 7), True), records)
            outcome = dict(records)[('syndrome', 0)]
            target = [[0j] * 128 for _ in range(128)] if outcome else expected
            self.assertLess(matrix_error(matrix, target), 1e-11)


if __name__ == '__main__':
    unittest.main()
