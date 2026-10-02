"""Independent timing and full-outcome audit for two data readouts and two decoders."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT
from ftq_vm.test_encoder_role_transport import local
from ftq_vm.test_physical_instrument_transport import Z_MEASURE
from ftq_vm.test_reset_coverage import density
from scripts.program_sources import read_program


SOURCE = ROOT / 'parallel_readout.sysprog'


def readout(ops, initial):
    """Keep every public outcome separately, even when its vector is zero."""
    branches = [(initial, {('c', 7): True})]
    for op in ops:
        if op.kind == 'measure':
            assert op.arg == 'Z' and len(op.qubits) == len(op.writes) == 1
            reg, wire = op.qubits[0]
            assert reg == 'data'
            branches = [(local(v, wire, projector), {**records, op.writes[0]: bool(bit)})
                        for v, records in branches
                        for bit, projector in enumerate(Z_MEASURE)]
        elif op.kind == 'decode_syndrome':
            assert all(key in records for _, records in branches for key in op.reads)
        else:
            raise AssertionError(op.kind)
    return [(tuple(sorted(records.items())), density([v], 2)) for v, records in branches]


class ParallelReadoutTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'readout.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_hand_calculated_latency_variants(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        cases = [(text, 950)]
        # Each decoder depends on its own completed measurement: max(250 + 700) = 950.
        cases.append((text.replace('react=700', 'react=900')
                      .replace('decode_syndrome=700', 'decode_syndrome=900')
                      .replace('decoder_latency_ns: 700 ns', 'decoder_latency_ns: 900 ns')
                      .replace('runtime: 950 ns', 'runtime: 1150 ns'), 1150))
        # The current contract reserves an integer rate per job: ceil(1000/400) = 3.
        cases.append((text.replace('measure=250', 'measure=400')
                      .replace('measure_ns: 250 ns', 'measure_ns: 400 ns')
                      .replace('@250 ns', '@400 ns')
                      .replace('8 bits/us', '6 bits/us')
                      .replace('runtime: 950 ns', 'runtime: 1100 ns'), 1100))
        for source, finish in cases:
            with self.subTest(finish=finish):
                result, ops = self.evaluate(source)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (finish, 2))
                self.assertEqual(len(ops), 4)
        with self.assertRaises(VMError):
            self.evaluate(cases[2][0].replace('6 bits/us', '5 bits/us'))

    def test_capacity_and_dependency_mutations_fail(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        for before, after in (
                ('decoders: 2 total', 'decoders: 1 total'),
                ('8 bits/us', '7 bits/us'),  # Two bits in 250 ns require 8 bits/us.
                ('qubits: 2 total', 'qubits: 1 total'),
                ('@250 ns', '@249 ns'),
                ('syndrome[1]', 'syndrome[0]'),
                ('measure_ns: 250 ns', 'measure_ns: 251 ns')):
            with self.subTest(change=before), self.assertRaises(VMError):
                self.evaluate(text.replace(before, after, 1))

    def test_reordering_preserves_complete_outcomes_not_enumeration(self):
        _, ops = self.evaluate(read_program(SOURCE).replace('\r\n', '\n'))
        initial = {0: 0.5, 1: 0.5j, 2: -0.5, 3: -0.5j}
        source = readout(ops, initial)
        scheduled = readout([ops[i] for i in (2, 0, 3, 1)], initial)
        self.assertEqual(len(source), 4)
        self.assertNotEqual(source, scheduled)
        self.assertEqual(sorted(source), sorted(scheduled))
        self.assertTrue(all((('c', 7), True) in records for records, _ in scheduled))
        self.assertTrue(all(abs(sum(m[i][i] for i in range(4)) - 0.25) < 1e-12
                            for _, m in scheduled))

    def test_zero_weight_outcomes_are_retained(self):
        _, ops = self.evaluate(read_program(SOURCE).replace('\r\n', '\n'))
        outputs = readout([ops[i] for i in (2, 0, 3, 1)], {0: 1})
        self.assertEqual(len(outputs), 4)
        weights = [sum(m[i][i].real for i in range(4)) for _, m in outputs]
        self.assertEqual(sorted(weights), [0, 0, 0, 1])


if __name__ == '__main__':
    unittest.main()
