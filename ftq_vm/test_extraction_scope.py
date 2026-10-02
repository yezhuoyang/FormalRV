"""Source-linked extraction keeps caller record bases under retained round loops."""
from pathlib import Path
import tempfile
import unittest
from ftq_vm.sysprog import execute, expand, parse_source, VMError
from ftq_vm.test_decode_batching import replay_density
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ExtractionScope'
CASES = [('four', 4, 2, 7700, 2000), ('steane', 7, 6, 23100, 3500)]


class ExtractionScopeTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_original_record_base_round_count_and_machine_period(self):
        for stem, width, checks, span, latency in CASES:
            text = read_program(ROOT / f'{stem}.sysprog').replace('\r\n', '\n')
            for n in (0, 1, 2, 3, 5):
                time = n*span+latency if n else 0
                changed = text.replace('witness rv_r=3', f'witness rv_r={n}')
                changed = changed.replace(f'runtime: {3*span+latency} ns', f'runtime: {time} ns')
                result, ops = self.evaluate(changed)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']),
                                 (width+1 if n else width, time))
                expected = [('syndrome', n+i) for i in range(n*checks)]
                self.assertEqual([q for op in ops for q in op.writes], expected)
                self.assertEqual([q for op in ops for q in op.reads], expected)
                retired = [q for op in ops if op.kind == 'release_ancilla' for q in op.qubits]
                self.assertEqual(retired, [('ancilla', i) for i in range(n*checks)])

    def test_captured_syndrome_base_and_underprovisioned_decode_are_rejected(self):
        for stem, _, checks, _, latency in CASES:
            text = read_program(ROOT / f'{stem}.sysprog').replace('\r\n', '\n')
            with self.assertRaises(VMError):
                self.evaluate(text.replace('rv_r_1', 'rv_r'))
            capacity = (3*checks*1000+latency-1)//latency
            changed = text.replace('classical_data_bandwidth: 64 bits/us',
                                   f'classical_data_bandwidth: {capacity} bits/us')
            self.evaluate(changed)
            with self.assertRaises(VMError):
                self.evaluate(changed.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                              f'classical_data_bandwidth: {capacity-1} bits/us', 1))

    def test_four_code_nontrivial_syndrome_and_density(self):
        source = parse_source(ROOT / 'four.sysprog')
        ops = expand(source)[0]
        initial = {1: 2**-0.5, 14: 2**-0.5}
        result = replay_density(ops, initial)
        records = tuple((('syndrome', 3+i), bool(i % 2)) for i in range(6))
        self.assertEqual(set(result), {records})
        expected = {(i, j): a*b.conjugate() for i, a in initial.items() for j, b in initial.items()}
        for key in expected.keys() | result[records].keys():
            self.assertLess(abs(expected.get(key, 0)-result[records].get(key, 0)), 1e-12)

    def test_steane_full_instrument_matches_hand_projectors(self):
        ops = expand(parse_source(ROOT / 'steane.sysprog'))[0]
        result = replay_density(ops, {0: 1+0j}, data_width=7)
        self.assertEqual(len(result), 8)
        masks = [sum(1 << q for q in row) for row in [(3, 4, 5, 6), (1, 2, 5, 6), (0, 2, 4, 6)]]
        expected = {}
        for syndrome in range(8):
            bits = [(syndrome >> k) & 1 for k in range(3)] + [0, 0, 0]
            records = tuple((('syndrome', 3+i), bool(bits[i % 6])) for i in range(18))
            # Product of three X-check projectors on |0^7>: eight amplitudes ±1/8.
            vector = {}
            for subset in range(8):
                index = 0
                for k in range(3):
                    if subset & (1 << k):
                        index ^= masks[k]
                vector[index] = (-1 if (subset & syndrome).bit_count() % 2 else 1)/8
            expected[records] = {(i, j): a*b for i, a in vector.items() for j, b in vector.items()}
        self.assertEqual(set(result), set(expected))
        for records, density in expected.items():
            for key in density.keys() | result[records].keys():
                self.assertLess(abs(density.get(key, 0)-result[records].get(key, 0)), 1e-12)
        # Resource admission alone cannot prove the stabilizer word: removing a CNOT changes it.
        wrong = list(ops)
        del wrong[next(i for i, op in enumerate(wrong) if op.kind == 'CNOT')]
        changed = replay_density(wrong, {0: 1+0j}, data_width=7)
        self.assertNotEqual(changed, result)


if __name__ == '__main__':
    unittest.main()
