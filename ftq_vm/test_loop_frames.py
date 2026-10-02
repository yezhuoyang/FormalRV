"""Changing loop widths reserve SSA names separately from the live physical qubit peak."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_maintenance_quantum import primitive
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/LoopFrames'
CASES = [('slow', 1700, 130, 2), ('fast', 900, 70, 4)]


class LoopFramesTests(unittest.TestCase):
    def load(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_zero_and_changing_iterations_exact_resources(self):
        for name, reset, gate, bandwidth in CASES:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in range(4):
                result, ops = self.load(original.replace('witness n=3', f'witness n={count}'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']),
                                 (count, count * (reset + count * gate)))
                allocations = [op for op in ops if op.kind == 'request_ancilla']
                releases = [op for op in ops if op.kind == 'release_ancilla']
                gates = [op for op in ops if op.kind == 'H']
                self.assertEqual(len(allocations), count)
                self.assertEqual(len(releases), count)
                self.assertEqual(len(gates), count * (count + 1) // 2)
                self.assertEqual([op.qubits for op in allocations],
                                 [tuple(('ancilla', i * count + j) for j in range(i + 1))
                                  for i in range(count)])
                self.assertEqual([op.qubits for op in releases], [op.qubits for op in allocations])
                self.assertEqual([op.start for op in releases],
                                 [i * (reset + count * gate) + reset + (i + 1) * gate
                                  for i in range(count)])
                if count == 3:
                    self.assertEqual(result['service_peaks']['ancilla_bandwidth'], bandwidth)

    def test_live_peak_is_not_the_nine_reserved_names(self):
        for name, _, _, _ in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            result, ops = self.load(text)
            names = [q for op in ops if op.kind == 'request_ancilla' for q in op.qubits]
            self.assertEqual(len(names), 6)
            self.assertEqual(len(set(names)), 6)
            self.assertEqual(max(i for _, i in names), 8)
            self.assertEqual(result['peak_qubits'], 3)
            with self.assertRaises(VMError):
                self.load(text.replace('qubits: 3 total', 'qubits: 2 total', 1))

    def test_parametric_frames_on_larger_admitted_machines(self):
        # The all-n SSA theorem does not claim the original three-qubit machine
        # admits arbitrary n. Scale the explicit machine and program inputs here.
        for name, reset, gate, bandwidth in CASES:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in (4, 5, 8, 12, 24):
                with self.subTest(machine=name, n=count):
                    capacity = (count * 1000 + reset - 1) // reset
                    duration = count * (reset + count * gate)
                    text = (original.replace('witness n=3', f'witness n={count}')
                            .replace('qubits: 3 total', f'qubits: {count} total')
                            .replace(f'runtime: {3 * (reset + 3 * gate)} ns',
                                     f'runtime: {duration} ns')
                            .replace(f'ancilla_bandwidth: {bandwidth} qubits/us',
                                     f'ancilla_bandwidth: {capacity} qubits/us'))
                    result, ops = self.load(text)
                    births = [key for op in ops if op.kind == 'request_ancilla'
                              for key in op.qubits]
                    expected = [('ancilla', i * count + j)
                                for i in range(count) for j in range(i + 1)]
                    self.assertEqual(births, expected)
                    self.assertEqual(len(set(births)), count * (count + 1) // 2)
                    self.assertEqual(result['peak_qubits'], count)
                    self.assertEqual(result['final_time_ns'], duration)
                    self.assertEqual(result['service_peaks']['ancilla_bandwidth'], capacity)
                    with self.assertRaises(VMError):
                        self.load(text.replace(f'ancilla_bandwidth: {capacity} qubits/us',
                                               f'ancilla_bandwidth: {capacity - 1} qubits/us'))

    def test_machine_bandwidth_and_latencies_are_binding(self):
        for name, reset, gate, bandwidth in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            mutations = [
                text.replace(f'ancilla_bandwidth: {bandwidth} qubits/us',
                             f'ancilla_bandwidth: {bandwidth - 1} qubits/us'),
                text.replace(f'reset_ns: {reset} ns', f'reset_ns: {reset + 1} ns')
                    .replace(f'request_ancilla={reset}', f'request_ancilla={reset + 1}'),
                text.replace(f'gate1q_ns: {gate} ns', f'gate1q_ns: {gate + 1} ns')
                    .replace(f'gate1q={gate}', f'gate1q={gate + 1}'),
            ]
            for changed in mutations:
                with self.assertRaises(VMError) as caught:
                    self.load(changed)
                self.assertNotEqual(caught.exception.info['code'], 'HEADER_MISMATCH')

    def test_no_recycled_ssa_names_or_missing_retirement(self):
        text = read_program(ROOT / 'slow.sysprog').replace('\r\n', '\n')
        self.assertIn('i*(n - 1 + 1)', text)
        with self.assertRaises(VMError):
            self.load(text.replace('i*(n - 1 + 1)', '0'))
        missing = '\n'.join(line for line in text.splitlines()
                            if 'rv_release_present' not in line and 'release_ancilla' not in line)
        with self.assertRaises(VMError):
            self.load(missing)

    def test_prepared_quantum_addresses_and_gate_multiplicity(self):
        for name, _, _, _ in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            _, ops = self.load(text)
            state = [1.0] + [0.0] * 511
            for op in ops:
                if op.kind == 'H':
                    state = primitive(state, 'H', [q for _, q in op.qubits])
            # Starting in zero makes all freshly allocated/reset wires zero. Unused
            # reserved names 1, 2 and 5 stay zero; exactly six used wires become plus.
            used = (0, 3, 4, 6, 7, 8)
            mask = sum(1 << q for q in used)
            expected = [0.125 if i & ~mask == 0 else 0.0 for i in range(512)]
            self.assertLess(max(abs(a - b) for a, b in zip(state, expected)), 1e-12)


if __name__ == '__main__':
    unittest.main()
