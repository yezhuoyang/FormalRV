"""Independent ideal frame-action audit plus VM admission of actual compiler exports."""
from math import sqrt
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.test_guarded_instrument import ideal_control
from ftq_vm.test_split_binding import project
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/FrameExecution'
# i Xbar Zbar gives -YYY for Steane and +YYYYY for the five-qubit code.
CASES = [('steane_x', 7, 50, 'XXXIIII', 1),
         ('steane_y', 7, 125, 'YYYIIII', -1),
         ('five_y', 5, 80, 'YYYYY', 1),
         ('negative_x', 7, 75, 'XXXIIII', -1)]


def act(state, axes):
    result = [0j] * len(state)
    for basis, amplitude in enumerate(state):
        target, phase = basis, 1
        for wire, axis in axes:
            bit = bool(basis & (1 << wire))
            if axis == 'X':
                target ^= 1 << wire
            elif axis == 'Y':
                target ^= 1 << wire
                phase *= -1j if bit else 1j
            elif axis == 'Z':
                phase *= -1 if bit else 1
            else:
                raise AssertionError(f'unknown Pauli {axis}')
        result[target] += phase * amplitude
    return result


class FrameExecutionTests(unittest.TestCase):
    def load_text(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_complete_machine_admission(self):
        for name, width, duration, _, _ in CASES:
            source = parse_source(ROOT / f'{name}.sysprog')
            result = execute(source)
            self.assertEqual((result['peak_qubits'], result['final_time_ns']), (width, duration))
            self.assertEqual(result['operations'], 1)
            self.assertEqual(expand(source)[0][0].kind, 'pauli_frame_update')

    def test_latency_and_qubit_capacity_bind(self):
        for name, width, duration, _, _ in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            changed = (text.replace(f'pauli_frame_update={duration}',
                                    f'pauli_frame_update={duration + 1}')
                       .replace(f'pauli_frame_update_ns: {duration} ns',
                                f'pauli_frame_update_ns: {duration + 1} ns'))
            for bad in (changed, text.replace(f'qubits: {width} total',
                                               f'qubits: {width - 1} total', 1)):
                with self.assertRaises(VMError) as caught:
                    self.load_text(bad)
                self.assertNotEqual(caught.exception.info['code'], 'HEADER_MISMATCH')

    def test_conditional_overlap_and_empty_payloads(self):
        for name, duration in [('conditional_slow', 2000), ('conditional_fast', 500)]:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in (0, 1, 2):
                with self.subTest(profile=name, n=count), tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'case.sysprog'
                    path.write_text(original.replace('witness n=2', f'witness n={count}'),
                                    encoding='utf-8')
                    paths = audit_guard_paths(parse_source(path))['paths']
                    self.assertEqual([p['final_time_ns'] for p in paths],
                                     [3500 + duration, 3500 + 2 * duration])
                    self.assertTrue(all(p['peak_qubits'] == 7 for p in paths))

    def test_old_direct_overlapping_selector_is_rejected(self):
        text = read_program(ROOT / 'conditional_fast.sysprog').replace('\r\n', '\n')
        before = text.split('  @3500 ns')[0]
        old = before + '  @3500 ns  c[0:1], c[1] -> pauli_frame_update  X data[0:2]\n'
        with self.assertRaises(VMError):
            self.load_text(old)

    def test_guard_machine_and_decoded_readiness_bind(self):
        for name, capacity in [('conditional_slow', 2), ('conditional_fast', 6)]:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            mutations = {
                'decoder capacity': text.replace('decoders: 2 total', 'decoders: 0 total'),
                'classical capacity': text.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                                   f'classical_data_bandwidth: {capacity-1} bits/us'),
                'decoder latency': (text.replace('react=1500', 'react=1501')
                                   .replace('decode_syndrome=1500', 'decode_syndrome=1501')
                                   .replace('decoder_latency_ns: 1500 ns',
                                            'decoder_latency_ns: 1501 ns')),
                'missing decoder': text.replace(
                    '  @2000 ns  c[0:1] -> decode_syndrome  rounds=1\n', ''),
            }
            for parameter, changed in mutations.items():
                with self.subTest(profile=name, parameter=parameter):
                    with tempfile.TemporaryDirectory() as folder:
                        path = Path(folder) / 'case.sysprog'
                        path.write_text(changed, encoding='utf-8')
                        with self.assertRaises(VMError) as caught:
                            audit_guard_paths(parse_source(path))
                        self.assertNotEqual(caught.exception.info['code'], 'HEADER_MISMATCH')

    def test_conditional_frames_preserve_original_grouped_predicate(self):
        initial = [1 / sqrt(128)] * 128
        for name in ('conditional_slow', 'conditional_fast'):
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in (0, 1, 2):
                with tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'case.sysprog'
                    path.write_text(original.replace('witness n=2', f'witness n={count}'),
                                    encoding='utf-8')
                    branches = ideal_control(parse_source(path), initial)
                    self.assertEqual(len(branches), 4)
                    for branch in branches:
                        b0, b1 = branch.records[('c', 0)], branch.records[('c', 1)]
                        expected = project(project(initial, 0, b0), 1, b1)
                        selected = (sum([b0, b1][:count]) % 2 == 1) and b1
                        if selected:
                            expected = act(expected, [(0, 'X'), (1, 'X'), (2, 'X')])
                        self.assertLess(max(abs(a - b) for a, b in zip(branch.quantum, expected)),
                                        1e-12)

    def test_signed_source_action_on_all_basis_states_and_coherence(self):
        for name, width, _, word, sign in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            instruction = next(line for line in text.splitlines() if '@0 ns  pauli_frame' in line)
            annotations = re.findall(r'([XYZ]) data\[(\d+)(?::(\d+))?\]', instruction)
            actual = [(q, axis) for axis, lo, hi in annotations
                      for q in range(int(lo), int(hi or lo) + 1)]
            expected = [(q, axis) for q, axis in enumerate(word) if axis != 'I']
            self.assertEqual(actual, expected)
            count = 1 << width
            states = [[complex(i == basis) for i in range(count)] for basis in range(count)]
            values = [complex(i + 1, (i % 5) - 2) for i in range(count)]
            norm = sqrt(sum(abs(z) ** 2 for z in values))
            states.append([z / norm for z in values])
            for state in states:
                output = act(state, actual)
                signed = [sign * z for z in act(state, expected)]
                # The signed code representative and emitted frame have identical
                # density action. Keep the sign explicit instead of ignoring it.
                self.assertLess(max(abs(a - sign * b) for a, b in zip(output, signed)), 1e-12)
            output, signed = act(states[-1], actual), [sign * z for z in act(states[-1], expected)]
            self.assertLess(max(abs(a * b.conjugate() - c * d.conjugate())
                                for a, c in zip(output, signed)
                                for b, d in zip(output, signed)), 1e-12)

    def test_entangled_spectator_is_preserved_and_charged(self):
        values = [complex((i * 7) % 19 - 8, (i * 3) % 11 - 4) for i in range(256)]
        norm = sqrt(sum(abs(z) ** 2 for z in values))
        initial = [z / norm for z in values]
        # A nonzero two-by-two minor rules out a product with spectator qubit 7.
        self.assertGreater(abs(initial[0] * initial[129] - initial[1] * initial[128]), 1e-6)

        def marginal(states, a, b):
            return sum(state[a * 128 + i] * state[b * 128 + i].conjugate()
                       for state in states for i in range(128))

        for name in ('conditional_slow', 'conditional_fast'):
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            enlarged = original.replace('qubits: 7 total', 'qubits: 8 total').replace(
                'program[data: 7,', 'program[data: 8,')
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'caller.sysprog'
                path.write_text(enlarged, encoding='utf-8')
                source = parse_source(path)
                self.assertTrue(all(p['peak_qubits'] == 8
                                    for p in audit_guard_paths(source)['paths']))
                branches = ideal_control(source, initial)
                self.assertEqual(len(branches), 4)
                for branch in branches:
                    b0, b1 = branch.records[('c', 0)], branch.records[('c', 1)]
                    expected = project(project(initial, 0, b0), 1, b1)
                    if (b0 != b1) and b1:
                        expected = act(expected, [(0, 'X'), (1, 'X'), (2, 'X')])
                    self.assertLess(max(abs(a - b) for a, b in zip(branch.quantum, expected)),
                                    1e-12)
                for a in range(2):
                    for b in range(2):
                        self.assertAlmostEqual(marginal([x.quantum for x in branches], a, b),
                                               marginal([initial], a, b))
                # Leaving the original machine capacity cannot hide the caller's extra qubit.
                path.write_text(enlarged.replace('qubits: 8 total', 'qubits: 7 total', 1),
                                encoding='utf-8')
                with self.assertRaises(VMError):
                    audit_guard_paths(parse_source(path))


if __name__ == '__main__':
    unittest.main()
