"""Independent resource and complete-branch audit of mixed chronological schedules."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source, sites, split
from ftq_vm.test_channel_schedule import complex_input
from ftq_vm.test_frame_execution import act
from ftq_vm.test_maintenance_quantum import primitive, norm2
from ftq_vm.test_split_binding import project
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/MixedFrameOrdering'


def outcomes(source, ops, initial, data_offset=0):
    lines = read_program(source.path).replace('\r\n', '\n').splitlines()
    branches = [(list(initial), {})]
    for op in ops:
        next_branches = []
        for state, records in branches:
            if op.kind == 'measure':
                for bit in (False, True):
                    next_branches.append((project(state, data_offset + op.qubits[0][1], bit),
                                          {**records, op.writes[0]: bit}))
            elif op.kind in ('H', 'CNOT'):
                next_branches.append((primitive(state, op.kind,
                                                [data_offset + q for _, q in op.qubits]), records))
            elif op.kind in ('route', 'decode_syndrome'):
                next_branches.append((state, records))
            elif op.kind == 'pauli_frame_update':
                text = re.sub(r'^\s*@.*?\bns\s+', '', lines[op.line-1])
                bands = []
                if '->' in text:
                    prefix, text = text.split('->', 1)
                    bands = [sites(b, source.witness, op.line, records=True, allow_empty=True)
                             for b in split(prefix)]
                enabled = all(sum(records.get(k, False) for k in b) % 2 for b in bands)
                axes = [(data_offset + int(q), axis)
                        for axis, q in re.findall(r'([XYZ]) data\[(\d+)\]', text)]
                next_branches.append((act(state, axes) if enabled else state, records))
            else:
                raise AssertionError(f'unsupported independent audit instruction: {op.kind}')
        branches = next_branches
    return branches


class MixedFrameOrderingTests(unittest.TestCase):
    def test_billion_inactive_names_are_not_physical_allocations(self):
        for profile, final in [('slow', 2300), ('fast', 1250)]:
            source = parse_source(ROOT / f'sparse_{profile}.sysprog')
            result = execute(source)
            self.assertEqual((result['peak_qubits'], result['final_time_ns']), (4, final))
            raw, calls = expand(source)
            original, original_calls = expand(parse_source(ROOT / f'{profile}.sysprog'))
            self.assertEqual((len(raw), len(calls)), (len(original), len(original_calls)))
            self.assertEqual([(o.kind, o.qubits, o.start) for o in raw],
                             [(o.kind, o.qubits, o.start) for o in original])

    def test_shifted_gadget_and_ancilla_offset_preserve_all_branches(self):
        for profile, final in [('slow', 2300), ('fast', 1250)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            text = re.sub(r'data\[(\d+)\]', lambda m: f'data[{int(m[1])+3}]', text)
            text = text.replace('qubits: 4 total', 'qubits: 7 total')
            text = text.replace('program[data: 4, ancilla: 0,', 'program[data: 7, ancilla: 2,')
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'shifted.sysprog'
                path.write_text(text, encoding='utf-8')
                source = parse_source(path)
                result = execute(source)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (7, final))
                raw, _ = expand(source)
                initial = complex_input(9)
                expected = []
                for bit in (False, True):
                    state = project(initial, 5, bit)
                    state = primitive(state, 'CNOT', [7, 8])
                    state = act(state, [(8, 'Z')])
                    if bit:
                        state = act(state, [(6, 'Y')])
                    expected.append((state, {('c', 0): bit}))
                for ops in (raw, sorted(raw, key=lambda op: (op.start, op.uid))):
                    actual = outcomes(source, ops, initial, data_offset=2)
                    self.assertEqual(len(actual), 2)
                    self.assertAlmostEqual(sum(norm2(s) for s, _ in actual), 1)
                    for (a, ar), (b, br) in zip(actual, expected):
                        self.assertEqual(ar, br)
                        self.assertLess(max(abs(x-y) for x, y in zip(a, b)), 1e-12)
                wrong = outcomes(source, raw, initial, data_offset=0)
                self.assertGreater(max(abs(x-y) for x, y in zip(wrong[1][0], expected[1][0])), 1e-4)

    def test_complete_chronological_branches_and_hand_budgets(self):
        states = [[complex(i == j) for i in range(16)] for j in range(16)] + [complex_input(4)]
        for profile, final in [('slow', 2300), ('fast', 1250)]:
            source = parse_source(ROOT / f'{profile}.sysprog')
            result = execute(source)
            self.assertEqual((result['peak_qubits'], result['final_time_ns']), (4, final))
            raw, calls = expand(source)
            self.assertEqual((len(raw), len(calls)), (8, 0))
            ordered = sorted(raw, key=lambda op: (op.start, op.uid))
            self.assertNotEqual([op.uid for op in raw], [op.uid for op in ordered])
            for initial in states:
                expected = []
                for bit in (False, True):
                    state = project(initial, 0, bit)
                    state = primitive(state, 'CNOT', [2, 3])
                    state = act(state, [(3, 'Z')])
                    if bit:
                        state = act(state, [(1, 'Y')])
                    expected.append((state, {('c', 0): bit}))
                for ops in (raw, ordered):
                    actual = outcomes(source, ops, initial)
                    self.assertEqual(len(actual), 2)
                    self.assertAlmostEqual(sum(norm2(s) for s, _ in actual), 1)
                    for (a, ar), (b, br) in zip(actual, expected):
                        self.assertEqual(ar, br)
                        self.assertLess(max(abs(x-y) for x, y in zip(a, b)), 1e-12)

    def test_selector_writer_cannot_be_crossed(self):
        source = parse_source(ROOT / 'slow.sysprog')
        raw, _ = expand(source)
        initial = complex_input(4)
        wrong = [raw[2], *raw[:2], *raw[3:]]
        actual, bad = outcomes(source, raw, initial), outcomes(source, wrong, initial)
        self.assertGreater(max(abs(x-y) for x, y in zip(actual[1][0], bad[1][0])), 1e-4)

    def test_each_active_machine_constraint_and_required_services(self):
        for profile, gate, gate2, measure, route, decoder, bandwidth, routing in [
                ('slow', 130, 270, 700, 900, 1100, 2, 3),
                ('fast', 70, 150, 400, 500, 600, 4, 4)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            mutations = {
                'qubits': text.replace('qubits: 4 total', 'qubits: 3 total', 1),
                'decoders': text.replace('decoders: 1 total', 'decoders: 0 total'),
                'gate service count': text.replace('max_parallel_gates: 1 total',
                                                    'max_parallel_gates: 0 total'),
                'classical bandwidth': text.replace(f'classical_data_bandwidth: {bandwidth} bits/us',
                                                    f'classical_data_bandwidth: {bandwidth-1} bits/us'),
                'routing bandwidth': text.replace(f'qubit_routing_bandwidth: {routing} qubits/us',
                                                  f'qubit_routing_bandwidth: {routing-1} qubits/us'),
                'missing route': re.sub(r'^.*@0 ns\s+route.*\n', '', text, flags=re.M),
                'missing decoder': re.sub(r'^.*@\d+ ns\s+c\[0\] -> decode.*\n', '', text, flags=re.M),
            }
            for name, hold, value in [('gate1q_ns', 'gate1q', gate),
                                      ('gate2q_ns', 'gate2q', gate2),
                                      ('measure_ns', 'measure', measure),
                                      ('route_latency_ns', 'transit', route),
                                      ('decoder_latency_ns', 'decode_syndrome', decoder),
                                      ('pauli_frame_update_ns', 'pauli_frame_update',
                                       500 if profile == 'slow' else 250)]:
                changed = text.replace(f'{name}: {value} ns', f'{name}: {value+1} ns')
                changed = changed.replace(f'{hold}={value}', f'{hold}={value+1}')
                if name == 'decoder_latency_ns':
                    changed = changed.replace(f'react={value}', f'react={value+1}')
                mutations[name] = changed
            for parameter, changed in mutations.items():
                with self.subTest(profile=profile, parameter=parameter), tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'invalid.sysprog'
                    path.write_text(changed, encoding='utf-8')
                    with self.assertRaises(VMError) as caught:
                        execute(parse_source(path))
                    self.assertNotEqual(caught.exception.info['code'], 'HEADER_MISMATCH')


if __name__ == '__main__':
    unittest.main()
