"""Actual QEC exports: nested call scopes, varying frame timing and opaque ownership."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_channel_schedule import complex_input
from ftq_vm.test_frame_execution import act
from ftq_vm.test_guarded_instrument import ideal_control
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/FrameMaterialization'


class FrameMaterializationTests(unittest.TestCase):
    def test_nested_scope_and_hand_schedule(self):
        for profile, duration in [('slow', 700), ('fast', 250)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            for n in range(4):
                with self.subTest(profile=profile, n=n), tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'case.sysprog'
                    path.write_text(text.replace('witness n=3', f'witness n={n}'), encoding='utf-8')
                    source = parse_source(path)
                    result = execute(source)
                    self.assertEqual((result['peak_qubits'], result['final_time_ns']),
                                     (3, n*n*duration))
                    ops, calls = expand(source)
                    expected = [(p, p*n*duration + j*duration)
                                for p in range(n) for j in range(p+1)]
                    self.assertEqual([(op.qubits[0][1], op.start) for op in ops], expected)
                    self.assertEqual(len(calls), n)
                    self.assertTrue(all(op.kind == 'pauli_frame_update' for op in ops))

    def test_complete_quantum_action_and_argument_snapshot(self):
        states = [[complex(i == j) for i in range(8)] for j in range(8)] + [complex_input(3)]
        for profile in ('slow', 'fast'):
            source = parse_source(ROOT / f'{profile}.sysprog')
            for initial in states:
                branches = ideal_control(source, initial)
                self.assertEqual(len(branches), 1)
                expected = act(initial, [(0, 'X'), (2, 'X')])
                self.assertLess(max(abs(a-b) for a, b in zip(branches[0].quantum, expected)), 1e-12)
                self.assertEqual(branches[0].records, {})

    def test_admitted_parallel_candidate_exposes_period_slack(self):
        for profile, duration in [('slow', 700), ('fast', 250)]:
            changed = read_program(ROOT / f'{profile}_parallel.sysprog').replace('\r\n', '\n')
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'parallel.sysprog'
                path.write_text(changed, encoding='utf-8')
                source = parse_source(path)
                result = execute(source)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (3, 3*duration))
                result = ideal_control(source, complex_input(3))
                expected = act(complex_input(3), [(0, 'X'), (2, 'X')])
                self.assertLess(max(abs(a-b) for a, b in zip(result[0].quantum, expected)), 1e-12)
                # Overlapping calls on the same borrowed wire violate encapsulation.
                aliased = changed.replace('call pulse(k, k + 1, 0)', 'call pulse(0, k + 1, 0)')
                path.write_text(aliased, encoding='utf-8')
                with self.assertRaises(VMError):
                    execute(parse_source(path))

    def test_local_contract_cannot_hide_work(self):
        for profile, duration in [('slow', 700), ('fast', 250)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            changed = text.replace(f'runtime: {3*duration} ns', f'runtime: {3*duration-1} ns', 1)
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'bad.sysprog'
                path.write_text(changed, encoding='utf-8')
                with self.assertRaises(VMError):
                    execute(parse_source(path))

    def test_actual_chronological_quantum_execution(self):
        states = [[complex(i == j) for i in range(8)] for j in range(8)] + [complex_input(3)]
        for profile, duration in [('slow', 700), ('fast', 250)]:
            for parallel in (False, True):
                with self.subTest(profile=profile, parallel=parallel):
                    suffix = '_parallel' if parallel else ''
                    source = parse_source(ROOT / f'{profile}{suffix}.sysprog')
                    result = execute(source)
                    raw, _ = expand(source)
                    ordered = sorted(raw, key=lambda op: (op.start, op.uid))
                    self.assertEqual(result['final_time_ns'], (3 if parallel else 9)*duration)
                    if parallel:
                        self.assertEqual([op.start for op in ordered],
                                         [0, 0, 0, duration, duration, 2*duration])
                        self.assertEqual([op.qubits[0][1] for op in ordered], [0, 1, 2, 1, 2, 2])
                        self.assertNotEqual([op.uid for op in raw], [op.uid for op in ordered])
                    for initial in states:
                        actual = list(initial)
                        for op in ordered:
                            self.assertEqual(op.kind, 'pauli_frame_update')
                            self.assertFalse(op.reads)
                            actual = act(actual, [(wire, 'X') for _, wire in op.qubits])
                        expected = ideal_control(source, initial)[0].quantum
                        self.assertLess(max(abs(a-b) for a, b in zip(actual, expected)), 1e-12)


if __name__ == '__main__':
    unittest.main()
