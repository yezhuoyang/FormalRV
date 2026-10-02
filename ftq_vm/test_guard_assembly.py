"""Independent audit of reordered symbolic selector services and the maximum completion fence."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, _expand, parse_source
from ftq_vm.test_guarded_instrument import ideal_control
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardAssembly'


class GuardAssemblyTests(unittest.TestCase):
    def evaluate(self, text, check=audit_guard_paths):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return check(parse_source(path))

    def test_exact_payloads_and_latest_finish_for_two_machines(self):
        for name, frame in [('reordered_slow', 1500), ('reordered_fast', 500)]:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in (0, 1):
                text = original.replace('witness n=1', f'witness n={count}')
                paths = self.evaluate(text)['paths']
                latest = (5200 if count else 5000) + frame
                self.assertEqual([p['final_time_ns'] for p in paths],
                                 [latest, 7200 + frame])
                self.assertTrue(all(p['peak_qubits'] == 3 for p in paths))
                ops = self.evaluate(text, lambda s: _expand(s, choose_guard=lambda *_: False)[0])
                reads = [op for op in ops if op.kind == 'pauli_frame_update']
                expected = ([tuple(('c', i) for i in range(count))] if count else [])
                self.assertEqual([op.reads for op in reads], expected + [(('c', 1),)])
                self.assertEqual([op.start for op in reads], ([5200] if count else []) + [5000])

    def test_actual_quantum_outcomes_use_original_parity_groups(self):
        for name in ('reordered_slow', 'reordered_fast'):
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in (0, 1, 2):
                text = original.replace('witness n=1', f'witness n={count}')
                branches = self.evaluate(text, lambda s: ideal_control(s, [1.0] * 8))
                self.assertEqual(len(branches), 8)
                for branch in branches:
                    selected = (sum(branch.records[('c', i)] for i in range(count)) % 2 == 1
                                and branch.records[('c', 1)])
                    self.assertEqual(sum(e[0] == 'decode_syndrome' for e in branch.events),
                                     1 + selected)
                    self.assertEqual(sum(abs(a) ** 2 for a in branch.quantum), 1.0)

    def test_capacity_counts_each_overlapping_transfer(self):
        for name, frame, capacity in [('reordered_slow', 1500, 2),
                                      ('reordered_fast', 500, 4)]:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            fitted = original.replace('classical_data_bandwidth: 6 bits/us',
                                      f'classical_data_bandwidth: {capacity} bits/us')
            self.evaluate(fitted)
            with self.assertRaises(VMError):
                self.evaluate(fitted.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                             f'classical_data_bandwidth: {capacity - 1} bits/us'))

    def test_shared_record_backward_order_still_refused(self):
        for name in ('reordered_slow', 'reordered_fast'):
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            with self.assertRaises(VMError) as caught:
                self.evaluate(original.replace('witness n=1', 'witness n=2'))
            self.assertEqual(caught.exception.info['code'], 'DEPENDENCY_ORDER')

    def test_larger_payload_is_admitted_when_its_named_order_is_preserved(self):
        for name, frame, capacity in [('reordered_slow', 1500, 3),
                                      ('reordered_fast', 500, 6)]:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            text = original.replace('witness n=1', 'witness n=2')
            text = text.replace('@5000 ns  c[1]', '@5200 ns  c[1]')
            text = text.replace('classical_data_bandwidth: 6 bits/us',
                                f'classical_data_bandwidth: {capacity} bits/us')
            self.evaluate(text)
            with self.assertRaises(VMError):
                self.evaluate(text.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                           f'classical_data_bandwidth: {capacity - 1} bits/us'))

    def test_last_printed_read_is_not_a_valid_dependency_floor(self):
        for name, frame in [('reordered_slow', 1500), ('reordered_fast', 500)]:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for early in (5200 + frame - 1, 5000 + frame):
                with self.assertRaises(VMError):
                    self.evaluate(text.replace(f'@{5200 + frame} ns  c[2]',
                                               f'@{early} ns  c[2]'))
            increased = text.replace(f'pauli_frame_update_ns: {frame} ns',
                                     f'pauli_frame_update_ns: {frame + 1} ns')
            increased = increased.replace(f'pauli_frame_update={frame}',
                                          f'pauli_frame_update={frame + 1}')
            with self.assertRaises(VMError):
                self.evaluate(increased)


if __name__ == '__main__':
    unittest.main()
