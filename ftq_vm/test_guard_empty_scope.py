"""Symbolic empty parity groups remain false while their transfer is absent."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, _expand, parse_source
from ftq_vm.test_guarded_instrument import ideal_control
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardEmpty'
CASES = [('rv_guard_read_present', 500), ('n', 1500)]


class GuardEmptyScopeTests(unittest.TestCase):
    def source(self, text, check):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return check(parse_source(path))

    def test_both_paths_have_exact_machine_sensitive_traffic_and_time(self):
        for name, latency in CASES:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for n in (0, 1, 2):
                text = original.replace(f'witness {name}=2', f'witness {name}={n}')
                result = self.source(text, audit_guard_paths)
                self.assertEqual(result['paths_checked'], 2)
                self.assertEqual([p['final_time_ns'] for p in result['paths']],
                                 [5000+latency, 7000+latency])
                self.assertEqual([p['peak_qubits'] for p in result['paths']], [3, 3])
                ops = self.source(text, lambda s: _expand(s, choose_guard=lambda *_: False)[0])
                reads = [op for op in ops if op.kind == 'pauli_frame_update']
                self.assertEqual(len(reads), 1+bool(n))
                self.assertEqual([q for op in reads for q in op.reads],
                                 [('c', 1)]+[('c', i) for i in range(n)])
                self.assertTrue(all((op.start, op.end) == (5000, 5000+latency) for op in reads))
                # Per-service ceil rounding: both overlapping occurrences of c[1] count.
                capacity = (1000+latency-1)//latency + (n*1000+latency-1)//latency
                fitted = text.replace('classical_data_bandwidth: 6 bits/us',
                                      f'classical_data_bandwidth: {capacity} bits/us', 1)
                self.source(fitted, audit_guard_paths)
                with self.assertRaises(VMError):
                    self.source(fitted.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                               f'classical_data_bandwidth: {capacity-1} bits/us', 1),
                                audit_guard_paths)

    def test_every_quantum_outcome_uses_original_grouped_parity(self):
        for name, _ in CASES:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for n in (0, 1, 2):
                text = original.replace(f'witness {name}=2', f'witness {name}={n}')
                # Eight equally weighted basis outcomes; no zero-weight shortcuts.
                branches = self.source(text, lambda s: ideal_control(s, [8**-0.5]*8))
                self.assertEqual(len(branches), 8)
                for branch in branches:
                    bit0, bit1 = branch.records[('c', 0)], branch.records[('c', 1)]
                    expected = False if n == 0 else (bit0 if n == 1 else bit0 != bit1) and bit1
                    decodes = [e for e in branch.events if e[0] == 'decode_syndrome']
                    self.assertEqual(len(decodes), 1+bool(expected))
                    index = sum(int(branch.records[('c', i)]) << i for i in range(3))
                    for i, amplitude in enumerate(branch.quantum):
                        self.assertAlmostEqual(abs(amplitude-(8**-0.5 if i == index else 0)), 0)

    def test_old_empty_read_and_capture_are_refused(self):
        text = read_program(ROOT / 'rv_guard_read_present.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError):
            self.source(text.replace('rv_guard_read_present_1', 'rv_guard_read_present'),
                        audit_guard_paths)
        empty = text.replace('witness rv_guard_read_present=2', 'witness rv_guard_read_present=0')
        empty = empty.replace('for 0 <= rv_guard_read_present_1 < 1 - (1 - rv_guard_read_present)',
                              'for 0 <= rv_guard_read_present_1 < 1')
        with self.assertRaises(VMError):
            self.source(empty, audit_guard_paths)

    def test_no_early_body_missing_transfer_or_missing_decode(self):
        text = read_program(ROOT / 'n.sysprog').replace('\r\n', '\n')
        for changed in (
            text.replace('@6500 ns', '@6499 ns'),
            # The earlier-listed service can finish after the last-listed one.
            text.replace('@5000 ns  c[1] ->', '@5200 ns  c[1] ->'),
            text.replace('pauli_frame_update_ns: 1500 ns', 'pauli_frame_update_ns: 1501 ns'),
            text.replace('c[1] -> pauli_frame_update', 'pauli_frame_update'),
            text.replace('@3000 ns  c[0:1] -> decode_syndrome  rounds=1', 'skip'),
        ):
            with self.assertRaises(VMError):
                self.source(changed, audit_guard_paths)


if __name__ == '__main__':
    unittest.main()
