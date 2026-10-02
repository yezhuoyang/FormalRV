"""Two valid parity groups may share bits; separate transfers retain that multiplicity."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, _expand, parse_source
from ftq_vm.test_guarded_instrument import ideal_control
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardOverlap'
CASES = [('literal_fast', 400, 1500), ('symbolic_slow', 1800, 3200)]


class GuardOverlapTests(unittest.TestCase):
    def evaluate(self, text, check=audit_guard_paths):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return check(parse_source(path))

    def test_parallel_overlap_exact_traffic_machine_and_body_time(self):
        for name, frame, decoder in CASES:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for base in ((0, 1) if name == 'symbolic_slow' else (1,)):
                text = original.replace('witness b=1', f'witness b={base}')
                result = self.evaluate(text)
                self.assertEqual([p['final_time_ns'] for p in result['paths']],
                                 [2800+decoder+frame, 2800+2*decoder+frame])
                self.assertEqual([p['peak_qubits'] for p in result['paths']], [4, 4])
                ops = self.evaluate(text, lambda s: _expand(s, choose_guard=lambda *_: False)[0])
                reads = [op for op in ops if op.kind == 'pauli_frame_update']
                self.assertEqual([op.reads for op in reads],
                                 [(('c', base), ('c', base+1)), (('c', base+1),)])
                self.assertEqual([op.start for op in reads], [2800+decoder]*2)
                capacity = (2000+frame-1)//frame + (1000+frame-1)//frame
                fitted = text.replace('classical_data_bandwidth: 12 bits/us',
                                      f'classical_data_bandwidth: {capacity} bits/us', 1)
                self.evaluate(fitted)
                with self.assertRaises(VMError):
                    self.evaluate(fitted.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                                 f'classical_data_bandwidth: {capacity-1} bits/us', 1))

    def test_grouped_parity_for_all_sixteen_measurement_outcomes(self):
        for name, _, _ in CASES:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for base in ((0, 1) if name == 'symbolic_slow' else (1,)):
                text = original.replace('witness b=1', f'witness b={base}')
                branches = self.evaluate(text, lambda s: ideal_control(s, [0.25]*16))
                self.assertEqual(len(branches), 16)
                taken = 0
                for branch in branches:
                    expected = not branch.records[('c', base)] and branch.records[('c', base+1)]
                    decodes = sum(e[0] == 'decode_syndrome' for e in branch.events)
                    self.assertEqual(decodes, 1+expected)
                    taken += expected
                    index = sum(int(branch.records[('c', i)]) << i for i in range(4))
                    self.assertEqual(branch.quantum,
                                     [0.25 if i == index else 0 for i in range(16)])
                self.assertEqual(taken, 4)

    def test_old_merged_transfer_is_invalid_and_missing_duplicate_is_not_accepted(self):
        text = read_program(ROOT / 'literal_fast.sysprog').replace('\r\n', '\n')
        first = '@4300 ns  c[1:2] -> pauli_frame_update'
        second = '  @4300 ns  c[2] -> pauli_frame_update\n'
        self.assertIn(first, text)
        self.assertIn(second, text)
        for changed in (text.replace(first, '@4300 ns  c[1:2], c[2] -> pauli_frame_update')
                        .replace(second, ''), text.replace(second, '')):
            with self.assertRaises(VMError):
                self.evaluate(changed)

    def test_machine_latency_decoder_and_qubit_shortfalls_are_rejected(self):
        for name, frame, decoder in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for field, old, new in (
                ('pauli_frame_update_ns', f'{frame} ns', f'{frame+1} ns'),
                ('decoder_latency_ns', f'{decoder} ns', f'{decoder+1} ns'),
                ('decoders', '1 total', '0 total'),
                ('qubits', '4 total', '3 total'),
            ):
                changed = text.replace(f'{field}: {old}', f'{field}: {new}', 1)
                if field == 'decoder_latency_ns':
                    changed = changed.replace(f'react={decoder}', f'react={decoder+1}')
                    changed = changed.replace(f'decode_syndrome={decoder}',
                                              f'decode_syndrome={decoder+1}')
                if field == 'pauli_frame_update_ns':
                    changed = changed.replace(f'pauli_frame_update={frame}',
                                              f'pauli_frame_update={frame+1}')
                with self.assertRaises(VMError):
                    self.evaluate(changed)


if __name__ == '__main__':
    unittest.main()
