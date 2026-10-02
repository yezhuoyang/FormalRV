"""Independent machine and full-call-window controls for nested quantified contracts."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, _expand, _execute, parse_source
from scripts.program_sources import read_program


SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog')


class NestedResourceTests(unittest.TestCase):
    def text(self, n=3):
        return read_program(SOURCE).replace('\r\n', '\n').replace(
            'witness n=3', f'witness n={n}').replace(
            'runtime: 12000 ns', f'runtime: {4000*n} ns').replace(
            'runtime_min: 6000 ns', f'runtime_min: {2000*n} ns')

    def audit(self, text, check=None):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'nested.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            report = audit_guard_paths(source)
            if check is not None:
                check(source, report)
            return report

    def reject(self, text, codes):
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertIn(caught.exception.info['code'], codes, caught.exception.info)
        return caught.exception.info

    def test_every_small_path_matches_manual_time_space_and_traffic(self):
        for n in (0, 1, 2, 3, 4):
            with self.subTest(n=n):
                def check(source, report):
                    self.assertEqual(report['paths_checked'], 2**(2*n))
                    self.assertEqual(report['maximum_path_qubits'], 1)
                    self.assertEqual(report['maximum_reserved_until_ns'], 4000*n)
                    self.assertEqual(report['maximum_path_time_ns'], 4000*n - 125 if n else 0)
                    # Every decoder waits for its 500 ns producer measurement.
                    self.assertEqual(report['lower_bound_evidence']['time_ns'],
                                     500 + 2000*n if n else 0)
                    self.assertEqual(report['lower_bound_evidence']['qubits'], 1)
                    for result in report['paths']:
                        choices = iter(bit for _, bit in result['guard_choices'])
                        ops, _ = _expand(source, choose_guard=lambda *_: next(choices))
                        self.assertEqual(sum(len(op.reads) + len(op.writes) for op in ops), 6*n)
                        self.assertLessEqual(2000*n, result['final_time_ns'])
                        self.assertLessEqual(6000*n, 4 * result['final_time_ns'])
                self.audit(self.text(n), check)

    def test_decoder_capacity_is_required_by_each_call(self):
        self.reject(self.text(1).replace('decoders: 1 total', 'decoders: 0 total', 1),
                    ('GADGET_SERVICE', 'SERVICE_CAPACITY'))

    def test_one_ns_longer_decode_breaks_selector_readiness(self):
        text = self.text(1).replace('react=1000', 'react=1001').replace(
            'decode_syndrome=1000', 'decode_syndrome=1001').replace(
            'decoder_latency_ns: 1000 ns', 'decoder_latency_ns: 1001 ns')
        self.reject(text, ('DECODE_REQUIRED',))

    def test_classical_bandwidth_cannot_be_borrowed_from_a_later_idle_gap(self):
        self.reject(self.text(1).replace('classical_data_bandwidth: 4 bits/us',
                                       'classical_data_bandwidth: 3 bits/us', 1),
                    ('GADGET_SERVICE', 'SERVICE_CAPACITY'))

    def test_longer_gate_reaches_the_same_declared_call_boundary(self):
        text = self.text().replace('gate1q=125', 'gate1q=250').replace(
            'gate1q_ns: 125 ns', 'gate1q_ns: 250 ns')
        report = self.audit(text)
        self.assertEqual(report['maximum_path_time_ns'], 12000)
        self.assertEqual(report['maximum_reserved_until_ns'], 12000)

    def test_parent_call_windows_exclude_sharing_even_with_physical_slack(self):
        text = self.text(2).replace('every 4000 ns', 'every 3999 ns')
        self.reject(text, ('CALL_OWNERSHIP',))

    def test_batch_contract_must_cover_child_decoder_jobs(self):
        before = ('spec batch:\n  resource { qubits_min: 1 total, qubits: 1 total, '
                  'runtime_min: 2000 ns, runtime: 4000 ns, gates: 1 total, '
                  'factories: 0 total, decoders: 1 total')
        text = self.text(1)
        self.assertIn(before, text)
        self.reject(text.replace(before, before.replace('decoders: 1 total',
                                                       'decoders: 0 total')),
                    ('GADGET_SERVICE_BUDGET',))

    def test_observed_finish_cannot_justify_a_larger_lower_bound(self):
        error = self.reject(self.text().replace('runtime_min: 6000 ns',
                                                'runtime_min: 6501 ns'),
                            ('LOWER_BOUND_UNSUPPORTED',))
        self.assertEqual(error['evidence_time_ns'], 6500)

    def test_optional_work_is_not_a_mandatory_lower_bound(self):
        fixture = SOURCE.with_name('symbolic_state_loop.sysprog')
        text = read_program(fixture).replace('\r\n', '\n').replace('witness n=3', 'witness n=1')
        text = text.replace('gate1q=150', 'gate1q=6000').replace(
            'gate1q_ns: 150 ns', 'gate1q_ns: 6000 ns').replace('every 700 ns', 'every 9000 ns')
        text = text.replace('resource { qubits: 1 total, runtime: 4100 ns }',
                            'resource { qubits_min: 1 total, qubits: 1 total, '
                            'runtime_min: 4000 ns, runtime: 11000 ns }')
        error = self.reject(text, ('LOWER_BOUND_UNSUPPORTED',))
        self.assertEqual(error['evidence_time_ns'], 2000)
        self.assertEqual([bit for _, bit in error['guard_choices']], [False])

    def test_single_simulated_branch_still_cannot_admit_guarded_lower_claims(self):
        with self.assertRaises(VMError) as caught:
            _execute(parse_source(SOURCE), choose_guard=lambda *_: True)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_path_limit_cannot_return_a_partial_lower_certificate(self):
        with self.assertRaises(VMError) as caught:
            audit_guard_paths(parse_source(SOURCE), max_paths=1)
        self.assertEqual(caught.exception.info['code'], 'EXECUTION_LIMIT')


if __name__ == '__main__':
    unittest.main()
