"""One potential-history audit covers many runtime choices, but cannot admit resources."""
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest

from ftq_vm.potential_ssa import audit_potential_ssa
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, _expand, parse_source
from scripts.program_sources import read_program


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog'


class PotentialSSATests(unittest.TestCase):
    def variant(self, n, text=None):
        text = text or read_program(FIXTURE).replace('\r\n', '\n')
        return text.replace('witness n=3', f'witness n={n}').replace(
            'runtime: 12000 ns', f'runtime: {4000*n} ns').replace(
            'runtime_min: 6000 ns', f'runtime_min: {2000*n} ns')

    def with_source(self, text, action):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'audit.sysprog'
            path.write_text(text, encoding='utf-8')
            return action(parse_source(path))

    def test_nested_symbolic_counts_and_small_resource_cases(self):
        for n in (0, 1, 2, 3):
            with self.subTest(n=n):
                def check(source):
                    names = audit_potential_ssa(source)
                    self.assertEqual((names['potential_operations'], names['record_identities'],
                                      names['call_instances']), (8*n, 2*n, 3*n))
                    self.assertFalse(names['resource_admitted'])
                    physical = audit_guard_paths(source)
                    self.assertEqual(physical['paths_checked'], 2**(2*n))
                    self.assertEqual(physical['maximum_path_qubits'], 1)
                    self.assertEqual(physical['maximum_reserved_until_ns'], 4000*n)
                    self.assertLessEqual(physical['maximum_path_time_ns'], 4000*n)
                self.with_source(self.variant(n), check)

    def test_runtime_choices_are_subsequences_of_potential_operations(self):
        source = parse_source(FIXTURE)
        full, _ = _expand(source, choose_guard=lambda *_: True)
        # Uids are traversal positions, not semantic operands; compare every other
        # field after removing the call-frame ids that depend on chosen prefixes.
        def signature(op):
            return replace(op, uid=0, order=0, frames=())
        expected = [signature(op) for op in full]
        for mask in range(64):
            choices = iter(bool(mask & (1 << i)) for i in range(6))
            ops, _ = _expand(source, choose_guard=lambda *_: next(choices))
            cursor = iter(expected)
            self.assertTrue(all(any(item == signature(op) for item in cursor) for op in ops))

    def test_large_history_does_not_enumerate_boolean_paths(self):
        n = 12500  # 100,000 operations; 25,000 guards; 2^25000 potential choices.
        result = self.with_source(self.variant(n), audit_potential_ssa)
        self.assertEqual(result['potential_operations'], 100000)
        self.assertEqual(result['record_identities'], 25000)

    def test_duplicate_call_record_frame_is_refused(self):
        text = self.variant(2).replace('call batch(2*i)', 'call batch(i)')
        with self.assertRaises(VMError) as caught:
            self.with_source(text, audit_potential_ssa)
        self.assertEqual(caught.exception.info['code'], 'SSA_POTENTIAL_RECORD')
        self.assertIn('first_stack', caught.exception.info)

    def test_retired_allocations_and_factory_workspace_stay_in_history(self):
        serial = read_program(ROOT / 'FormalRV/Examples/CallProjection/serial.sysprog').replace('\r\n', '\n')
        factory = read_program(ROOT / 'FormalRV/Examples/SystemAudit/factory.sysprog').replace('\r\n', '\n')
        variants = [serial.replace('call reserve(2, 1)', 'call reserve(2, 0)'),
                    factory + '  @6000 ns  request_ancilla  count=2  ancilla[1:2]\n']
        for text in variants:
            with self.subTest(text=text[:40]), self.assertRaises(VMError) as caught:
                self.with_source(text, audit_potential_ssa)
            self.assertEqual(caught.exception.info['code'], 'SSA_POTENTIAL_ALLOCATION')

    def test_name_freshness_does_not_authorize_lower_machine_capacity(self):
        text = self.variant(1).replace('classical_data_bandwidth: 4 bits/us',
                                       'classical_data_bandwidth: 3 bits/us', 1)
        def check(source):
            self.assertTrue(audit_potential_ssa(source)['ssa_checked'])
            with self.assertRaises(VMError) as caught:
                audit_guard_paths(source)
            self.assertIn(caught.exception.info['code'], ('SERVICE_CAPACITY', 'GADGET_SERVICE'))
        self.with_source(text, check)

    def test_missing_and_recursive_calls_do_not_become_empty_audits(self):
        text = self.variant(1)
        for variant in (text.replace('call batch(2*i)', 'call missing(2*i)'),
                        text.replace('call sense(base+j)', 'call batch(base+j)')):
            with self.assertRaises(VMError):
                self.with_source(variant, audit_potential_ssa)

    def test_callee_cannot_capture_callers_loop_binder(self):
        text = self.variant(1).replace('-> c[base]', '-> c[j]', 1)
        with self.assertRaises(VMError) as caught:
            self.with_source(text, audit_potential_ssa)
        self.assertIn('j', str(caught.exception.info))

    def test_false_guard_does_not_hide_a_potential_duplicate(self):
        text = self.variant(1) + ('  when c[1:0]:\n'
                                 '    @4000 ns  measure  basis=Z  data[0]  -> c[0]\n')
        # This is deliberately a static-only test; the missing guard read prevents
        # resource admission and is not being bypassed by this audit.
        with self.assertRaises(VMError) as caught:
            self.with_source(text, audit_potential_ssa)
        self.assertEqual(caught.exception.info['code'], 'SSA_POTENTIAL_RECORD')


if __name__ == '__main__':
    unittest.main()
