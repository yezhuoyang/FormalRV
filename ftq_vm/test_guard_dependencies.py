"""Dependency checks complement, and cannot be replaced by, path resource certificates."""
import unittest

from ftq_vm.guard_dependencies import audit_guard_dependencies
from ftq_vm.sysprog import Node, VMError, parse_source
from ftq_vm.test_guarded_instrument import ROOT


class GuardDependencyTests(unittest.TestCase):
    def test_compiler_emitted_guard_is_ready(self):
        report = audit_guard_dependencies(parse_source(ROOT / 'guard_read.sysprog'))
        self.assertEqual(report['guards_checked'], 1)
        self.assertFalse(report['resource_admitted'])

    def test_extra_bandwidth_does_not_waive_dependency(self):
        source = parse_source(ROOT / 'guard_read.sysprog')
        source.machine['classical_data_bandwidth'] = 3
        source.body[-1].children[0].text = '@4000 ns  c[1] -> decode_syndrome rounds=1'
        with self.assertRaises(VMError) as caught:
            audit_guard_dependencies(source)
        self.assertEqual(caught.exception.info['code'], 'GUARD_NOT_READY')
        self.assertEqual(caught.exception.info['ready_at'], 4500)

    def test_missing_or_wrong_selector_service(self):
        for name in ('branching', 'calls'):
            with self.assertRaises(VMError) as caught:
                audit_guard_dependencies(parse_source(ROOT / f'{name}.sysprog'))
            self.assertEqual(caught.exception.info['code'], 'GUARD_SELECTOR_SERVICE')
        source = parse_source(ROOT / 'guard_read.sysprog')
        source.body[-2].text = '@4000 ns  c[1] -> pauli_frame_update'
        with self.assertRaises(VMError) as caught:
            audit_guard_dependencies(source)
        self.assertEqual(caught.exception.info['code'], 'GUARD_SELECTOR_SERVICE')

    def test_changed_machine_latency_moves_dependency_floor(self):
        source = parse_source(ROOT / 'guard_read.sysprog')
        source.machine['pauli_frame_update_ns'] = 1500
        with self.assertRaises(VMError) as caught:
            audit_guard_dependencies(source)
        self.assertEqual(caught.exception.info['code'], 'GUARD_NOT_READY')
        self.assertEqual(caught.exception.info['ready_at'], 5500)

    def test_opaque_call_entry_is_checked_before_internal_gate(self):
        source = parse_source(ROOT / 'calls.sysprog')
        source.body.insert(2, Node('@300 ns  c[0] -> pauli_frame_update', 1))
        call = source.body[-1].children[0].children[0]
        call.text = '@400 ns  call wrapper(i-2)'
        self.assertEqual(audit_guard_dependencies(source)['gadget_instances_checked'], 4)
        # The pulse would start at 400 ns, but its wrapper starts too early.
        call.text = '@350 ns  call wrapper(i-2)'
        with self.assertRaises(VMError) as caught:
            audit_guard_dependencies(source)
        self.assertEqual(caught.exception.info['code'], 'GUARD_NOT_READY')

    def test_repeated_calls_reuse_local_dependency_contracts(self):
        source = parse_source(ROOT / 'calls.sysprog')
        source.body = [Node('for 0 <= i < 1000 every 200 ns:', 1,
                            [Node('@0 ns  call wrapper(0)', 2)])]
        report = audit_guard_dependencies(source)
        self.assertEqual(report['gadget_instances_checked'], 2)
        self.assertLess(report['visited_nodes'], 1100)


if __name__ == '__main__':
    unittest.main()
