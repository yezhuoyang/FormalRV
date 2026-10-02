"""Independent controls for resources hidden by a parent's flat physical trace."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardedNamedPorts'


class GuardedHierarchyTests(unittest.TestCase):
    def reject(self, text, code):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'nested.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                audit_guard_paths(parse_source(path))
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)
        return caught.exception.info

    def test_overlapping_children_cannot_borrow_the_same_skipped_port(self):
        for name, period, capacity in [('fast', 1000, 4), ('slow', 1600, 2)]:
            with self.subTest(machine=name):
                text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
                text = text.replace(f'every {period} ns:', 'every 0 ns:')
                text = text.replace('optional(q+j,base)', 'optional(q,base)')
                # Enough bandwidth for both physical selector reads: ownership must still fail.
                text = text.replace(f'classical_data_bandwidth: {capacity} bits/us',
                                    f'classical_data_bandwidth: {2*capacity} bits/us')
                error = self.reject(text, 'CALL_OWNERSHIP')
                self.assertEqual([choice for _, choice in error['guard_choices']], [False, False])

    def test_idle_child_private_slots_count_against_parent_budget(self):
        for name in ('fast', 'slow'):
            with self.subTest(machine=name):
                text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
                text = text.replace('resource { qubits: 1 total', 'resource { qubits: 2 total')
                error = self.reject(text, 'GADGET_MEMORY_BUDGET')
                self.assertEqual([choice for _, choice in error['guard_choices']], [False, False])

    def test_child_service_reservation_cannot_exceed_parent_on_skipped_path(self):
        for name in ('fast', 'slow'):
            with self.subTest(machine=name):
                text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
                # Change optional's written profile only; the physical operations stay identical.
                text = text.replace('gates: 1 total', 'gates: 2 total', 1)
                error = self.reject(text, 'GADGET_SERVICE_BUDGET')
                self.assertEqual([choice for _, choice in error['guard_choices']], [False, False])


if __name__ == '__main__':
    unittest.main()
