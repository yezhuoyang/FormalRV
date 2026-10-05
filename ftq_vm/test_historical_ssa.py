"""Allocation history, factory history, and hand-calculated legacy paper helper diagnostics."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_paper_local_frames import wrapper, run_text
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]


class HistoricalSSATests(unittest.TestCase):
    def test_retired_allocation_is_not_fresh(self):
        text = read_program(ROOT / 'FormalRV/Examples/SystemAudit/reuse.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            run_text(text.replace('ancilla[4:7]', 'ancilla[0:3]'))
        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')
        self.assertIsNotNone(caught.exception.info['earlier_line'])

    def test_retired_factory_workspace_is_not_fresh(self):
        text = read_program(ROOT / 'FormalRV/Examples/SystemAudit/factory.sysprog').replace('\r\n', '\n')
        # Workspace is already retired at 6000ns; a new explicit request cannot reuse its name.
        text += ('  @6000 ns  request_ancilla  count=2  ancilla[1:2]\n'
                 '  @7000 ns  release_ancilla  count=2  ancilla[1:2]\n')
        with self.assertRaises(VMError) as caught:
            run_text(text)
        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')

    def test_paper_helper_counterexample(self):
        path = ROOT / 'ftq_vm/fixtures/legacy_surface_round.sysprog'
        text = path.read_text(encoding='utf-8')
        one, _ = wrapper(text, 1)
        result = run_text(one)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (10, 25725))
        two, _ = wrapper(text, 2)
        with self.assertRaises(VMError) as caught:
            run_text(two)
        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')
        self.assertEqual(caught.exception.info['time_ns'], 25725)

    def test_local_bandwidths_are_observed(self):
        text = (ROOT / 'ftq_vm/fixtures/legacy_surface_round.sysprog').read_text(encoding='utf-8')
        local, _ = wrapper(text, 1)
        for field, before, after, unit in (
            ('ancilla_bandwidth', 64, 3, 'qubits/us'),
            ('qubit_routing_bandwidth', 16, 4, 'qubits/us'),
            ('classical_data_bandwidth', 1024, 1, 'bits/us'),
        ):
            with self.subTest(field=field):
                with self.assertRaises(VMError) as caught:
                    run_text(local.replace(f'{field}: {before} {unit}',
                                           f'{field}: {after} {unit}', 1))
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')
                self.assertEqual(caught.exception.info['resource'], field)


if __name__ == '__main__':
    unittest.main()
