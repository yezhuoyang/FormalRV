"""Independent admission of actual compiler schedules across opaque route boundaries."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/OpaqueRouting'
EXPECTED = {
    'disjoint': (3, 1200, 1000),
    'shared': (2, 2200, 1000),
    'routing_parallel': (4, 1200, 1000),
    'routing_capacity': (4, 2000, 2000),
    'fresh_after_call': (4, 2200, 1000),
    'whole_bundle': (4, 2200, 1000),
    'caller_bundle_survives': (3, 1200, 1000),
}


class OpaqueRoutingTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_compiler_outputs_match_manual_bounds(self):
        for name, (qubits, finish, floor) in EXPECTED.items():
            with self.subTest(case=name):
                result = execute(parse_source(ROOT / f'{name}.sysprog'))
                self.assertEqual(result['peak_qubits'], qubits)
                self.assertEqual(result['reserved_peak_qubits'], qubits)
                self.assertEqual(result['final_time_ns'], finish)
                self.assertEqual(result['reserved_until_ns'], finish)
                self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'], floor)
                self.assertTrue(result['gadget_service_profiles_complete'])

    def test_missing_fresh_caller_route_is_rejected(self):
        text = read_program(ROOT / 'fresh_after_call.sysprog').replace('\r\n', '\n')
        changed = text.replace('  @1000 ns  route  data[0:1]\n', '')
        self.assertNotEqual(text, changed)
        with self.assertRaises(VMError) as error:
            self.run_text(changed)
        self.assertEqual(error.exception.info['code'], 'ROUTE_REQUIRED')

    def test_invalidating_unused_bundle_member_blocks_later_gate(self):
        text = read_program(ROOT / 'whole_bundle.sysprog').replace('\r\n', '\n')
        changed = text.replace('@1000 ns  CNOT', '@1001 ns  CNOT').replace(
            '@1200 ns  call internalRoute', '@1000 ns  call internalRoute')
        self.assertNotEqual(text, changed)
        with self.assertRaises(VMError) as error:
            self.run_text(changed)
        self.assertEqual(error.exception.info['code'], 'ROUTE_REQUIRED')

    def test_same_schedule_does_not_fit_half_routing_bandwidth(self):
        text = read_program(ROOT / 'routing_parallel.sysprog').replace('\r\n', '\n')
        changed = text.replace('qubit_routing_bandwidth: 4 qubits/us',
                               'qubit_routing_bandwidth: 2 qubits/us', 1)
        self.assertNotEqual(text, changed)
        with self.assertRaises(VMError) as error:
            self.run_text(changed)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'qubit_routing_bandwidth')

    def test_overlapping_call_cannot_borrow_caller_route_operand(self):
        text = read_program(ROOT / 'disjoint.sysprog').replace('\r\n', '\n')
        changed = text.replace('call pulse(2)', 'call pulse(0)')
        self.assertNotEqual(text, changed)
        with self.assertRaises(VMError) as error:
            self.run_text(changed)
        self.assertEqual(error.exception.info['code'], 'CALL_OWNERSHIP')


if __name__ == '__main__':
    unittest.main()
