"""A resource-valid trace can still violate its QEC allocation boundary."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/AllocationExtents'
CASES = [('parallel', 1100), ('prepare_limited', 2000), ('slow_gate', 1700)]


class AllocationExtentTests(unittest.TestCase):
    def test_machine_sensitive_schedules(self):
        for name, finish in CASES:
            with self.subTest(name=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual(result['final_time_ns'], finish)
                self.assertEqual(result['peak_qubits'], 2)
                self.assertEqual(result['reserved_peak_qubits'], 2)
                ops, _ = expand(source)
                gates = [o for o in ops if o.kind == 'H']
                self.assertEqual([q for o in gates for q in o.qubits], [('ancilla', 0)])
                returned = [q for o in ops if o.kind == 'release_ancilla' for q in o.qubits]
                self.assertEqual(sorted(returned), [('ancilla', 0), ('ancilla', 1)])

    def test_legacy_resource_admission_is_not_source_ownership(self):
        source = parse_source(ROOT / 'oversized_legacy.sysprog')
        result = execute(source)
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (1100, 2))
        ops, _ = expand(source)
        gates = [q for o in ops if o.kind == 'H' for q in o.qubits]
        self.assertEqual(gates, [('ancilla', 0), ('ancilla', 1)])
        # The authored band [0,2) extends beyond alloc[0,1); the other source band is [10,11).
        self.assertIn('prepare |+> -> ancilla[0,2)',
                      read_program(ROOT / 'oversized_legacy.qec').replace('\r\n', '\n'))

    def refuse(self, replacements):
        text = read_program(ROOT / 'parallel.sysprog').replace('\r\n', '\n')
        for before, after in replacements:
            self.assertIn(before, text)
            text = text.replace(before, after, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
            return caught.exception.info['code']

    def test_bandwidth_and_qubit_limits_remain_enforced(self):
        self.assertEqual(self.refuse([('ancilla_bandwidth: 2 qubits/us',
                                      'ancilla_bandwidth: 1 qubits/us')]), 'SERVICE_CAPACITY')
        self.assertEqual(self.refuse([('qubits: 2 total', 'qubits: 1 total')]), 'QUBIT_CAPACITY')

    def test_gate_latency_is_charged_until_release(self):
        self.assertEqual(self.refuse([('gate1q_ns: 100 ns', 'gate1q_ns: 200 ns')]), 'QUBIT_BUSY')


if __name__ == '__main__':
    unittest.main()
