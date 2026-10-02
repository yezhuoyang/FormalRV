"""Machine-sensitive compact loops are executed from their actual printed source."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompactRouting'


class CompactRoutingTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'loop.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def source(self, name, count):
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        return re.sub(r'witness n=\d+', f'witness n={count}', text)

    def test_all_small_counts_match_manual_time_and_qubits(self):
        for name, period, floor in [('fast', 1200, 1000), ('slow', 2000, 2000)]:
            for count in [0, 1, 2, 7, 64, 2048]:
                with self.subTest(machine=name, count=count):
                    result = self.run_text(self.source(name, count))
                    self.assertEqual(result['operations'], 3 * count)
                    self.assertEqual(result['final_time_ns'], period * count)
                    self.assertEqual(result['reserved_until_ns'], period * count)
                    self.assertEqual(result['peak_qubits'], 4)
                    self.assertEqual(result['reserved_peak_qubits'], 4)
                    self.assertEqual(len(result['calls']), count)
                    self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'], floor * count)

    def test_half_routing_capacity_requires_a_different_schedule(self):
        text = self.source('fast', 3).replace('qubit_routing_bandwidth: 4 qubits/us',
                                             'qubit_routing_bandwidth: 2 qubits/us', 1)
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'qubit_routing_bandwidth')

    def test_next_iteration_does_not_get_ready_qubits_for_free(self):
        text = self.source('fast', 3).replace('every 1200 ns', 'every 1199 ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'QUBIT_BUSY')

    def test_next_iteration_does_not_get_routing_capacity_for_free(self):
        text = self.source('slow', 3).replace('every 2000 ns', 'every 1999 ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'qubit_routing_bandwidth')

    def test_each_body_still_needs_its_explicit_caller_route(self):
        text = self.source('fast', 3).replace('    @0 ns  route  data[0:1]\n', '')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'ROUTE_REQUIRED')

    def test_upper_formula_is_not_lower_bound_evidence(self):
        text = self.source('fast', 3).replace('runtime_min: 1000*n ns',
                                             'runtime_min: 1200*n ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
