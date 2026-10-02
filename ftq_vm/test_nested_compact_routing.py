"""Independent execution of compact compiler output with rectangular loop scopes."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/NestedCompactRouting'


class NestedCompactRoutingTests(unittest.TestCase):
    def source(self, name, n, m):
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        return re.sub(r'witness n=\d+, m=\d+', f'witness n={n}, m={m}', text)

    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'nested.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_rectangles_match_manual_resources(self):
        for name, period, floor in [('fast', 1200, 1000), ('slow', 2000, 2000)]:
            for n, m in [(0, 0), (0, 7), (7, 0), (1, 7), (7, 1), (2, 3), (3, 2), (32, 64)]:
                with self.subTest(machine=name, n=n, m=m):
                    result = self.run_text(self.source(name, n, m))
                    self.assertEqual(result['operations'], 3 * n * m)
                    self.assertEqual(result['final_time_ns'], period * n * m)
                    self.assertEqual(result['reserved_until_ns'], period * n * m)
                    self.assertEqual(result['peak_qubits'], 4)
                    self.assertEqual(result['reserved_peak_qubits'], 4)
                    self.assertEqual(len(result['calls']), n * m)
                    self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'], floor * n * m)

    def test_outer_boundary_cannot_overlap_live_data(self):
        text = self.source('fast', 2, 3).replace('every m*1200 ns', 'every m*1200-1 ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'QUBIT_BUSY')

    def test_outer_boundary_cannot_exceed_routing_bandwidth(self):
        text = self.source('slow', 2, 3).replace('every m*2000 ns', 'every m*2000-1 ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'qubit_routing_bandwidth')

    def test_machine_bandwidth_changes_admission(self):
        text = self.source('fast', 2, 3).replace('qubit_routing_bandwidth: 4 qubits/us',
                                               'qubit_routing_bandwidth: 2 qubits/us', 1)
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(error.exception.info['resource'], 'qubit_routing_bandwidth')

    def test_caller_route_remains_required_inside_nested_loop(self):
        text = self.source('fast', 2, 3).replace('      @0 ns  route  data[0:1]\n', '')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'ROUTE_REQUIRED')

    def test_upper_time_does_not_supply_a_universal_lower_proof(self):
        text = self.source('fast', 2, 3).replace('runtime_min: 1000*n*m ns',
                                               'runtime_min: 1200*n*m ns')
        with self.assertRaises(VMError) as error:
            self.run_text(text)
        self.assertEqual(error.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
