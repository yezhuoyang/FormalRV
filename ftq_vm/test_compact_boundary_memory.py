"""An iteration cannot reuse a helper's borrowed qubits during its internal idle gap."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompactRouting/fast.sysprog'


class CompactBoundaryMemoryTests(unittest.TestCase):
    def source(self, period):
        text = read_program(SOURCE).replace('\r\n', '\n')
        return (text.replace('witness n=3', 'witness n=2')
                .replace('qubit_routing_bandwidth: 4 qubits/us',
                         'qubit_routing_bandwidth: 8 qubits/us', 1)
                .replace('runtime_min: 1000*n ns, runtime: 1200*n ns',
                         'runtime_min: 500*n ns, runtime: 3000*n ns')
                .replace('qubits: 2 total, runtime: 1000 ns',
                         'qubits: 2 total, runtime: 2000 ns')
                .replace('spans 1000 ns:', 'spans 2000 ns:')
                .replace('every 1200 ns:', f'every {period} ns:'))

    def execute(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'boundary.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_unused_internal_time_does_not_release_borrowed_qubits(self):
        with self.assertRaises(VMError) as error:
            self.execute(self.source(1200))
        self.assertEqual(error.exception.info['code'], 'CALL_OWNERSHIP')

    def test_next_iteration_waits_for_the_whole_call_window(self):
        result = self.execute(self.source(2000))
        self.assertEqual(result['operations'], 6)
        self.assertEqual(result['final_time_ns'], 3200)
        self.assertEqual(result['reserved_until_ns'], 4000)
        self.assertEqual(result['reserved_peak_qubits'], 4)
        self.assertEqual(len(result['calls']), 2)

    def test_released_ancillas_remain_in_the_historical_peak(self):
        result = execute(parse_source(SOURCE.with_name('history.sysprog')))
        self.assertEqual(result['peak_qubits'], 29)
        self.assertEqual(result['reserved_peak_qubits'], 29)
        self.assertEqual(result['final_time_ns'], 4400)
        self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 25)

    def test_ancilla_preparation_cannot_exceed_bandwidth(self):
        text = read_program(SOURCE.with_name('history.sysprog')).replace('\r\n', '\n')
        with self.assertRaises(VMError) as error:
            self.execute(text.replace('ancilla_bandwidth: 25 qubits/us',
                                      'ancilla_bandwidth: 24 qubits/us', 1))
        self.assertEqual(error.exception.info['resource'], 'ancilla_bandwidth')

    def test_releasing_the_ancillas_is_required(self):
        text = read_program(SOURCE.with_name('history.sysprog')).replace('\r\n', '\n')
        with self.assertRaises(VMError) as error:
            self.execute(text.replace(
                '  @1000 ns  release_ancilla  count=25  ancilla[0:24]\n', ''))
        self.assertEqual(error.exception.info['code'], 'ANCILLA_LEAK')


if __name__ == '__main__':
    unittest.main()
