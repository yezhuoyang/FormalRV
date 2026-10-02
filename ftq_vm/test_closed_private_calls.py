"""Independent audit of repeated opaque calls with released private blocks."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program


SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/GuardedInstrument/closed_private_calls.sysprog')


class ClosedPrivateCallsTests(unittest.TestCase):
    def text(self, n=4):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('witness n=4', f'witness n={n}')
        text = text.replace('runtime: 7217 ns', f'runtime: {17 + 1800*n if n else 0} ns')
        if not n:
            text = text.replace('qubits: 3 total, runtime_min: 900 ns, runtime: 0 ns',
                                'qubits: 3 total, runtime_min: 0 ns, runtime: 0 ns')
        return text

    def audit(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'closed.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, codes):
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertIn(caught.exception.info['code'], codes, caught.exception.info)

    def test_manual_counts_and_return_horizons(self):
        for n in (0, 1, 4, 31):
            with self.subTest(n=n):
                result = self.audit(self.text(n))
                self.assertEqual(result['peak_qubits'], 3 if n else 1)
                self.assertEqual(result['reserved_peak_qubits'], 3 if n else 1)
                self.assertEqual(result['final_time_ns'], 17 + 1800*(n-1) + 1137 if n else 0)
                self.assertEqual(result['reserved_until_ns'], 17 + 1800*n if n else 0)

    def test_physical_slack_does_not_allow_call_overlap(self):
        self.reject(self.text().replace('every 1800 ns', 'every 1799 ns'), ('CALL_OWNERSHIP',))

    def test_private_release_waits_for_preparation(self):
        self.reject(self.text(1).replace('@900 ns  release_ancilla', '@899 ns  release_ancilla'),
                    ('QUBIT_BUSY', 'RELEASE_BUSY'))

    def test_private_release_is_mandatory_at_return(self):
        text = self.text(1).replace('  @900 ns  release_ancilla  count=2  ancilla[base:base + 1]\n', '')
        self.reject(text, ('GADGET_RETURN', 'GADGET_RETURN_COUNT', 'QUBIT_LEAK', 'ANCILLA_LEAK'))

    def test_ancilla_volume_is_two_qubits_in_900_ns(self):
        self.reject(self.text(1).replace('ancilla_bandwidth: 3 qubits/us',
                                       'ancilla_bandwidth: 2 qubits/us', 1),
                    ('GADGET_SERVICE', 'SERVICE_CAPACITY'))

    def test_larger_request_at_same_latency_requires_more_bandwidth(self):
        text = self.text(1).replace('qubits: 3 total', 'qubits: 4 total').replace(
            'ancilla: 2', 'ancilla: 3').replace('count=2', 'count=3').replace(
            'base + 1', 'base + 2').replace('cell(2*i)', 'cell(3*i)')
        self.reject(text, ('GADGET_SERVICE_BUDGET', 'SERVICE_CAPACITY'))

    def test_machine_qubits_include_the_private_block(self):
        self.reject(self.text(1).replace('machine { qubits: 3 total', 'machine { qubits: 2 total'),
                    ('QUBIT_CAPACITY', 'CALL_QUBIT_CAPACITY'))

    def test_borrowed_port_remains_locked_after_its_last_gate(self):
        text = self.text(1) + '  @1300 ns  H  data[0]\n'
        self.reject(text, ('CALL_OWNERSHIP', 'CALL_MEMORY_OWNERSHIP'))


if __name__ == '__main__':
    unittest.main()
