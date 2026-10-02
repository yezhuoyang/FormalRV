"""Manual resource controls for changing borrowed pairs and variable private blocks."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program


SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/GuardedInstrument/multiport_private_calls.sysprog')


class MultiportPrivateCallsTests(unittest.TestCase):
    def text(self, n=4):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('witness n=4', f'witness n={n}')
        text = text.replace('runtime: 8017 ns', f'runtime: {17 + 2000*n if n else 0} ns')
        if not n:
            text = text.replace('qubits: 7 total, runtime_min: 1100 ns, runtime: 0 ns',
                                'qubits: 7 total, runtime_min: 0 ns, runtime: 0 ns')
        return text

    def audit(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'multiport.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, codes):
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertIn(caught.exception.info['code'], codes, caught.exception.info)

    def test_manual_counts_and_variable_private_peak(self):
        for n in (0, 1, 2, 3, 4, 31):
            with self.subTest(n=n):
                result = self.audit(self.text(n))
                self.assertEqual(result['peak_qubits'], 4 + min(n, 3))
                self.assertEqual(result['reserved_peak_qubits'], 4 + min(n, 3))
                self.assertEqual(result['final_time_ns'], 17 + 2000*(n-1) + 1311 if n else 0)
                self.assertEqual(result['reserved_until_ns'], 17 + 2000*n if n else 0)
                self.assertEqual([call['private_reservation_qubits'] for call in result['calls']],
                                 [1 + i % 3 for i in range(n)])

    def test_retained_spectator_qubits_cannot_disappear(self):
        # The first call uses only data[0:1], but all four caller inputs remain allocated.
        self.reject(self.text(1).replace('machine { qubits: 7 total', 'machine { qubits: 4 total'),
                    ('QUBIT_CAPACITY', 'CALL_QUBIT_CAPACITY'))

    def test_two_gates_really_require_two_slots(self):
        self.reject(self.text().replace('max_parallel_gates: 2 total',
                                       'max_parallel_gates: 1 total', 1),
                    ('SERVICE_CAPACITY', 'GADGET_SERVICE'))

    def test_three_ancillas_in_1100_ns_require_three_bandwidth_units(self):
        text = self.text(3).replace('ancilla_bandwidth: 3 qubits/us',
                                  'ancilla_bandwidth: 2 qubits/us')
        self.reject(text, ('SERVICE_CAPACITY', 'GADGET_SERVICE_BUDGET'))

    def test_size_one_is_admitted_with_one_bandwidth_unit(self):
        text = self.text(1).replace('ancilla_bandwidth: 3 qubits/us',
                                  'ancilla_bandwidth: 1 qubits/us')
        self.assertEqual(self.audit(text)['peak_qubits'], 5)

    def test_preparation_latency_cannot_be_ignored(self):
        text = self.text(1).replace('reset_ns: 1100 ns', 'reset_ns: 1101 ns').replace(
            'request_ancilla=1100', 'request_ancilla=1101')
        self.reject(text,
                    ('QUBIT_BUSY', 'RELEASE_BUSY'))

    def test_early_release_and_missing_release(self):
        self.reject(self.text(1).replace('@1100 ns  release_ancilla', '@1099 ns  release_ancilla'),
                    ('QUBIT_BUSY', 'RELEASE_BUSY'))
        text = self.text(1).replace(
            '  @1100 ns  release_ancilla  count=size  ancilla[base:base + size - 1]\n', '')
        self.reject(text, ('GADGET_RETURN', 'GADGET_RETURN_COUNT', 'QUBIT_LEAK', 'ANCILLA_LEAK'))

    def test_overlapping_shared_borrowed_pair_is_rejected(self):
        self.reject(self.text().replace('every 2000 ns', 'every 1999 ns'), ('CALL_OWNERSHIP',))

    def test_both_borrowed_ports_are_locked_during_call_slack(self):
        for port in (0, 1):
            self.reject(self.text(1) + f'  @1500 ns  H  data[{port}]\n',
                        ('CALL_OWNERSHIP', 'CALL_MEMORY_OWNERSHIP'))

    def test_untouched_port_can_run_if_service_capacity_is_available(self):
        # Whole-call gate reservation remains two even in physical slack; provide a third slot.
        text = self.text(1).replace('max_parallel_gates: 2 total',
                                   'max_parallel_gates: 3 total', 1)
        result = self.audit(text + '  @1500 ns  H  data[3]\n')
        self.assertEqual(result['peak_qubits'], 5)
        self.assertEqual(result['final_time_ns'], 1711)
        self.assertEqual(result['reserved_until_ns'], 2017)
        self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 3)

    def test_untouched_port_still_needs_a_service_slot(self):
        self.reject(self.text(1) + '  @1500 ns  H  data[3]\n',
                    ('CALL_SERVICE_CAPACITY',))


if __name__ == '__main__':
    unittest.main()
