"""Independent VM checks for actual R2 CSS fixtures and authored schedule comparisons."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / 'FormalRV/Examples/ScheduledExtraction'
EXPECTED = {
    'lp2_one': (35, 7, 17400), 'lp2_two': (69, 7, 32800),
    'lp2_slow': (35, 7, 23400), 'steane_one': (52, 8, 25100),
    'steane_two': (103, 8, 48200), 'steane_slow': (52, 8, 33100),
    'lp2_parallel': (70, 14, 17400), 'lp2_serial': (70, 13, 32800),
    'record_frame': (2, 1, 3000),
}


class ScheduledExtractionTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_actual_codes_and_schedules(self):
        for name, (operations, qubits, time) in EXPECTED.items():
            with self.subTest(name=name):
                result = execute(parse_source(CASES / (name + '.sysprog')))
                self.assertEqual(result['operations'], operations)
                self.assertEqual(result['peak_qubits'], qubits)
                self.assertEqual(result['reserved_peak_qubits'], qubits)
                self.assertEqual(result['final_time_ns'], time)

    def test_parallel_resource_demands(self):
        result = execute(parse_source(CASES / 'lp2_parallel.sysprog'))
        self.assertEqual(result['service_peaks'], {
            'factories': 0, 'max_parallel_gates': 2, 'decoders': 2,
            'classical_data_bandwidth': 4, 'qubit_routing_bandwidth': 10,
            'ancilla_bandwidth': 2})

    def test_each_active_service_limit_is_enforced(self):
        text = read_program(CASES / 'lp2_parallel.sysprog').replace('\r\n', '\n')
        machine = re.search(r'machine \{[^}]+\}', text)
        for name, limit in [('max_parallel_gates', 1), ('decoders', 1),
                            ('classical_data_bandwidth', 3),
                            ('qubit_routing_bandwidth', 9), ('ancilla_bandwidth', 1)]:
            with self.subTest(name=name):
                changed = re.sub(r'\b' + name + r': \d+', name + f': {limit}', machine[0])
                with self.assertRaises(VMError) as caught:
                    self.run_text(text[:machine.start()] + changed + text[machine.end():])
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_resource_audit_rejects_changed_quantum_dependency_order(self):
        with self.assertRaises(VMError) as caught:
            execute(parse_source(CASES / 'late_h.sysprog'))
        self.assertEqual(caught.exception.info['code'], 'DEPENDENCY_ORDER')

    def test_round_results_cannot_overwrite_an_earlier_syndrome(self):
        text = read_program(CASES / 'lp2_one.sysprog').replace('\r\n', '\n')
        changed = text.replace('-> syndrome[cbase + 1]', '-> syndrome[cbase]', 1)
        self.assertNotEqual(changed, text)
        with self.assertRaises(VMError) as caught:
            self.run_text(changed)
        self.assertEqual(caught.exception.info['code'], 'RECORD_OVERWRITE')

    def test_decoding_cannot_be_omitted(self):
        text = read_program(CASES / 'lp2_one.sysprog').replace('\r\n', '\n')
        text = '\n'.join(line for line in text.splitlines() if '-> decode_syndrome' not in line)
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'PENDING_SYNDROME')

    def test_work_and_epoch_changing_pulse_family(self):
        path = ROOT / 'FormalRV/Examples/CallMemory/pulse_family.sysprog'
        text = read_program(path).replace('\r\n', '\n')
        for count, epoch in [(0, 700), (1, 0), (7, 31), (1000, 900), (10000, 12345)]:
            with self.subTest(count=count, epoch=epoch):
                changed = text.replace('witness n=3, epoch=700',
                                       f'witness n={count}, epoch={epoch}')
                result = self.run_text(changed)
                self.assertEqual(result['operations'], count)
                self.assertEqual(result['peak_qubits'], 1)
                self.assertEqual(result['reserved_peak_qubits'], 1)
                self.assertEqual(result['final_time_ns'], epoch + 100 * count if count else 0)

    def test_local_pulse_proofs_do_not_authorize_overlapping_borrows(self):
        path = ROOT / 'FormalRV/Examples/CallMemory/pulse_family.sysprog'
        text = read_program(path).replace('\r\n', '\n').replace('every 100 ns:', 'every 50 ns:')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')


if __name__ == '__main__':
    unittest.main()
