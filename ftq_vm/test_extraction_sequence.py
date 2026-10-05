"""Actual non-CSS compiler output with delayed and overlapping decoder jobs."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.vm_audits.audit_current_paper_extraction import machine_field
from scripts.program_sources import read_program, read_program_bytes


EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ExtractionSequence'


class ExtractionSequenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.serial = read_program(EXAMPLES / 'three.sysprog').replace('\r\n', '\n')
        cls.overlap = read_program(EXAMPLES / 'traffic.sysprog').replace('\r\n', '\n')

    def test_actual_machine_sensitive_schedules(self):
        # The same QEC program and contracts, changing only shared classical bandwidth.
        self.assertEqual(read_program_bytes(EXAMPLES / 'three.qec'),
                         read_program_bytes(EXAMPLES / 'traffic.qec'))
        self.assertEqual((EXAMPLES / 'three.sysspec').read_bytes(),
                         (EXAMPLES / 'traffic.sysspec').read_bytes())
        for text, finish in [(self.serial, 77880), (self.overlap, 55160)]:
            result = run_text(text)
            self.assertEqual((result['peak_qubits'], result['final_time_ns']), (6, finish))
            self.assertEqual(result['operations'], 147)

    def test_overlapping_decoder_needs_the_extra_bandwidth(self):
        with self.assertRaises(VMError) as raised:
            run_text(machine_field(self.overlap, 'classical_data_bandwidth', 2))
        self.assertEqual(raised.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(raised.exception.info['resource'], 'classical_data_bandwidth')

    def test_each_active_capacity_is_enforced(self):
        for field, limit, error in [('qubits', 5, 'QUBIT_CAPACITY'),
                                    ('max_parallel_gates', 0, 'SERVICE_CAPACITY'),
                                    ('decoders', 0, 'SERVICE_CAPACITY'),
                                    ('qubit_routing_bandwidth', 4, 'SERVICE_CAPACITY'),
                                    ('ancilla_bandwidth', 2, 'SERVICE_CAPACITY')]:
            with self.subTest(field=field):
                with self.assertRaises(VMError) as raised:
                    run_text(machine_field(self.serial, field, limit))
                self.assertEqual(raised.exception.info['code'], error)

    def test_active_latencies_are_not_free_annotations(self):
        for field, latency in [('gate1q_ns', 31), ('gate2q_ns', 76), ('measure_ns', 601),
                               ('reset_ns', 401), ('route_latency_ns', 1101),
                               ('decoder_latency_ns', 20000)]:
            with self.subTest(field=field):
                with self.assertRaises(VMError):
                    run_text(machine_field(self.overlap, field, latency))

    def test_decoder_cannot_read_a_future_region(self):
        old = '@9720 ns  syndrome[0:3] -> decode_syndrome  rounds=1'
        self.assertEqual(self.overlap.count(old), 1)
        with self.assertRaises(VMError) as raised:
            run_text(self.overlap.replace(old, old.replace('[0:3]', '[12:15]')))
        self.assertEqual(raised.exception.info['code'], 'RECORD_NOT_READY')


if __name__ == '__main__':
    unittest.main()
