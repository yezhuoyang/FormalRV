"""Source atomic decode: independent resource audit and limits of that audit's scope."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_decode_batching import replay_density
from scripts.program_sources import read_program


FIXTURE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/IdleMaintenance/atomic_decode.sysprog')


class AtomicDecodeTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'atomic.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_full_source_band_and_hand_resource_bound(self):
        result, ops = self.evaluate(read_program(FIXTURE).replace('\r\n', '\n'))
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (6000, 4))
        self.assertEqual(len(ops), 5)
        self.assertEqual(ops[-1].reads, tuple(('c', i) for i in range(7, 11)))
        self.assertEqual(ops[-1].arg, 2)

    def test_capacity_latency_boundary_changes_real_admission(self):
        text = read_program(FIXTURE).replace('\r\n', '\n')
        for latency, bandwidth in ((500, 8), (1500, 3), (2000, 2), (4000, 1)):
            variant = text.replace('decoder_latency_ns: 2000 ns',
                                   f'decoder_latency_ns: {latency} ns')
            variant = variant.replace('decode_syndrome=2000', f'decode_syndrome={latency}')
            variant = variant.replace('react=2000', f'react={latency}')
            variant = variant.replace('classical_data_bandwidth: 2 bits/us',
                                      f'classical_data_bandwidth: {bandwidth} bits/us')
            variant = variant.replace('runtime: 6000 ns', f'runtime: {4000+latency} ns')
            with self.subTest(latency=latency, bandwidth=bandwidth):
                result, _ = self.evaluate(variant)
                self.assertEqual(result['final_time_ns'], 4000+latency)
                with self.assertRaises(VMError):
                    self.evaluate(variant.replace(f'classical_data_bandwidth: {bandwidth} bits/us',
                                                  f'classical_data_bandwidth: {bandwidth-1} bits/us'))

    def test_start_delay_does_not_repair_bandwidth(self):
        text = read_program(FIXTURE).replace('\r\n', '\n')
        text = text.replace('classical_data_bandwidth: 2 bits/us',
                            'classical_data_bandwidth: 1 bits/us')
        text = text.replace('@4000 ns', '@1000000 ns')
        text = text.replace('runtime: 6000 ns', 'runtime: 1002000 ns')
        with self.assertRaises(VMError):
            self.evaluate(text)

    def test_decoding_preserves_actual_postmeasurement_quantum_and_records(self):
        _, ops = self.evaluate(read_program(FIXTURE).replace('\r\n', '\n'))
        initial = {0: .5, 3: .5j, 12: -.5, 15: -.5j}
        self.assertEqual(replay_density(ops, initial), replay_density(ops[:-1], initial))

    def test_resource_audit_alone_does_not_prove_source_record_coverage(self):
        # c records may be raw outputs. Dropping c[10] remains resource-admissible;
        # SystemDecode.mutations_refused rejects it against the actual source band.
        text = read_program(FIXTURE).replace('\r\n', '\n').replace('c[7:10] ->', 'c[7:9] ->')
        result, ops = self.evaluate(text)
        self.assertEqual(result['final_time_ns'], 6000)
        self.assertNotIn(('c', 10), ops[-1].reads)

    def test_actual_scheduler_attains_work_lower_bound(self):
        scheduled = FIXTURE.with_name('atomic_decode_scheduled.sysprog')
        result, ops = self.evaluate(read_program(scheduled).replace('\r\n', '\n'))
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (4000, 4))
        self.assertEqual([op.start for op in ops], [0, 0, 1000, 1000, 2000])
        # Four one-bit measurement transfers and one four-bit decode transfer.
        self.assertEqual((4*1000 + 2*2000) // 2, result['final_time_ns'])
        _, original = self.evaluate(read_program(FIXTURE).replace('\r\n', '\n'))
        initial = {0: .5, 3: .5j, 12: -.5, 15: -.5j}
        self.assertEqual(replay_density(ops, initial), replay_density(original, initial))


if __name__ == '__main__':
    unittest.main()
