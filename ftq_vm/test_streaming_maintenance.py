"""Audit fresh compiler-owned batches using the independent physical VM.

The age check is a compiler scheduling contract, not a claim about logical error rates.
Legacy listings intentionally remain regression inputs for the old delayed schedule.
"""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_decode_batching import replay_density
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/StreamingMaintenance'
CASES = [('rv_maint_decode', 2000, 2, 44500, 13500),
         ('rv_maint_round', 1500, 1, 46000, 5300),
         ('ordinary', 3000, 3, 44500, 22200)]


def observation(text):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / 'streaming.sysprog'
        path.write_text(text, encoding='utf-8')
        source = parse_source(path)
        return execute(source), expand(source)[0]


def decoded_ages(ops, measurement_latency, decoder_latency):
    measured = {key: op.start + measurement_latency
                for op in ops if op.kind == 'measure' for key in op.writes}
    decoded = {key: op.start + decoder_latency
               for op in ops if op.kind == 'decode_syndrome' for key in op.reads}
    assert measured.keys() == decoded.keys()
    return [decoded[key] - ready for key, ready in measured.items()]


class StreamingMaintenanceTests(unittest.TestCase):
    def test_machine_sensitive_batches_and_bounded_age(self):
        for name, latency, capacity, _, _ in CASES:
            text = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
            for rounds in range(31):
                with self.subTest(machine=name, rounds=rounds):
                    variant = text.replace(f'witness {name}=5', f'witness {name}={rounds}')
                    result, ops = observation(variant)
                    jobs = (rounds + capacity - 1) // capacity
                    self.assertEqual((result['final_time_ns'], result['peak_qubits']),
                                     (7700 * rounds + latency * jobs, 5 if rounds else 4))
                    decodes = [op for op in ops if op.kind == 'decode_syndrome']
                    self.assertEqual([op.start for op in decodes],
                                     [j * (capacity * 7700 + latency)
                                      + min(capacity, rounds - j * capacity) * 7700
                                      for j in range(jobs)])
                    self.assertEqual([key for op in decodes for key in op.reads],
                                     [('syndrome', i) for i in range(2 * rounds)])
                    self.assertEqual(sum(op.kind == 'release_ancilla' for op in ops), 2 * rounds)
                    self.assertTrue(all(0 <= age <= capacity * 7700 + latency
                                        for age in decoded_ages(ops, 1000, latency)))

    def test_hand_calculated_peak_delays_and_old_schedule_counterexample(self):
        for name, latency, capacity, finish, age in CASES:
            with self.subTest(machine=name):
                result, ops = observation(read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n'))
                self.assertEqual(result['final_time_ns'], finish)
                self.assertEqual(max(decoded_ages(ops, 1000, latency)), age)
                legacy = ROOT / 'FormalRV/Examples/MaintenanceScope' / f'{name}.sysprog'
                old_result, old_ops = observation(read_program(legacy).replace('\r\n', '\n'))
                self.assertEqual(old_result['final_time_ns'], finish)
                self.assertGreater(max(decoded_ages(old_ops, 1000, latency)),
                                   capacity * 7700 + latency)

    def test_used_machine_capacities_and_latency_are_enforced(self):
        text = read_program(DEST / 'rv_maint_decode.sysprog').replace('\r\n', '\n')
        for old, new in (
                ('qubits: 5 total', 'qubits: 4 total'),
                ('decoders: 1 total', 'decoders: 0 total'),
                ('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
                ('classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 1 bits/us'),
                ('qubit_routing_bandwidth: 5 qubits/us', 'qubit_routing_bandwidth: 4 qubits/us'),
                ('ancilla_bandwidth: 1 qubits/us', 'ancilla_bandwidth: 0 qubits/us')):
            with self.subTest(axis=old), self.assertRaises(VMError):
                observation(text.replace(old, new, 1))
        wrong = text.replace('decoder_latency_ns: 2000 ns', 'decoder_latency_ns: 2001 ns')
        wrong = wrong.replace('decode_syndrome=2000', 'decode_syndrome=2001').replace(
            'react=2000', 'react=2001')
        with self.assertRaises(VMError):
            observation(wrong)
        for parameter, hold, latency in (
                ('gate1q_ns', 'gate1q', 100), ('gate2q_ns', 'gate2q', 200),
                ('measure_ns', 'measure', 1000), ('reset_ns', 'request_ancilla', 1000),
                ('route_latency_ns', 'transit', 1000)):
            changed = text.replace(f'{parameter}: {latency} ns',
                                   f'{parameter}: {latency + 1} ns').replace(
                                       f'{hold}={latency}', f'{hold}={latency + 1}')
            with self.subTest(latency=parameter), self.assertRaises(VMError):
                observation(changed)

    def test_protocol_and_lifetime_mutations_fail(self):
        text = read_program(DEST / 'rv_maint_decode.sysprog').replace('\r\n', '\n')
        variants = [re.sub(r'^.*decode_syndrome  rounds=.*\n', '', text, flags=re.M),
                    re.sub(r'^.*release_ancilla.*\n', '', text, flags=re.M),
                    re.sub(r'^.* ns  route .*\n', '', text, flags=re.M),
                    re.sub(r'@[^\n]* ns  (syndrome\[[^\n]*decode_syndrome)',
                           r'@0 ns  \1', text)]
        for index, variant in enumerate(variants):
            with self.subTest(mutation=index), self.assertRaises(VMError):
                observation(variant)

    def test_full_quantum_instrument_and_record_values_are_unchanged(self):
        # Error-bearing codeword, with a coherent spectator, gives nonzero syndromes.
        initial = {1: .5, 14: .5, (1 << 14) + 1: .5j, (1 << 14) + 14: .5j}
        for name, _, _, _, _ in CASES:
            with self.subTest(machine=name):
                _, ops = observation(read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n'))
                legacy = ROOT / 'FormalRV/Examples/MaintenanceScope' / f'{name}.sysprog'
                _, old_ops = observation(read_program(legacy).replace('\r\n', '\n'))
                before, after = replay_density(old_ops, initial), replay_density(ops, initial)
                expected = tuple((('syndrome', i), bool(i % 2)) for i in range(10))
                self.assertEqual(set(before), {expected})
                self.assertEqual(before, after)


if __name__ == '__main__':
    unittest.main()
