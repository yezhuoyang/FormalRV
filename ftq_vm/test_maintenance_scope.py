"""Fresh maintenance binders, original syndrome coverage, and machine-sensitive admission."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_decode_batching import replay_density
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/MaintenanceScope'
CASES = [('rv_maint_decode', 2000, 2, 44500),
         ('rv_maint_round', 1500, 1, 46000), ('ordinary', 3000, 3, 44500)]


class MaintenanceScopeTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'test.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_original_rounds_records_and_time_on_three_machines(self):
        for name, latency, capacity, original in CASES:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for rounds in (0, 1, 2, 5, 9):
                jobs = (rounds + capacity - 1) // capacity
                runtime = 7700*rounds + jobs*latency
                variant = text.replace(f'witness {name}=5', f'witness {name}={rounds}')
                variant = variant.replace(f'runtime: {original} ns', f'runtime: {runtime} ns')
                result, ops = self.evaluate(variant)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']),
                                 (runtime, 5 if rounds else 4))
                decoders = [op for op in ops if op.kind == 'decode_syndrome']
                self.assertEqual([r for op in decoders for r in op.reads],
                                 [('syndrome', i) for i in range(2*rounds)])
                self.assertEqual([op.start for op in decoders],
                                 [7700*rounds+i*latency for i in range(jobs)])
                self.assertEqual(len([op for op in ops if op.kind == 'release_ancilla']), 2*rounds)

    def test_old_decoder_capture_is_refused(self):
        name = 'rv_maint_decode'
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(name+'_1', text)
        with self.assertRaises(VMError):
            self.evaluate(text.replace(name+'_1', name))

    def test_unused_round_shadow_does_not_change_this_zero_origin_trace(self):
        # Whole-file compiler scope admission forbids shadowing even when it is harmless.
        # Here the source count is only read outside the round body; resource VM execution
        # must not be mistaken for a proof of the stricter compiler scope policy.
        text = read_program(ROOT / 'rv_maint_round.sysprog').replace('\r\n', '\n')
        good, ops = self.evaluate(text)
        shadowed, old_ops = self.evaluate(text.replace('rv_maint_round_1', 'rv_maint_round'))
        self.assertEqual(good['final_time_ns'], shadowed['final_time_ns'])
        self.assertEqual([(o.kind, o.start, o.qubits, o.reads, o.writes) for o in ops],
                         [(o.kind, o.start, o.qubits, o.reads, o.writes) for o in old_ops])

    def test_all_used_service_capacities_and_decoder_latency(self):
        text = read_program(ROOT / 'rv_maint_decode.sysprog').replace('\r\n', '\n')
        for old, new in (
                ('qubits: 5 total', 'qubits: 4 total'),
                ('decoders: 1 total', 'decoders: 0 total'),
                ('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
                ('classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 1 bits/us'),
                ('qubit_routing_bandwidth: 5 qubits/us', 'qubit_routing_bandwidth: 4 qubits/us'),
                ('ancilla_bandwidth: 1 qubits/us', 'ancilla_bandwidth: 0 qubits/us')):
            with self.subTest(axis=old), self.assertRaises(VMError):
                self.evaluate(text.replace(old, new))
        changed = text.replace('decoder_latency_ns: 2000 ns', 'decoder_latency_ns: 2001 ns')
        changed = changed.replace('decode_syndrome=2000', 'decode_syndrome=2001')
        with self.assertRaises(VMError):
            self.evaluate(changed)

    def test_fresh_names_preserve_the_complete_ideal_syndrome_instrument(self):
        # [[4,2,2]] state plus a data-wire error gives a nontrivial signed syndrome.
        initial = {1: 2**-0.5, 14: 2**-0.5}
        results = []
        for name, _, _, _ in CASES:
            source = parse_source(ROOT / f'{name}.sysprog')
            ops = expand(source)[0]
            results.append(replay_density(ops, initial))
        expected_records = tuple((('syndrome', i), bool(i % 2)) for i in range(10))
        self.assertEqual(set(results[0]), {expected_records})
        expected_density = {(i, j): a * b.conjugate() for i, a in initial.items()
                            for j, b in initial.items()}
        observed = results[0][expected_records]
        for key in expected_density.keys() | observed.keys():
            self.assertLess(abs(expected_density.get(key, 0)-observed.get(key, 0)), 1e-12)
        self.assertEqual(results[0].keys(), results[1].keys())
        self.assertEqual(results[0].keys(), results[2].keys())
        for records in results[0]:
            for result in results[1:]:
                for key in results[0][records].keys() | result[records].keys():
                    self.assertLess(abs(results[0][records].get(key, 0)-result[records].get(key, 0)),
                                    1e-12)


if __name__ == '__main__':
    unittest.main()
