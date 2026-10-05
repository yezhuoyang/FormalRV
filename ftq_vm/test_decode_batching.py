"""Audit actual OCaml maintenance output, not a duplicate decoder implementation."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.vm_audits.audit_encoder_maintenance import gate, split
from scripts.program_sources import read_program


FIXTURE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/IdleMaintenance/bounded_decode.sysprog')
SCHEDULED = FIXTURE.with_name('bounded_decode_scheduled.sysprog')


def replay_density(ops, initial, data_width=4):
    # Sparse ideal replay. Discard zero Kraus branches numerically; Lean retains all outcomes.
    branches = [(initial, {})]
    for op in ops:
        wires = [q if reg == 'data' else data_width + q for reg, q in op.qubits]
        if op.kind in ('H', 'CNOT'):
            branches = [(gate(v, op.kind, wires), r) for v, r in branches]
        elif op.kind in ('request_ancilla', 'release_ancilla'):
            for q in wires:
                branches = [(part, dict(r)) for v, r in branches
                            for _, part in split(v, q, True)]
        elif op.kind == 'measure':
            assert op.arg in ('X', 'Z') and len(wires) == len(op.writes) == 1
            q = wires[0]
            if op.arg == 'X':
                branches = [(gate(v, 'H', [q]), r) for v, r in branches]
            branches = [(part, {**r, op.writes[0]: bit}) for v, r in branches
                        for bit, part in split(v, q, False)]
            if op.arg == 'X':
                branches = [(gate(v, 'H', [q]), r) for v, r in branches]
        elif op.kind == 'decode_syndrome':
            assert all(key in r for _, r in branches for key in op.reads)
        else:
            assert op.kind == 'route'
    result = {}
    for v, r in branches:
        density = result.setdefault(tuple(sorted(r.items())), {})
        for i, a in v.items():
            for j, b in v.items():
                density[i, j] = density.get((i, j), 0j) + a * b.conjugate()
    return result


class DecodeBatchingTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'maintenance.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_hand_calculation_and_exact_record_partition(self):
        text = read_program(FIXTURE).replace('\r\n', '\n')
        for rounds in range(10):
            with self.subTest(rounds=rounds):
                jobs = (rounds + 1) // 2
                span = 7700 * rounds + 2000 * jobs
                variant = text.replace('witness rounds=5', f'witness rounds={rounds}')
                variant = variant.replace('runtime: 44500 ns', f'runtime: {span} ns')
                result, ops = self.evaluate(variant)
                self.assertEqual(result['final_time_ns'], span)
                self.assertEqual(result['peak_qubits'], 5 if rounds else 4)
                decodes = [op for op in ops if op.kind == 'decode_syndrome']
                self.assertEqual(len(decodes), jobs)
                self.assertEqual([r for op in decodes for r in op.reads],
                                 [('syndrome', i) for i in range(2 * rounds)])
                self.assertEqual([op.start for op in decodes],
                                 [7700 * rounds + 2000 * j for j in range(jobs)])
                self.assertEqual(len([op for op in ops if op.kind == 'release_ancilla']),
                                 2 * rounds)

    def test_each_used_capacity_is_enforced(self):
        text = read_program(FIXTURE).replace('\r\n', '\n')
        for before, after in (
                ('qubits: 5 total', 'qubits: 4 total'),
                ('decoders: 1 total', 'decoders: 0 total'),
                ('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
                ('classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 1 bits/us'),
                ('qubit_routing_bandwidth: 5 qubits/us',
                 'qubit_routing_bandwidth: 4 qubits/us'),
                ('ancilla_bandwidth: 1 qubits/us', 'ancilla_bandwidth: 0 qubits/us')):
            with self.subTest(parameter=before), self.assertRaises(VMError):
                self.evaluate(text.replace(before, after, 1))

    def test_missing_decode_retirement_route_and_early_decode_are_refused(self):
        text = read_program(FIXTURE).replace('\r\n', '\n')
        decoder_loop = text.index('  for 0 <= rv_maint_decode')
        variants = [text[:decoder_loop],
                    re.sub(r'^.*release_ancilla.*\n', '', text, flags=re.M),
                    re.sub(r'^.* ns  route .*\n', '', text, flags=re.M),
                    text.replace('@rounds*7700 ns', '@0 ns'),
                    text.replace('every 2000 ns:', 'every 1000 ns:')]
        for i, variant in enumerate(variants):
            with self.subTest(mutation=i), self.assertRaises(VMError):
                self.evaluate(variant)

    def test_decoder_latency_changes_rate_and_finish(self):
        text = read_program(FIXTURE).replace('\r\n', '\n')
        for latency in (1000, 1500, 3000, 5000):
            variant = text.replace('decoder_latency_ns: 2000 ns',
                                   f'decoder_latency_ns: {latency} ns')
            variant = variant.replace('decode_syndrome=2000', f'decode_syndrome={latency}')
            variant = variant.replace('react=2000', f'react={latency}')
            variant = variant.replace('every 2000 ns:', f'every {latency} ns:')
            span = 38500 + 3 * latency
            variant = variant.replace('runtime: 44500 ns', f'runtime: {span} ns')
            # The emitted four-bit batch requires ceil(4000 / latency) bits/us.
            with self.subTest(latency=latency):
                if latency < 2000:
                    with self.assertRaises(VMError):
                        self.evaluate(variant)
                else:
                    result, _ = self.evaluate(variant)
                    self.assertEqual(result['final_time_ns'], span)

    def test_optimized_schedule_overlaps_decoding_and_preserves_payloads(self):
        original, before = self.evaluate(read_program(FIXTURE).replace('\r\n', '\n'))
        result, after = self.evaluate(read_program(SCHEDULED).replace('\r\n', '\n'))
        self.assertEqual((original['final_time_ns'], result['final_time_ns']), (44500, 40500))
        self.assertEqual(result['peak_qubits'], 5)
        self.assertEqual([op.start for op in after if op.kind == 'decode_syndrome'],
                         [15400, 30800, 38500])
        def payload(op):
            return repr((op.kind, op.arg, op.qubits, op.reads, op.writes))
        self.assertEqual(sorted(map(payload, before)), sorted(map(payload, after)))

    def test_nonzero_encoded_state_entangled_with_spectator_is_preserved(self):
        # Two independent +XXXX/+ZZZZ codewords entangled with an untouched spectator.
        initial = {0: .5, 15: .5, (1 << 14) + 3: .5j, (1 << 14) + 12: .5j}
        expected = {(i, j): a * b.conjugate() for i, a in initial.items()
                    for j, b in initial.items()}
        for path in (FIXTURE, SCHEDULED):
            with self.subTest(file=path.name):
                _, ops = self.evaluate(read_program(path).replace('\r\n', '\n'))
                final = replay_density(ops, initial)
                key = tuple((('syndrome', i), 0) for i in range(10))
                self.assertEqual(set(final), {key})
                self.assertEqual(set(final[key]), set(expected))
                self.assertLess(max(abs(final[key][k] - v) for k, v in expected.items()), 1e-12)
                bad = list(ops)
                del bad[next(i for i, op in enumerate(bad) if op.kind == 'CNOT')]
                wrong = replay_density(bad, initial)
                self.assertNotEqual(set(wrong), {key})


if __name__ == '__main__':
    unittest.main()
