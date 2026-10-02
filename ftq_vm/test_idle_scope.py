"""Positive maintenance must preserve original block/round/exclusion parameters."""
from pathlib import Path
import tempfile
import unittest
from ftq_vm.sysprog import execute, expand, parse_source, VMError
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/IdleScope'
NAMES = ('rv_maint_patch', 'rv_maint_data_present', 'rv_maint_family',
         'rv_maint_family_present', 'rv_maint_present')


class IdleScopeTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_data_rounds_exclusions_and_exact_records(self):
        for name in NAMES:
            text = read_program(ROOT / f'data_{name}.sysprog').replace('\r\n', '\n')
            latency = 3500 if name == 'rv_maint_family_present' else 2000
            for n in (0, 1, 2, 3):
                for excluded in (0, 4, 8):
                    active = [i for i in range(2) if 4*i != excluded]
                    runtime = len(active)*(7700*n+latency) if n else 0
                    changed = text.replace(f'witness {name}=1, excluded=0',
                                           f'witness {name}={n}, excluded={excluded}')
                    changed = changed.replace(f'runtime: {7700+latency} ns', f'runtime: {runtime} ns')
                    result, ops = self.evaluate(changed)
                    self.assertEqual((result['peak_qubits'], result['final_time_ns']),
                                     (9 if n else 8, runtime))
                    writes = [q for op in ops for q in op.writes]
                    reads = [q for op in ops for q in op.reads]
                    expected = [('syndrome', i*2*n+j) for i in active for j in range(2*n)]
                    self.assertEqual(writes, expected)
                    self.assertEqual(reads, expected)
                    for op in ops:
                        self.assertTrue(all(q[0] != 'data' or q[1]//4 in active for q in op.qubits))

    def test_nested_families_and_explicit_retirement(self):
        for name in NAMES:
            text = read_program(ROOT / f'family_{name}.sysprog').replace('\r\n', '\n')
            latency = 3500 if name == 'rv_maint_family_present' else 2000
            for n in (0, 1, 2, 3):
                peak, runtime = (4*n+2, 1000+n*(7700+latency)) if n else (0, 0)
                changed = text.replace(f'witness {name}=2', f'witness {name}={n}')
                changed = changed.replace('qubits: 10 total', f'qubits: {peak} total')
                changed = changed.replace(f'runtime: {1000+2*(7700+latency)} ns',
                                           f'runtime: {runtime} ns')
                result, ops = self.evaluate(changed)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, runtime))
                acquired = [q for op in ops if op.kind == 'request_ancilla' for q in op.qubits]
                retired = [q for op in ops if op.kind == 'release_ancilla' for q in op.qubits]
                self.assertEqual(len(acquired), 6*n)
                self.assertEqual(set(acquired), set(retired))
                self.assertEqual(len(set(acquired)), len(acquired))
                self.assertEqual([q for op in ops for q in op.writes],
                                 [('syndrome', i) for i in range(2*n)])

    def test_reintroduced_capture_changes_or_invalidates_execution(self):
        for stem, name in [('data_rv_maint_patch', 'rv_maint_patch'),
                           ('data_rv_maint_data_present', 'rv_maint_data_present'),
                           ('family_rv_maint_family', 'rv_maint_family'),
                           ('family_rv_maint_family_present', 'rv_maint_family_present'),
                           ('block_rv_maint_present', 'rv_maint_present')]:
            text = read_program(ROOT / f'{stem}.sysprog').replace('\r\n', '\n')
            if stem == 'data_rv_maint_patch':
                # With one round and only patch 1 active, capture is accidentally invisible.
                text = text.replace('witness rv_maint_patch=1', 'witness rv_maint_patch=2')
                text = text.replace('runtime: 9700 ns', 'runtime: 17400 ns')
            self.assertIn(name+'_1', text)
            _, expected = self.evaluate(text)
            try:
                _, actual = self.evaluate(text.replace(name+'_1', name))
            except VMError:
                continue
            self.assertNotEqual([(o.kind, o.start, o.qubits, o.reads, o.writes) for o in expected],
                                [(o.kind, o.start, o.qubits, o.reads, o.writes) for o in actual])

    def test_used_machine_limits_are_load_bearing(self):
        text = read_program(ROOT / 'family_rv_maint_family.sysprog').replace('\r\n', '\n')
        for before, after in [('qubits: 64 total', 'qubits: 9 total'),
                              ('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
                              ('decoders: 1 total', 'decoders: 0 total'),
                              ('classical_data_bandwidth: 64 bits/us', 'classical_data_bandwidth: 0 bits/us'),
                              ('qubit_routing_bandwidth: 5 qubits/us', 'qubit_routing_bandwidth: 4 qubits/us'),
                              ('ancilla_bandwidth: 64 qubits/us', 'ancilla_bandwidth: 7 qubits/us'),
                              ('decoder_latency_ns: 2000 ns', 'decoder_latency_ns: 2001 ns')]:
            with self.subTest(parameter=before), self.assertRaises(VMError):
                self.evaluate(text.replace(before, after, 1))

    def test_decode_bandwidth_scales_with_original_round_count(self):
        text = read_program(ROOT / 'data_rv_maint_data_present.sysprog').replace('\r\n', '\n')
        for n in (1, 2, 3):
            changed = text.replace('witness rv_maint_data_present=1',
                                   f'witness rv_maint_data_present={n}')
            changed = changed.replace('runtime: 9700 ns', f'runtime: {7700*n+2000} ns')
            changed = changed.replace('classical_data_bandwidth: 64 bits/us',
                                      f'classical_data_bandwidth: {n} bits/us')
            result, _ = self.evaluate(changed)
            self.assertEqual(result['service_peaks']['classical_data_bandwidth'], n)
            with self.assertRaises(VMError):
                self.evaluate(changed.replace(f'classical_data_bandwidth: {n} bits/us',
                                              f'classical_data_bandwidth: {n-1} bits/us'))


if __name__ == '__main__':
    unittest.main()
