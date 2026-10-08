"""Compiler-produced repeated factories retain caller values and retire private storage."""
from pathlib import Path
import tempfile
import unittest
from ftq_vm.sysprog import execute, expand, parse_source, VMError
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/MagicScope'
CASES = [('t_fast', 'rv_m', 1, 500), ('t_slow', 'rv_m_1', 1, 1700),
         ('ccz', 'rv_m', 3, 900)]


class MagicScopeTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_original_count_ports_workspace_and_retirement(self):
        for stem, name, width, latency in CASES:
            text = read_program(ROOT / f'{stem}.sysprog').replace('\r\n', '\n')
            for n in (0, 1, 2, 3, 7):
                peak = n*width+2 if n else 0
                runtime = 1000+n*latency if n else 0
                changed = text.replace(f'witness {name}=3', f'witness {name}={n}')
                changed = changed.replace(f'qubits: {3*width+2} total', f'qubits: {peak} total')
                changed = changed.replace(f'runtime: {1000+3*latency} ns', f'runtime: {runtime} ns')
                result, ops = self.evaluate(changed)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, runtime))
                draws = [o for o in ops if o.kind == 'request_magic']
                returns = [o for o in ops if o.kind == 'release_ancilla']
                self.assertEqual(len(draws), n)
                for i, draw in enumerate(draws):
                    self.assertEqual(draw.start, 1000+i*latency)
                    self.assertEqual(draw.qubits, tuple(('ancilla', i*width+j) for j in range(width)))
                    self.assertEqual(draw.work, tuple(('ancilla', n*width+2*i+j) for j in range(2)))
                    self.assertTrue(any(r.qubits == draw.work and r.start == draw.start+latency
                                        for r in returns))
                self.assertEqual(set(q for r in returns for q in r.qubits),
                                 set(q for d in draws for q in d.qubits+d.work))

    def test_capture_and_missing_workspace_returns_are_rejected(self):
        text = read_program(ROOT / 't_fast.sysprog').replace('\r\n', '\n')
        mutations = [text.replace('rv_m_1', 'rv_m'),
                     '\n'.join(line for line in text.splitlines()
                               if not ('release_ancilla' in line and 'rv_m_1' in line))]
        for changed in mutations:
            with self.assertRaises(VMError):
                self.evaluate(changed)

    def test_factory_services_and_preparation_bandwidth_are_enforced(self):
        text = read_program(ROOT / 't_fast.sysprog').replace('\r\n', '\n')
        for before, after in [('factories: 1 total', 'factories: 0 total'),
                              ('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
                              ('decoders: 1 total', 'decoders: 0 total'),
                              ('classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 0 bits/us'),
                              ('qubit_routing_bandwidth: 3 qubits/us', 'qubit_routing_bandwidth: 0 qubits/us'),
                              ('ancilla_bandwidth: 32 qubits/us', 'ancilla_bandwidth: 3 qubits/us'),
                              ('qubits: 32 total', 'qubits: 4 total'),
                              # Factory holds (owner decision 2026-10-07): the factory's own latency
                              # times a magic request; the machine-wide value applies without one.
                              ('latency: 500 ns', 'latency: 501 ns')]:
            with self.subTest(parameter=before), self.assertRaises(VMError):
                self.evaluate(text.replace(before, after, 1))
        result, _ = self.evaluate(text.replace('ancilla_bandwidth: 32 qubits/us',
                                              'ancilla_bandwidth: 4 qubits/us'))
        self.assertEqual(result['peak_qubits'], 5)


if __name__ == '__main__':
    unittest.main()
