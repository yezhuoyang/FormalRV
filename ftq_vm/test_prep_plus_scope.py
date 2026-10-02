"""Production R2 physical plus preparation: scope, resource admission, and quantum addresses."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_channel_schedule import complex_input, max_error
from ftq_vm.test_maintenance_quantum import primitive
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/PrepPlusScope'


class PrepPlusScopeTests(unittest.TestCase):
    def test_compiled_machine_variants(self):
        for name, finish, bandwidth in (('fast', 1140, 6), ('slow', 3620, 2)):
            source = parse_source(ROOT / f'{name}.sysprog')
            result = execute(source)
            self.assertEqual((result['peak_qubits'], result['final_time_ns']), (5, finish))
            self.assertEqual(result['service_peaks']['ancilla_bandwidth'], bandwidth)

    def load(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'test.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_compiler_addresses_and_releases(self):
        for name in ('rv_plus', 'rv_plus_1', 'ordinary'):
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for n in (0, 1, 3, 5):
                instance = text.replace(f'witness {name}=3', f'witness {name}={n}')
                instance = instance.replace('qubits: 5 total', f'qubits: {n+2} total')
                result, ops = self.load(instance)
                self.assertEqual(result['peak_qubits'], n+2)
                self.assertEqual(result['final_time_ns'], (1000 if n else 0)+1250)
                gates = [op for op in ops if op.kind == 'H']
                self.assertEqual([op.qubits for op in gates],
                                 [(('ancilla', n),), (('ancilla', n+1),)])
                self.assertEqual([op.start for op in gates],
                                 [(1000 if n else 0)+1000+j*125 for j in range(2)])
                allocations = [q for op in ops if op.kind == 'request_ancilla' for q in op.qubits]
                releases = [q for op in ops if op.kind == 'release_ancilla' for q in op.qubits]
                self.assertEqual(sorted(allocations), sorted(releases))
                self.assertEqual(len(set(allocations)), n+2)

    def test_machine_sensitivity(self):
        text = read_program(ROOT / 'rv_plus.sysprog').replace('\r\n', '\n')
        for reset, gate, bandwidth in ((500, 70, 6), (1000, 125, 3), (1500, 310, 2)):
            changed = text.replace('reset_ns: 1000 ns', f'reset_ns: {reset} ns')
            changed = changed.replace('request_ancilla=1000', f'request_ancilla={reset}')
            changed = changed.replace('gate1q_ns: 125 ns', f'gate1q_ns: {gate} ns')
            changed = changed.replace('gate1q=125', f'gate1q={gate}')
            changed = changed.replace('ancilla_bandwidth: 8 qubits/us',
                                      f'ancilla_bandwidth: {bandwidth} qubits/us')
            changed = changed.replace('every 1000 ns', f'every {reset} ns')
            changed = changed.replace('*1000', f'*{reset}')
            changed = changed.replace('+ 1000 ns', f'+ {reset} ns')
            changed = changed.replace('every 125 ns', f'every {gate} ns')
            changed = changed.replace('+ 1250 ns', f'+ {reset+2*gate} ns')
            changed = changed.replace('runtime: 2250 ns', f'runtime: {2*reset+2*gate} ns')
            result, _ = self.load(changed)
            self.assertEqual(result['final_time_ns'], 2*reset+2*gate)
            self.assertEqual(result['service_peaks']['ancilla_bandwidth'], bandwidth)
            with self.assertRaises(VMError):
                self.load(changed.replace(f'ancilla_bandwidth: {bandwidth} qubits/us',
                                          f'ancilla_bandwidth: {bandwidth-1} qubits/us'))

    def test_gate_duration_capacity_and_lifetimes_are_required(self):
        text = read_program(ROOT / 'rv_plus.sysprog').replace('\r\n', '\n')
        mutations = [
            text.replace('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
            text.replace('qubits: 8 total', 'qubits: 4 total'),
            text.replace('gate1q_ns: 125 ns', 'gate1q_ns: 126 ns')
                .replace('gate1q=125', 'gate1q=126'),
            '\n'.join(line for line in text.splitlines() if 'release_ancilla' not in line),
        ]
        for changed in mutations:
            with self.assertRaises(VMError):
                self.load(changed)

    def test_quantum_boundary_before_retirement(self):
        source = parse_source(ROOT / 'rv_plus.sysprog')
        ops = expand(source)[0]
        # At the gadget boundary before retirement, the H word must touch exactly 3 and 4.
        # Include a reference wire; comparing after discarding all ancillas would hide the bug.
        initial = complex_input(6)
        actual = initial
        for op in ops:
            if op.kind == 'H':
                actual = primitive(actual, 'H', [i for _, i in op.qubits])
        expected = primitive(primitive(initial, 'H', [3]), 'H', [4])
        captured = primitive(primitive(initial, 'H', [0]), 'H', [2])
        self.assertLess(max_error(actual, expected), 1e-12)
        self.assertGreater(max_error(actual, captured), 1e-4)


if __name__ == '__main__':
    unittest.main()
