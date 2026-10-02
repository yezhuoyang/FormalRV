"""Actual compiler allocation wrappers must retain ownership past their lexical scope."""
from pathlib import Path
import tempfile
import unittest
from ftq_vm.sysprog import execute, expand, parse_source, VMError
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/PresenceScope'


class PresenceScopeTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'test.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_zero_or_one_allocation_and_late_release(self):
        for name in ('rv_alloc_present', 'rv_release_present'):
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for n in (0, 1, 3, 6):
                runtime = 1000+125*n if n else 0
                variant = text.replace(f'witness {name}=3', f'witness {name}={n}')
                variant = variant.replace('qubits: 3 total', f'qubits: {n} total')
                variant = variant.replace('runtime: 1375 ns', f'runtime: {runtime} ns')
                result, ops = self.evaluate(variant)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (n, runtime))
                allocations = [o for o in ops if o.kind == 'request_ancilla']
                releases = [o for o in ops if o.kind == 'release_ancilla']
                self.assertEqual((len(allocations), len(releases)), (int(n>0), int(n>0)))
                if n:
                    expected = tuple(('ancilla', i) for i in range(n))
                    self.assertEqual(allocations[0].qubits, expected)
                    self.assertEqual(releases[0].qubits, expected)
                    self.assertEqual(releases[0].start, runtime)
                    self.assertEqual([o.qubits for o in ops if o.kind == 'H'], [(q,) for q in expected])

    def test_early_release_and_captured_payload_are_refused(self):
        for name in ('rv_alloc_present', 'rv_release_present'):
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            with self.assertRaises(VMError):
                self.evaluate(text.replace(name+'_1', name))
            lines = text.splitlines()
            for i, line in enumerate(lines):
                if 'release_ancilla' in line:
                    lines[i] = '    @1000 ns  '+line.split(' ns  ', 1)[1]
            with self.assertRaises(VMError):
                self.evaluate('\n'.join(lines))

    def test_ancilla_payload_and_duration_jointly_limit_bandwidth(self):
        text = read_program(ROOT / 'rv_alloc_present.sysprog').replace('\r\n', '\n')
        for reset, capacity in ((500, 6), (1000, 3), (1500, 2)):
            changed = text.replace('reset_ns: 1000 ns', f'reset_ns: {reset} ns')
            changed = changed.replace('request_ancilla=1000', f'request_ancilla={reset}')
            changed = changed.replace('every 1000 ns', f'every {reset} ns')
            changed = changed.replace('*1000', f'*{reset}')
            changed = changed.replace('runtime: 1375 ns', f'runtime: {reset+375} ns')
            changed = changed.replace('ancilla_bandwidth: 8 qubits/us',
                                      f'ancilla_bandwidth: {capacity} qubits/us')
            result, _ = self.evaluate(changed)
            self.assertEqual(result['final_time_ns'], reset+375)
            with self.assertRaises(VMError):
                self.evaluate(changed.replace(f'ancilla_bandwidth: {capacity} qubits/us',
                                              f'ancilla_bandwidth: {capacity-1} qubits/us'))


if __name__ == '__main__':
    unittest.main()
