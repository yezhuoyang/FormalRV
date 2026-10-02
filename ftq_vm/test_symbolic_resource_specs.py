from pathlib import Path
import tempfile
import unittest

from ftq_vm.gadget_service_cases import MACHINE, services
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import (VMError, parse_source, resource_quantity, _execute,
                           _check_lower_claims_on_trace)
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompiledTextGuards'


class SymbolicResourceSpecTests(unittest.TestCase):
    def run_text(self, text, all_paths=False):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'symbolic.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            if all_paths:
                return audit_guard_paths(source)
            return _execute(source, 200000, lambda *_: True,
                            _lower_claim_checker=_check_lower_claims_on_trace)

    def test_same_written_formula_for_all_small_counts(self):
        for profile, base, period in [('fast', 3000, 800), ('slow', 7100, 2400)]:
            text = read_program(ROOT / f'{profile}.symbolic.sysprog').replace('\r\n', '\n')
            for n in range(4):
                with self.subTest(profile=profile, n=n):
                    report = self.run_text(text.replace('witness n=2', f'witness n={n}'), True)
                    self.assertEqual(report['maximum_path_time_ns'], base + period*n)
                    self.assertEqual(report['maximum_path_qubits'], 1)
                    self.assertEqual(report['paths_checked'], 2**(n+1))

    def test_large_counts_change_only_witness(self):
        for profile, base, period in [('fast', 3000, 800), ('slow', 7100, 2400)]:
            text = read_program(ROOT / f'{profile}.symbolic.sysprog').replace('\r\n', '\n')
            for n in (1024, 50000):
                with self.subTest(profile=profile, n=n):
                    report = self.run_text(text.replace('witness n=2', f'witness n={n}'))
                    self.assertEqual(report['final_time_ns'], base + period*n)
                    self.assertEqual(report['operations'], 6 + 2*n)

    def test_arithmetic_and_units(self):
        for text, expected in [('2^3^2 ns', 512), ('(2^3)^2 ns', 64),
                               ('7/0 ns', 0), ('7%0 ns', 7), ('2-7 ns', 0),
                               ('(3+2*5) us', 13000), ('3·7 ns', 21)]:
            self.assertEqual(resource_quantity(text, 'ns', 1), expected)
        for text in ('3+n', '3+n total', '-3 ns'):
            with self.subTest(text=text), self.assertRaises(VMError):
                resource_quantity(text, 'ns', 1)

    def test_invalid_parameters_are_not_hidden_by_zero_count(self):
        text = read_program(ROOT / 'fast.symbolic.sysprog').replace('\r\n', '\n')
        text = text.replace('witness n=2', 'witness n=0').replace('3000 + 800*n', '3000 + 800*i')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'UNBOUND_PARAMETER')

    def test_symbolic_upper_is_enforced(self):
        text = read_program(ROOT / 'fast.symbolic.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('3000 + 800*n', '2999 + 800*n'))
        self.assertEqual(caught.exception.info['code'], 'PROGRAM_BUDGET')

    def test_symbolic_lower_is_checked_independently(self):
        text = read_program(ROOT / 'fast.symbolic.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('1200 + (100*(7+n) - 1200)', '3000 + 800*n'))
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_gadget_formals_shadow_globals_per_call(self):
        text = MACHINE + f'''params n
witness n=0
spec pulse:
  resource {{ qubits: n-n+1 total, runtime: 100*n ns, {services(gates=1)} }}
gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0](q,n) spans 100*n ns:
  for 0 <= k < n every 100 ns:
    @0 ns  H  data[q]
spec program:
  resource {{ qubits: 2 total, runtime: 300 ns }}
program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0,1)
  @0 ns  call pulse(1,3)
'''
        result = self.run_text(text)
        self.assertEqual(result['final_time_ns'], 300)
        self.assertEqual(result['reserved_peak_qubits'], 2)
        self.assertEqual([call['end_ns'] for call in result['calls']], [100, 300])
        self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 2)
        self.assertTrue(self.run_text(text, True)['resource_admitted'])

    def test_symbolic_service_profile_changes_per_call(self):
        text = MACHINE + f'''spec pulse:
  resource {{ qubits: 1 total, runtime: 100 ns, {services(gates='n')} }}
gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0](q,n) spans 100 ns:
  @0 ns  H data[q]
spec program:
  resource {{ qubits: 2 total, runtime: 100 ns }}
program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0,1)
  @0 ns  call pulse(1,3)
'''
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_SERVICE_CAPACITY')
        result = self.run_text(text.replace('max_parallel_gates: 2 total', 'max_parallel_gates: 4 total'))
        self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 4)


if __name__ == '__main__':
    unittest.main()
