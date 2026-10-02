"""Delayed roots still begin without allocated ancillas or protocol capabilities."""
import re
import unittest

from ftq_vm import test_guarded_clock as clock_cases
from ftq_vm.gadget_service_cases import MACHINE, LEAF
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, execute
from scripts.program_sources import read_program

ROOT = clock_cases.ROOT
move_program = clock_cases.move_program


class CanonicalClockTests(unittest.TestCase):
    run_text = clock_cases.GuardedClockTests.run_text

    def test_initial_delay_does_not_supply_missing_capabilities_or_release_workspace(self):
        cases = [('ancilla_latency', 'request_ancilla', 'USE_BEFORE_ALLOCATION'),
                 ('ancilla_latency', 'release_ancilla', 'ANCILLA_LEAK'),
                 ('routing_latency', 'route ', 'ROUTE_REQUIRED'),
                 ('decoder_latency', 'decode_syndrome', 'DECODE_REQUIRED')]
        for name, instruction, code in cases:
            text = read_program(ROOT / 'MachineParameters' / f'{name}.sysprog').replace('\r\n', '\n')
            changed = '\n'.join(line for line in text.splitlines()
                                if not (line.strip().startswith('@') and instruction in line)) + '\n'
            self.assertNotEqual(text, changed)
            for delta in (0, 137, 10003):
                with self.subTest(case=name, removed=instruction, delta=delta):
                    with self.assertRaises(VMError) as error:
                        self.run_text(move_program(changed, delta), execute)
                    self.assertEqual(error.exception.info['code'], code)

    def test_empty_call_loop_does_not_acquire_a_completion_time_from_an_epoch(self):
        text = MACHINE + LEAF + '''spec program:
  resource { qubits_min: 1 total, qubits: 1 total, runtime_min: 0 ns, runtime: 0 ns }
program[data: 1, ancilla: 0, c: 0, syndrome: 0]:
  for 0 <= i < 0 every 1000 ns:
    @0 ns  call pulse(0)
'''
        for delta in (0, 137, 10003):
            with self.subTest(delta=delta):
                result = self.run_text(move_program(text, delta), execute)
                self.assertEqual(result['final_time_ns'], 0)
                self.assertEqual(result['reserved_until_ns'], 0)
                self.assertEqual(result['peak_qubits'], 1)
                self.assertEqual(result['calls'], [])

    def test_delay_cannot_justify_a_stronger_causal_lower_bound(self):
        for name, upper in [('fast', 4437), ('slow', 21303)]:
            text = read_program(ROOT / 'GuardedNamedPorts' / f'epoch_{name}.sysprog').replace('\r\n', '\n')
            changed = re.sub(r'runtime_min: \d+ ns', f'runtime_min: {upper} ns', text)
            self.assertNotEqual(text, changed)
            with self.subTest(machine=name):
                with self.assertRaises(VMError) as error:
                    self.run_text(changed, audit_guard_paths)
                self.assertEqual(error.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
