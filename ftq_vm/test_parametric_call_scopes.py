from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, parse_source, execute
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ParametricCallScopes'


class ParametricCallScopesTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'scope.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def machine(self, text, name, value):
        lines = text.splitlines()
        lines = [re.sub(r'(?<![A-Za-z_])' + name + r': \d+', f'{name}: {value}', line)
                 if line.startswith('machine {') else line for line in lines]
        if name == 'factories':
            lines = [re.sub(r'factories=\d+', f'factories={value}', line)
                     if line.startswith('# schedule ') else line for line in lines]
        return '\n'.join(lines) + '\n'

    def test_two_machine_hand_calculations(self):
        for name, time, end, classical in [('fast', 2400, 900, 4), ('slow', 8050, 2250, 2)]:
            with self.subTest(machine=name):
                result = self.run_text(read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n'))
                self.assertEqual(result['operations'], 9)
                self.assertEqual(result['final_time_ns'], time)
                self.assertEqual(result['reserved_peak_qubits'], 2)
                self.assertEqual(result['service_peaks']['max_parallel_gates'], 2)
                self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 4)
                self.assertEqual(result['reserved_service_peaks']['classical_data_bandwidth'], classical)
                self.assertEqual([call['end_ns'] for call in result['calls']
                                  if call['name'] == 'outer'], [end//9, end])
                self.assertEqual([call['service_profile']['declared']['max_parallel_gates']
                                  for call in result['calls'] if call['name'] == 'pulse'],
                                 [1, 1, 2, 3])

    def test_nested_local_counts(self):
        for name, gate, base in [('fast', 100, 2400), ('slow', 250, 8050)]:
            original = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for count in (0, 1, 2, 3, 8, 32):
                with self.subTest(machine=name, count=count):
                    expected = max(base, gate*count*count)
                    text = original.replace('call outer(1,3)', f'call outer(1,{count})')
                    text = self.machine(text, 'max_parallel_gates', count+1)
                    text = text.replace(f'runtime: {base} ns', f'runtime: {expected} ns')
                    result = self.run_text(text)
                    self.assertEqual(result['final_time_ns'], expected)
                    self.assertEqual(result['operations'], 3+count*(count+1)//2)
                    self.assertEqual(result['reserved_peak_qubits'], 2)

    def test_all_six_reservation_capacities(self):
        original = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        for machine, field, unit in [
                ('max_parallel_gates', 'gates', 'total'),
                ('factories', 'factories', 'total'),
                ('decoders', 'decoders', 'total'),
                ('classical_data_bandwidth', 'classical_data_bandwidth', 'bits/us'),
                ('qubit_routing_bandwidth', 'qubit_routing_bandwidth', 'qubits/us'),
                ('ancilla_bandwidth', 'ancilla_bandwidth', 'qubits/us')]:
            with self.subTest(axis=machine):
                text = original.replace(f'{field}: 0 {unit}', f'{field}: n {unit}')
                required = 7 if machine == 'classical_data_bandwidth' else 4
                with self.assertRaises(VMError) as caught:
                    self.run_text(self.machine(text, machine, required-1))
                self.assertEqual(caught.exception.info['code'], 'CALL_SERVICE_CAPACITY')
                # At 100 ns the second outer call reserves 3 bits/us while the
                # measurement needs 4 bits/us. Both must count: the peak is 7.
                result = self.run_text(self.machine(text, machine, required))
                self.assertEqual(result['reserved_service_peaks'][machine], required)

    def test_parent_cannot_hide_child_reservation(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        start = text.index('spec outer:')
        text = text[:start] + text[start:].replace('gates: n total', 'gates: 0 total', 1)
        with self.assertRaises(VMError):
            self.run_text(text)

    def test_caller_loop_variable_cannot_leak_into_callee_contract(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('runtime: 100*n ns', 'runtime: 100*i ns'))
        self.assertEqual(caught.exception.info['code'], 'UNBOUND_PARAMETER')

    def test_gadget_runtime_is_checked_at_its_actual_arguments(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError):
            self.run_text(text.replace('runtime: 100*n ns', 'runtime: 99*n ns'))

    def test_shared_data_stays_private_for_the_whole_call(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        text = text[:text.index('program[')] + '''program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0,1)
  @200 ns  call pulse(0,1)
'''
        text = text.replace('runtime: 100*n ns', 'runtime: 1000*n ns')
        text = text.replace('spans 100*n ns', 'spans 1000*n ns')
        text = text.replace('runtime_min: 2000 ns', 'runtime_min: 0 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')


if __name__ == '__main__':
    unittest.main()
