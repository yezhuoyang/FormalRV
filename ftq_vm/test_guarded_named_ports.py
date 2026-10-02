"""Independent bounded path audit of nested, statically borrowed guarded ports."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardedNamedPorts'


class GuardedNamedPortTests(unittest.TestCase):
    def audit(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'ports.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path))

    def machine(self, text, name, value):
        return '\n'.join(re.sub(r'(?<![A-Za-z_])' + name + r': \d+',
                                f'{name}: {value}', line)
                         if line.startswith('machine {') else line
                         for line in text.splitlines()) + '\n'

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)
        return caught.exception.info

    def test_manual_bounds_on_distinct_machines(self):
        for name, busy, reserved, floor in [('fast', 3675, 4300, 2300),
                                           ('slow', 10775, 11300, 8100)]:
            with self.subTest(machine=name):
                result = self.audit(read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n'))
                self.assertEqual(result['paths_checked'], 4)
                self.assertEqual(result['fixed_call_interfaces'], 3)
                self.assertEqual(result['maximum_path_time_ns'], busy)
                self.assertEqual(result['maximum_reserved_until_ns'], reserved)
                self.assertEqual(result['maximum_reserved_qubits'], 4)
                self.assertEqual(result['lower_bound_evidence']['time_ns'], floor)

    def test_skipped_port_is_reserved_in_the_entire_parent_call(self):
        for name in ('fast', 'slow'):
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            # Only change the external H: both guarded pulses can be skipped.
            error = self.reject(text.replace('H  data[3]', 'H  data[1]'), 'CALL_OWNERSHIP')
            self.assertEqual([choice for _, choice in error['guard_choices']], [False, False])

    def test_parent_cannot_use_global_n_in_place_of_actual_n(self):
        for name in ('fast', 'slow'):
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            self.reject(text.replace('qubits: n total', 'qubits: 1 total'), 'GADGET_INTERFACE')

    def test_selector_bandwidth_exact_boundary(self):
        for name, bandwidth in [('fast', 4), ('slow', 2)]:
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            self.assertTrue(self.audit(self.machine(text, 'classical_data_bandwidth',
                                                   bandwidth))['resource_admitted'])
            self.reject(self.machine(text, 'classical_data_bandwidth', bandwidth-1),
                        'SERVICE_CAPACITY')

    def test_parent_gate_reservation_counts_even_when_pulses_are_skipped(self):
        for name in ('fast', 'slow'):
            text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            error = self.reject(self.machine(text, 'max_parallel_gates', 1),
                                'CALL_SERVICE_CAPACITY')
            self.assertEqual([choice for _, choice in error['guard_choices']], [False, False])

    def test_call_scope_does_not_capture_parent_loop_variable(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        self.reject(text.replace('runtime: 1000 ns', 'runtime: 1000*j ns'), 'UNBOUND_PARAMETER')

    def test_decoder_is_required_before_the_guarded_call(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        self.reject(text.replace('  @300 ns  c[0] -> decode_syndrome  rounds=1\n', ''),
                    'DECODE_REQUIRED')
        self.reject(self.machine(text, 'decoders', 0), 'SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
