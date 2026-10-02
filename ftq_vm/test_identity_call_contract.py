"""Rebinding a magic-producing call must preserve workspace, returns and every service axis."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallStorage'


class IdentityCallContractTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'call.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_actual_rebound_call_preserves_resource_profile(self):
        base = execute(parse_source(ROOT / 'returned_magic.sysprog'))
        target = execute(parse_source(ROOT / 'returned_magic_relocated.sysprog'))
        for key in ('operations', 'final_time_ns', 'reserved_until_ns', 'peak_qubits',
                    'reserved_peak_qubits', 'service_peaks', 'reserved_service_peaks'):
            self.assertEqual(base[key], target[key], key)
        self.assertEqual(target['peak_qubits'], 3)
        self.assertEqual(target['final_time_ns'], 6000)
        self.assertTrue(all(value > 0 for value in target['service_peaks'].values()))

    def test_release_must_use_returned_identity(self):
        text = read_program(ROOT / 'returned_magic_relocated.sysprog').replace('\r\n', '\n')
        text = text.replace('count=1  ancilla[40]', 'count=1  ancilla[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'USE_BEFORE_ALLOCATION')

    def test_return_does_not_make_factory_work_complete_early(self):
        text = read_program(ROOT / 'returned_magic_relocated.sysprog').replace('\r\n', '\n')
        text = text.replace('@6000 ns  release_ancilla  count=1',
                            '@5999 ns  release_ancilla  count=1')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_factory_workspace_must_be_released_before_return(self):
        text = read_program(ROOT / 'returned_magic_relocated.sysprog').replace('\r\n', '\n')
        text = text.replace('  @6000 ns  release_ancilla  count=2  ancilla[base + 1:base + 2]\n', '')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'ANCILLA_LEAK')

    def test_each_machine_service_capacity_is_required(self):
        text = read_program(ROOT / 'returned_magic_relocated.sysprog').replace('\r\n', '\n')
        match = re.search(r'machine \{[^}]+\}', text)
        self.assertIsNotNone(match)
        for name in ('factories', 'max_parallel_gates', 'decoders', 'classical_data_bandwidth',
                     'qubit_routing_bandwidth', 'ancilla_bandwidth'):
            with self.subTest(service=name):
                machine = re.sub(r'\b' + name + r': \d+', name + ': 0', match[0])
                changed = text[:match.start()] + machine + text[match.end():]
                if name == 'factories':
                    changed = changed.replace('factories=2', 'factories=0')
                with self.assertRaises(VMError) as caught:
                    self.run_text(changed)
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
