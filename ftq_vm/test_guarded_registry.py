"""Independent audit of equivalent calls reconstructed from a caller loop scope."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardedNamedPorts'


class GuardedRegistryTests(unittest.TestCase):
    def test_scoped_call_has_the_same_machine_dependent_resources(self):
        for name, physical, reserved, lower in [('fast', 3675, 4300, 2300),
                                               ('slow', 10775, 11300, 8100)]:
            with self.subTest(machine=name):
                result = audit_guard_paths(parse_source(ROOT / f'scoped_{name}.sysprog'))
                self.assertTrue(result['resource_admitted'])
                self.assertEqual(result['paths_checked'], 4)
                self.assertEqual(result['fixed_call_interfaces'], 3)
                self.assertEqual(result['maximum_path_time_ns'], physical)
                self.assertEqual(result['maximum_reserved_until_ns'], reserved)
                self.assertEqual(result['maximum_reserved_qubits'], 4)
                self.assertEqual(result['lower_bound_evidence']['time_ns'], lower)

    def test_unbound_argument_cannot_default_to_a_matching_zero(self):
        for name in ('fast', 'slow'):
            text = read_program(ROOT / f'scoped_{name}.sysprog').replace('\r\n', '\n')
            text = text.replace('batch(i-2,0,i-1)', 'batch(i-2,missing,i-1)')
            with self.subTest(machine=name), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'unbound.sysprog'
                path.write_text(text, encoding='utf-8')
                with self.assertRaises(VMError) as caught:
                    audit_guard_paths(parse_source(path))
                self.assertEqual(caught.exception.info['code'], 'UNBOUND_PARAMETER')


if __name__ == '__main__':
    unittest.main()
