"""Clock shifts preserve demand and causal floors, including variable-size service requests."""
import json
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples'


def move_program(text, delta):
    header, body = text.split('\nprogram[', 1)
    before, specification = header.rsplit('\nspec program:', 1)
    specification = re.sub(r'(?<![A-Za-z_])runtime: (\d+) ns',
                           lambda m: f'runtime: {int(m[1]) + delta} ns', specification)
    body = re.sub(r'@(\d+) ns', lambda m: f'@{int(m[1]) + delta} ns', body)
    return before + '\nspec program:' + specification + '\nprogram[' + body


class GuardedClockTests(unittest.TestCase):
    def run_text(self, text, runner):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'clock.sysprog'
            path.write_text(text, encoding='utf-8')
            return runner(parse_source(path))

    def test_actual_shifted_files_retain_the_original_causal_floor(self):
        for name, delta, finish, upper, floor in [('fast', 137, 3675, 4300, 2300),
                                                 ('slow', 10003, 10775, 11300, 8100)]:
            with self.subTest(machine=name):
                original = read_program(ROOT / 'GuardedNamedPorts' / f'{name}.sysprog').replace('\r\n', '\n')
                path = ROOT / 'GuardedNamedPorts' / f'epoch_{name}.sysprog'
                self.assertEqual(read_program(path).replace('\r\n', '\n'), move_program(original, delta))
                result = audit_guard_paths(parse_source(path))
                self.assertTrue(result['resource_admitted'])
                self.assertEqual(result['paths_checked'], 4)
                self.assertEqual(result['maximum_path_time_ns'], finish + delta)
                self.assertEqual(result['maximum_reserved_until_ns'], upper + delta)
                self.assertEqual(result['maximum_reserved_qubits'], 4)
                self.assertEqual(result['lower_bound_evidence']['time_ns'], floor)

    def test_shifting_does_not_change_service_peaks_or_parameter_violations(self):
        directory = ROOT / 'MachineParameters'
        rows = json.loads((directory / 'expected.json').read_text(encoding='utf-8'))
        for row in rows:
            with self.subTest(case=row['name']):
                path = directory / (row['name'] + '.sysprog')
                original = execute(parse_source(path))
                moved = self.run_text(move_program(read_program(path).replace('\r\n', '\n'), 137), execute)
                self.assertEqual(moved['peak_qubits'], original['peak_qubits'])
                self.assertEqual(moved['service_peaks'], original['service_peaks'])
                self.assertEqual(moved['final_time_ns'], original['final_time_ns'] + 137)
                bad = directory / 'controls' / path.name
                with self.assertRaises(VMError) as caught:
                    self.run_text(move_program(read_program(bad).replace('\r\n', '\n'), 137), execute)
                self.assertEqual(caught.exception.info['code'], row['negative_code'])
                if row['negative_code'] == 'SERVICE_CAPACITY':
                    self.assertEqual(caught.exception.info['resource'], row['parameter'])

    def test_delayed_calls_still_require_decoding_and_full_port_exclusion(self):
        for name in ('fast', 'slow'):
            text = read_program(ROOT / 'GuardedNamedPorts' / f'epoch_{name}.sysprog').replace('\r\n', '\n')
            missing = re.sub(r'^.*decode_syndrome.*\n', '', text, flags=re.MULTILINE)
            for changed, code in [(missing, 'DECODE_REQUIRED'),
                                  (text.replace('H  data[3]', 'H  data[1]'), 'CALL_OWNERSHIP')]:
                with self.subTest(machine=name, violation=code):
                    with self.assertRaises(VMError) as caught:
                        self.run_text(changed, audit_guard_paths)
                    self.assertEqual(caught.exception.info['code'], code)


if __name__ == '__main__':
    unittest.main()
