"""Independent audits of direct QEC text compiler guard/conditional-frame outputs."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompiledTextGuards'


class CompiledTextGuardTests(unittest.TestCase):
    def audit(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'program.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path))

    def reject(self, profile, changes, code):
        text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
        for old, new in changes:
            self.assertIn(old, text)
            text = text.replace(old, new)
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)

    def test_every_small_loop_and_path_on_both_machines(self):
        for profile, measurement, decoder, frame in (
                ('fast', 500, 1200, 400), ('slow', 1100, 2500, 1200)):
            printed = 2 * measurement + decoder + 6 * frame
            for count in range(4):
                with self.subTest(profile=profile, count=count):
                    upper = 2 * measurement + decoder + (2 + 2 * count) * frame
                    text = (read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
                            .replace('witness n=2', f'witness n={count}')
                            .replace(f'runtime: {printed} ns', f'runtime: {upper} ns'))
                    result = self.audit(text)
                    self.assertTrue(result['resource_admitted'])
                    self.assertEqual(result['paths_checked'], 2 ** (count + 1))
                    self.assertEqual(result['maximum_path_time_ns'], upper)
                    self.assertEqual(result['maximum_path_qubits'], 1)
                    self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'], decoder)

    def test_overlapping_groups_consume_aggregate_bandwidth(self):
        for profile, old, bound in [('fast', 10, 8), ('slow', 3, 3)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            self.assertTrue(self.audit(text.replace(
                f'classical_data_bandwidth: {old} bits/us',
                f'classical_data_bandwidth: {bound} bits/us'))['resource_admitted'])
            self.reject(profile, [(f'classical_data_bandwidth: {old} bits/us',
                                   f'classical_data_bandwidth: {bound - 1} bits/us')],
                        'SERVICE_CAPACITY')

    def test_decoder_count(self):
        self.reject('fast', [('decoders: 1 total', 'decoders: 0 total')], 'SERVICE_CAPACITY')

    def test_decoder_latency(self):
        self.reject('fast', [('decoder_latency_ns: 1200 ns', 'decoder_latency_ns: 1201 ns')],
                    'DECODE_REQUIRED')

    def test_guard_latency(self):
        self.reject('fast', [('pauli_frame_update_ns: 400 ns', 'pauli_frame_update_ns: 401 ns')],
                    'GUARD_NOT_READY')

    def test_missing_decode(self):
        self.reject('fast', [('  @1000 ns  c[0:1] -> decode_syndrome  rounds=1\n', '')],
                    'DECODE_REQUIRED')


if __name__ == '__main__':
    unittest.main()
