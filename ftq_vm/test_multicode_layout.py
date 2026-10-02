"""Fixed-layout PPM compilation, independent VM admission, and rejection controls."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source

ROOT = Path(__file__).resolve().parents[1]


class MultiCodeLayoutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix='formalrv_multicode_')
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.output = Path(cls.tmp.name)
        build_dir = cls.output / 'ocaml-build'
        cls.compiler = build_dir / 'default'
        cls.vm = build()
        env = os.environ.copy()
        if os.name == 'nt':
            env['PATH'] = str(Path(os.environ['LOCALAPPDATA']) / 'opam/4.14.1/bin') + os.pathsep + env['PATH']
        result = subprocess.run(['dune', 'build', '--build-dir', str(build_dir), '-j', '2',
                                 'test/multicode_layout.exe', 'test/transfer_protocol.exe',
                                 'test/maintenance_input.exe',
                                 'bin/prepare_qec.exe', 'bin/qec_sys.exe',
                                 'bin/main.exe'], cwd=ROOT / 'compiler', env=env,
                                capture_output=True, text=True, encoding='utf-8', timeout=600)
        if result.returncode:
            raise RuntimeError(result.stderr[-2500:])
        result = subprocess.run([str(cls.compiler / 'test/multicode_layout.exe'), str(cls.output)],
                                capture_output=True, text=True, encoding='utf-8', timeout=120)
        if result.returncode:
            raise RuntimeError((result.stdout + result.stderr)[-2500:])
        result = subprocess.run([str(cls.compiler / 'test/maintenance_input.exe'), str(cls.output)],
                                capture_output=True, text=True, encoding='utf-8', timeout=120)
        if result.returncode:
            raise RuntimeError((result.stdout + result.stderr)[-2500:])
        result = subprocess.run([str(cls.compiler / 'test/transfer_protocol.exe'),
                                 str(ROOT / 'compiler/examples/multicode/transfer.qppm'), str(cls.output)],
                                capture_output=True, text=True, encoding='utf-8', timeout=180)
        if result.returncode:
            raise RuntimeError((result.stdout + result.stderr)[-2500:])

    def command(self, name, *args):
        return subprocess.run([str(self.compiler / 'bin' / (name + '.exe')), *map(str, args)],
                              capture_output=True, text=True, encoding='utf-8', timeout=120)

    def check_generated_cases(self, cases):
        for name, data_qubits in cases:
            with self.subTest(name=name):
                path = lambda ext: self.output / (name + ext)
                qec = path('.compiled.qec')
                sys = path('.compiled.sysprog')
                result = self.command('prepare_qec', path('.qppm'), '--code', 'steane',
                                      '--distance', '3', '--layout', path('.layout'), '-o', qec)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(qec.read_bytes(), path('.qec').read_bytes())
                result = self.command('qec_sys', qec, '--machine', path('.machine'),
                                      '--system-spec', path('.sysspec'), '-o', sys)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(sys.read_bytes(), path('.sysprog').read_bytes())
                report, status = run(sys, self.vm, validate_resources=True)
                self.assertEqual(status, 0, report)
                self.assertEqual(report['status'], 'RESOURCE_VALIDATED')
                self.assertEqual(report['initial_data_qubits'], data_qubits)
                reference = execute(parse_source(sys))
                self.assertGreaterEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertGreaterEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
                self.assertFalse(any(line.lstrip().startswith('#') for line in qec.read_text(encoding='utf-8').splitlines()))

    def test_ppm_to_qec_to_system_and_literal_vm(self):
        self.check_generated_cases((name, 11 if name == 'packed' else 39)
                                   for name in ('mixed', 'calls', 'prepared', 'packed'))

    def test_transfer_channels_compile_and_fit_vm_bounds(self):
        self.check_generated_cases((name, 11 if name == 'transfer_packed' else 39)
                                   for name in ('transfer_forward', 'transfer_reverse', 'transfer_roundtrip',
                                                'transfer_repeated', 'transfer_packed'))

    def test_transfer_vm_rejects_reduced_resources(self):
        original = (self.output / 'transfer_roundtrip.sysprog').read_text(encoding='utf-8')
        for label, changed in (
            ('transfer_data', original.replace('program[data: 39,', 'program[data: 38,', 1)),
            ('transfer_qubits', original.replace('qubits: 2000 total', 'qubits: 38 total', 1)),
            ('transfer_decoders', original.replace('decoders: 4 total', 'decoders: 0 total', 1)),
        ):
            with self.subTest(label=label):
                self.assertNotEqual(original, changed)
                path = self.output / (label + '.sysprog')
                path.write_text(changed, encoding='utf-8')
                report, status = run(path, self.vm, validate_resources=True)
                self.assertNotEqual(status, 0, report)

    def test_streaming_channels_compile_and_fit_vm_bounds(self):
        self.check_generated_cases((name, 11 if name == 'streaming_packed' else 39)
                                   for name in ('streaming_split', 'streaming_reverse', 'streaming_phase',
                                                'streaming_inline', 'streaming_packed'))

    def test_streaming_vm_rejects_reduced_resources(self):
        original = (self.output / 'streaming_phase.sysprog').read_text(encoding='utf-8')
        for label, changed in (
            ('streaming_data', original.replace('program[data: 39,', 'program[data: 38,', 1)),
            ('streaming_qubits', original.replace('qubits: 2000 total', 'qubits: 38 total', 1)),
            ('streaming_decoders', original.replace('decoders: 4 total', 'decoders: 0 total', 1)),
        ):
            with self.subTest(label=label):
                self.assertNotEqual(original, changed)
                path = self.output / (label + '.sysprog')
                path.write_text(changed, encoding='utf-8')
                report, status = run(path, self.vm, validate_resources=True)
                self.assertNotEqual(status, 0, report)

    def test_maintenance_with_syndromes_wider_than_decoder_latency(self):
        for name in ('wide_idle_zero', 'wide_idle_one', 'wide_idle_five', 'wide_idle_symbolic'):
            with self.subTest(name=name):
                path = self.output / (name + '.sysprog')
                report, status = run(path, self.vm, validate_resources=True)
                self.assertEqual(status, 0, report)
                reference = execute(parse_source(path))
                self.assertGreaterEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertGreaterEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
        original = (self.output / 'wide_idle_one.sysprog').read_text(encoding='utf-8')
        # Shortening a charged transfer must not be repaired by its later start.
        changed, count = re.subn(r'input_ns=4000', 'input_ns=3999', original)
        self.assertGreater(count, 0)
        path = self.output / 'wide_idle_short_input.sysprog'
        path.write_text(changed, encoding='utf-8')
        report, status = run(path, self.vm, validate_resources=True)
        self.assertNotEqual(status, 0, report)

    def test_public_driver_uses_the_same_mapping(self):
        qec = self.output / 'driver.qec'
        result = self.command('main', 'qec', self.output / 'mixed.qppm',
                              '--layout', self.output / 'mixed.layout', '--machine', self.output / 'mixed.machine',
                              '--system-spec', self.output / 'mixed.sysspec', '-o', qec)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('existing single-code Lean certificates do not certify', result.stdout)
        self.assertEqual(qec.with_suffix('.sysprog').read_bytes(), (self.output / 'mixed.sysprog').read_bytes())

    def test_bad_layout_preserves_output(self):
        layout = self.output / 'overlap.layout'
        layout.write_text('Memory steane d=3 wires=[0,2)\nProcessor surface d=5 wires=[1,3)\n', encoding='utf-8')
        qec = self.output / 'preserved.qec'
        qec.write_bytes(b'existing output\n')
        result = self.command('prepare_qec', self.output / 'mixed.qppm', '--code', 'steane',
                              '--distance', '3', '--layout', layout, '-o', qec)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('disjoint', result.stderr)
        self.assertEqual(qec.read_bytes(), b'existing output\n')

    def test_vm_rejects_insufficient_physical_data_and_qubits(self):
        original = (self.output / 'mixed.sysprog').read_text(encoding='utf-8')
        for label, changed in (
            ('data', original.replace('program[data: 39,', 'program[data: 38,', 1)),
            ('qubits', original.replace('qubits: 2000 total', 'qubits: 38 total', 1)),
        ):
            with self.subTest(label=label):
                self.assertNotEqual(original, changed)
                path = self.output / (label + '.sysprog')
                path.write_text(changed, encoding='utf-8')
                report, status = run(path, self.vm, validate_resources=True)
                self.assertNotEqual(status, 0, report)


if __name__ == '__main__':
    unittest.main()
