import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / 'compiler/_build_three_paper_preflight/default/bin'
PREPARE = Path(os.environ.get('PREPARE_QEC_BIN', BIN / 'prepare_qec.exe'))
SYSTEM = Path(os.environ.get('QEC_SYS', BIN / 'qec_sys.exe'))
MACHINE = ('machine { qubits: 1000 total, factories: 0 total, '
    'max_parallel_gates: 8 total, decoders: 4 total, '
    'classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, '
    'ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, '
    'measure_ns: 500 ns, reset_ns: 500 ns, route_latency_ns: 500 ns, '
    'decoder_latency_ns: 1000 ns, magic_state_latency_ns: 100000 ns, '
    'pauli_frame_update_ns: 100 ns }\n')
PROGRAM = 'spec program:\n  resource { qubits_min: 0 total, qubits: 1000 total, runtime_min: 0 ns, runtime: 1000000000 ns }\n'


def contract(name):
    return ('spec ' + name + ':\n  resource { qubits: 1000 total, runtime: 1000000000 ns, '
        'gates: 8 total, factories: 0 total, decoders: 4 total, '
        'classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, '
        'ancilla_bandwidth: 10000 qubits/us }\n')


@unittest.skipUnless(PREPARE.is_file() and SYSTEM.is_file(), 'build public OCaml commands')
class GeneratedHelperPreflight(unittest.TestCase):
    def test_missing_extraction_helpers_refuse_before_lowering_and_preserve_target(self):
        with tempfile.TemporaryDirectory(prefix='formalrv_helper_preflight_') as directory:
            base = Path(directory)
            qec = base / 'input.qec'
            source = ROOT / 'compiler/test/fixtures/translation/LoopBorrowedMaintenance.qppm'
            prepared = subprocess.run([str(PREPARE), str(source), '--code', 'surface',
                '--distance', '3', '-o', str(qec)], capture_output=True, text=True,
                encoding='utf-8', timeout=30)
            self.assertEqual(prepared.returncode, 0, prepared.stderr)
            machine = base / 'input.machine'
            machine.write_text(MACHINE, encoding='utf-8')
            specification = base / 'input.sysspec'
            output = base / 'kept.sysprog'
            for supplied, missing in [('', 'surfaceRound'),
                    (contract('surfaceRound'), 'surfaceRoundLogicalAncilla')]:
                specification.write_text(PROGRAM + supplied, encoding='utf-8')
                output.write_bytes(b'preserve previous output')
                result = subprocess.run([str(SYSTEM), str(qec), '--machine', str(machine),
                    '--system-spec', str(specification), '-o', str(output)], capture_output=True,
                    text=True, encoding='utf-8', timeout=30,
                    env=dict(os.environ, FORMALRV_PROFILE='1'))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('missing system resource contract for ' + missing, result.stderr)
                self.assertNotIn('START R2 ', result.stderr)
                self.assertEqual(output.read_bytes(), b'preserve previous output')

    def test_mapped_helpers_and_complete_input(self):
        with tempfile.TemporaryDirectory(prefix='formalrv_mapped_preflight_') as directory:
            base = Path(directory)
            source, layout, qec = (base / name for name in ['input.qppm', 'input.layout', 'input.qec'])
            source.write_text('code steane d=3\nprogram[q: 3, c: 1]:\n'
                '  measure X data[0] Z data[2] -> c[0]\n', encoding='utf-8')
            layout.write_text('Memory steane d=3 wires=[0,2)\n'
                'Processor surface d=5 wires=[2,3)\n', encoding='utf-8')
            prepared = subprocess.run([str(PREPARE), str(source), '--code', 'steane',
                '--distance', '3', '--layout', str(layout), '-o', str(qec)],
                capture_output=True, text=True, encoding='utf-8', timeout=30)
            self.assertEqual(prepared.returncode, 0, prepared.stderr)
            machine, specification, output = (base / name for name in
                ['input.machine', 'input.sysspec', 'kept.sysprog'])
            machine.write_text(MACHINE, encoding='utf-8')
            helpers = ['surfaceRound__Steane', 'surfaceRound__Surface',
                       'surfaceRoundLogicalAncilla__Steane']
            for missing in helpers + [None]:
                specification.write_text(PROGRAM + ''.join(contract(name) for name in helpers
                    if name != missing), encoding='utf-8')
                output.write_bytes(b'preserve previous output')
                result = subprocess.run([str(SYSTEM), str(qec), '--machine', str(machine),
                    '--system-spec', str(specification), '-o', str(output)], capture_output=True,
                    text=True, encoding='utf-8', timeout=30,
                    env=dict(os.environ, FORMALRV_PROFILE='1'))
                if missing is None:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn(b'gadget surfaceRound__Steane', output.read_bytes())
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('missing system resource contract for ' + missing, result.stderr)
                    self.assertNotIn('START R2 ', result.stderr)
                    self.assertEqual(output.read_bytes(), b'preserve previous output')


if __name__ == '__main__':
    unittest.main()
