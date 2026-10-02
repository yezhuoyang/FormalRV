"""Changing recursive selectors through the public PPM/QEC pipeline and native VM."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source, VMError

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / 'compiler/_build_three_paper_pipeline/default/bin'
PREPARE = Path(os.environ.get('PREPARE_QEC_BIN', BIN / 'prepare_qec.exe'))
SYSTEM = Path(os.environ.get('QEC_SYS', BIN / 'qec_sys.exe'))
SOURCE = ROOT / 'compiler/test/fixtures/translation/RecursiveChangingSelector.qppm'


@unittest.skipUnless(PREPARE.is_file() and SYSTEM.is_file(), 'build both public OCaml commands')
class RecursiveBoundTests(unittest.TestCase):
    def check_case(self, measurement=False):
        with tempfile.TemporaryDirectory(prefix='formalrv_recursive_bound_') as directory:
            base = Path(directory) / 'recursion'
            source = SOURCE
            if measurement:
                source = base.with_suffix('.qppm')
                source.write_text(SOURCE.read_text(encoding='utf-8').replace(
                    'gadget walk(depth, address):',
                    'gadget walk(depth, address):\n  measure Z data[0] -> c[0]').replace(
                    'program[q: 1, c: 0]:', 'program[q: 1, c: 1]:'), encoding='utf-8')
            machine = ('machine { qubits: 1000 total, factories: 1 total, max_parallel_gates: 8 total, '
                       'decoders: 4 total, classical_data_bandwidth: 10000 bits/us, '
                       'qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us, '
                       'gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: 500 ns, '
                       'route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, '
                       'magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n')
            specification = ('spec program:\n  resource { qubits_min: 0 total, qubits: 1000 total, '
                             'runtime_min: 0 ns, runtime: 1000000000 ns }\n') + '\n'.join(
                f'spec {name}:\n  resource {{ qubits: 1000 total, '
                'runtime: 1000000000 ns, gates: 8 total, factories: 1 total, '
                'decoders: 4 total, classical_data_bandwidth: 10000 bits/us, '
                'qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }\n'
                for name in ['walk'] + (['surfaceRound', 'surfaceRoundLogicalAncilla'] if measurement else []))
            base.with_suffix('.machine').write_text(machine, encoding='utf-8')
            base.with_suffix('.sysspec').write_text(specification, encoding='utf-8')
            before = SOURCE.read_bytes()
            commands = [
                [str(PREPARE), str(source), '--code', 'surface', '--distance', '3',
                 '-o', str(base.with_suffix('.qec'))],
                [str(SYSTEM), str(base.with_suffix('.qec')), '--machine', str(base.with_suffix('.machine')),
                 '--system-spec', str(base.with_suffix('.sysspec')), '-o', str(base.with_suffix('.sysprog'))]]
            for command in commands:
                result = subprocess.run(command, capture_output=True, text=True, encoding='utf-8', timeout=60)
                self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(SOURCE.read_bytes(), before)
            if os.environ.get('RECURSIVE_DEBUG_DIR'):
                debug = Path(os.environ['RECURSIVE_DEBUG_DIR'])
                debug.mkdir(parents=True, exist_ok=True)
                for suffix in ['.qec', '.sysprog']:
                    (debug / ('recursive_selector' + suffix)).write_bytes(base.with_suffix(suffix).read_bytes())
            report, code = run(base.with_suffix('.sysprog'), build(), validate_resources=True)
            self.assertEqual(code, 0, report)
            self.assertTrue(report['full_resource_validation'], report)
            self.assertNotIn(b'#', base.with_suffix('.sysprog').read_bytes())
            literal = execute(parse_source(base.with_suffix('.sysprog')))
            self.assertLessEqual(literal['peak_qubits'], report['peak_qubits_upper_bound'])
            self.assertLessEqual(literal['final_time_ns'], report['runtime_upper_bound_ns'])
            original = base.with_suffix('.sysprog').read_text(encoding='utf-8')
            mutation = original.replace('call walk(depth - 1,', 'call walk(depth,')
            self.assertNotEqual(original, mutation)
            bad = base.with_suffix('.bad.sysprog')
            bad.write_text(mutation, encoding='utf-8')
            refused, code = run(bad, build(), validate_resources=True)
            self.assertNotEqual(code, 0, refused)
            self.assertEqual(refused['code'], 'RECURSION', refused)
            with self.assertRaises(VMError) as caught:
                execute(parse_source(bad))
            self.assertEqual(caught.exception.info['code'], 'RECURSION')

    def test_changing_address_selector_is_bounded_and_admitted(self):
        self.check_case()

    def test_recursive_measurement_frames_remain_disjoint(self):
        self.check_case(measurement=True)


if __name__ == '__main__':
    unittest.main()
