"""Independent audits of fresh R2 output with explicit maintenance and symbolic frames."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompiledMaintenance'


def mutations(source):
    return {
        'routing bandwidth': (source.replace('qubit_routing_bandwidth: 5 qubits/us',
                                            'qubit_routing_bandwidth: 4 qubits/us', 1),
                              'SERVICE_CAPACITY'),
        'ancilla bandwidth': (source.replace('ancilla_bandwidth: 1 qubits/us',
                                            'ancilla_bandwidth: 0 qubits/us', 1),
                              'SERVICE_CAPACITY'),
        'decoder count': (source.replace('decoders: 1 total', 'decoders: 0 total', 1),
                          'SERVICE_CAPACITY'),
        'physical capacity': (source.replace('qubits: 9 total', 'qubits: 8 total', 1),
                              'QUBIT_CAPACITY'),
        'missing route': ('\n'.join(line for line in source.splitlines()
                                    if '@1100 ns  route  ancilla[abase], data[' not in line)
                          + '\n', 'ROUTE_REQUIRED'),
        'early decode': (source.replace('@rounds*15400 ns  syndrome[',
                                        '@0 ns  syndrome[', 1), 'DEPENDENCY_ORDER'),
    }


class CompiledMaintenanceTests(unittest.TestCase):
    def test_zero_extraction_has_no_decoder(self):
        result = execute(parse_source(EXAMPLES / 'rounds_0.sysprog'))
        self.assertEqual((result['final_time_ns'], result['peak_qubits'], result['operations']),
                         (0, 8, 0))
        self.assertEqual(result['service_peaks']['decoders'], 0)

    def test_forced_empty_decoder_is_rejected(self):
        source = read_program(EXAMPLES / 'rounds_0.sysprog').replace('\r\n', '\n')
        mutant = re.sub(r'(for 0 <= rv_decode_present < )[^\n]+( every 2000 ns:)',
                        r'\g<1>1\g<2>', source)
        self.assertNotEqual(source, mutant)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'empty_decode.sysprog'
            path.write_text(mutant, encoding='utf-8')
            with self.assertRaises(VMError):
                execute(parse_source(path))

    def test_nested_return_boundary(self):
        path = EXAMPLES.parent / 'MixedSystemCalls/boundary_release.sysprog'
        result = execute(parse_source(path))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 1100))
        source = read_program(path).replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as directory:
            for old, new in [('@1000 ns  H  data[0]', '@999 ns  H  data[0]'),
                             ('@1000 ns  release_ancilla', '@1001 ns  release_ancilla')]:
                with self.subTest(change=new):
                    mutant = source.replace(old, new)
                    self.assertNotEqual(source, mutant)
                    target = Path(directory) / 'boundary.sysprog'
                    target.write_text(mutant, encoding='utf-8')
                    with self.assertRaises(VMError):
                        execute(parse_source(target))

    def test_parameter_instances_and_ssa(self):
        source = read_program(EXAMPLES / 'rounds_1.sysprog').replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as directory:
            for rounds in (2, 7, 16):
                with self.subTest(rounds=rounds):
                    text = source.replace('witness rounds=1', f'witness rounds={rounds}')
                    text = text.replace('runtime: 19400 ns', f'runtime: {15400*rounds+4000} ns')
                    path = Path(directory) / 'instance.sysprog'
                    path.write_text(text, encoding='utf-8')
                    parsed = parse_source(path)
                    result = execute(parsed)
                    self.assertEqual(result['final_time_ns'], 15400*rounds+4000)
                    self.assertEqual(result['peak_qubits'], 9)
                    ops, _ = expand(parsed)
                    records = [key for op in ops for key in op.writes]
                    ancillas = [key for op in ops if op.kind == 'request_ancilla'
                                for key in op.qubits]
                    self.assertEqual(len(records), 4*rounds)
                    self.assertEqual(len(records), len(set(records)))
                    self.assertEqual(len(ancillas), 4*rounds)
                    self.assertEqual(len(ancillas), len(set(ancillas)))

    def test_symbolic_batch_lifetimes(self):
        for blocks in (0, 1, 2):
            with self.subTest(blocks=blocks):
                result = execute(parse_source(EXAMPLES / f'family_{blocks}.sysprog'))
                self.assertEqual(result['final_time_ns'], 0 if blocks == 0 else 1000 + 9700*blocks)
                self.assertEqual(result['peak_qubits'], 0 if blocks == 0 else 4*blocks + 2)
                self.assertEqual(result['operations'], 0 if blocks == 0 else 18*blocks + 2)
                self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 4*blocks)

    def test_batch_bandwidth_and_early_return(self):
        source = read_program(EXAMPLES / 'family_2.sysprog').replace('\r\n', '\n')
        too_slow = source.replace('ancilla_bandwidth: 8 qubits/us',
                                  'ancilla_bandwidth: 7 qubits/us', 1)
        early = source.replace('@(1 - (1 - blocks*4))*1000 + blocks*9700 ns  release_ancilla',
                               '@1000 ns  release_ancilla', 1)
        with tempfile.TemporaryDirectory() as directory:
            for name, mutant in [('bandwidth', too_slow), ('early return', early)]:
                with self.subTest(mutation=name):
                    self.assertNotEqual(mutant, source)
                    path = Path(directory) / 'mutant.sysprog'
                    path.write_text(mutant, encoding='utf-8')
                    with self.assertRaises(VMError) as raised:
                        execute(parse_source(path))
                    if name == 'bandwidth':
                        self.assertEqual(raised.exception.info['code'], 'SERVICE_CAPACITY')
                        self.assertEqual(raised.exception.info['required'], 8)

    def test_manual_resources(self):
        for rounds in (1, 3, 5):
            with self.subTest(rounds=rounds):
                result = execute(parse_source(EXAMPLES / f'rounds_{rounds}.sysprog'))
                self.assertEqual(result['final_time_ns'], 15400 * rounds + 4000)
                self.assertEqual(result['peak_qubits'], 9)
                self.assertEqual(result['reserved_peak_qubits'], 9)
                self.assertEqual(result['operations'], 34 * rounds + 2)
                self.assertEqual(result['service_peaks'], dict(factories=0,
                    max_parallel_gates=1, decoders=1, classical_data_bandwidth=rounds,
                    qubit_routing_bandwidth=5, ancilla_bandwidth=1))

    def test_source_code_and_explicit_instructions(self):
        for rounds in (1, 3, 5):
            target = read_program(EXAMPLES / f'rounds_{rounds}.sysprog').replace('\r\n', '\n')
            source = read_program(EXAMPLES / f'rounds_{rounds}.qec').replace('\r\n', '\n')
            self.assertIn('FourTwoTwo [[4,2,2]]', source)
            self.assertIn('stab    X[0]X[1]X[2]X[3]', source)
            self.assertIn('stab    Z[0]Z[1]Z[2]Z[3]', source)
            self.assertNotRegex(target, r'\bidle_extract\b')
            self.assertNotIn('rv_datawidth', target)
            self.assertIn('params  rounds', target)
            self.assertIn('spec program:', target)

    def test_invalid_resources_and_dependencies(self):
        source = read_program(EXAMPLES / 'rounds_1.sysprog').replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as directory:
            for name, (mutant, code) in mutations(source).items():
                with self.subTest(mutation=name):
                    self.assertNotEqual(source, mutant)
                    path = Path(directory) / 'mutant.sysprog'
                    path.write_text(mutant, encoding='utf-8')
                    with self.assertRaises(VMError) as raised:
                        execute(parse_source(path))
                    self.assertEqual(raised.exception.info['code'], code)


if __name__ == '__main__':
    unittest.main()
