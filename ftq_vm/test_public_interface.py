"""Public declarations must constrain execution, including deliberately false interfaces."""
import tempfile
import unittest
import contextlib
import io
import json
from pathlib import Path
from ftq_vm.sysprog import execute, parse_source, VMError, main
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'FormalRV/Examples/SystemScheduling/returned_preparation.sysprog'
CLAUSE = ('  resource_interface { borrows: none; private: ancilla[base]; '
          'returns: ancilla[base]; private_qubits: 1 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }')


def source():
    text = read_program(BASE).replace('\r\n', '\n')
    return text.replace('\ngadget prepareReturn', '\n' + CLAUSE + '\ngadget prepareReturn')


class PublicInterfaceTests(unittest.TestCase):
    def test_strict_mode_refuses_missing_interface(self):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = main([str(BASE), '--require-public-interfaces', '--json'])
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(output.getvalue())['code'], 'MISSING_INTERFACE')

    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_two_parallel_calls_and_returned_identity(self):
        result = self.run_text(source())
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 1100))

    def test_false_declarations_refused(self):
        for old, new in [
            ('returns: ancilla[base]', 'returns: none'),
            ('private: ancilla[base]', 'private: ancilla[base+1]'),
            ('private_qubits: 1 total', 'private_qubits: 0 total'),
            ('private_qubits: 1 total', 'private_qubits: 2 total'),
            ('private_qubits: 1 total', 'private_qubits: 1'),
            ('private_qubits: 1 total', 'private_qubits: missing total'),
            ('borrows: none', 'borrows: ancilla[base]'),
            ('reads: none', 'reads: syndrome[0]'),
            ('writes: none', 'writes: c[0]'),
            ('pending: none', 'pending: syndrome[0]'),
            ('routing: local', 'routing: inherited'),
            ('decodes: none', 'decodes: syndrome[0]'),
            ('; pending: none', ''),
            ('; pending: none', '; surprise: none'),
            ('; pending: none', '; pending: none; pending: none'),
        ]:
            with self.subTest(new=new), self.assertRaises(VMError):
                self.run_text(source().replace(old, new))

    def test_duplicate_clause_refused(self):
        with self.assertRaises(VMError):
            self.run_text(source().replace(CLAUSE, CLAUSE + '\n' + CLAUSE))

    def test_machine_ancilla_bandwidth_still_checked(self):
        with self.assertRaises(VMError):
            self.run_text(source().replace('ancilla_bandwidth: 10 qubits/us',
                                           'ancilla_bandwidth: 1 qubits/us'))

    def test_nested_contract(self):
        text = source()
        spec_start = text.index('spec prepareReturn:')
        spec_end = text.index('\ngadget prepareReturn')
        parent_spec = text[spec_start:spec_end].replace('prepareReturn', 'pair')
        parent_spec = parent_spec.replace('qubits: 1 total', 'qubits: 2 total')
        parent_spec = parent_spec.replace('ancilla_bandwidth: 1 qubits/us',
                                          'ancilla_bandwidth: 2 qubits/us')
        parent_spec = parent_spec.replace('ancilla[base]', 'ancilla[base:base+1]')
        parent = ('\ngadget pair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1000 ns:\n'
                  '  @0 ns call prepareReturn(base)\n'
                  '  @0 ns call prepareReturn(base+1)\n')
        text = text[:spec_start] + parent_spec + '\n' + text[spec_start:]
        text = text.replace('\nprogram[', parent + '\nprogram[')
        text = text.replace('  @0 ns  call prepareReturn(0)\n  @0 ns  call prepareReturn(1)',
                            '  @0 ns call pair(0)')
        result = self.run_text(text)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 1100))

    def test_measurement_decoder_record_boundary(self):
        machine = next(line for line in source().splitlines() if line.startswith('machine '))
        text = machine + '''
spec readout:
  resource { qubits: 1 total, runtime: 2300 ns, gates: 0 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 4 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }
  resource_interface { borrows: data[0]; private: none; returns: none; private_qubits: 0 total; reads: none; controls: none; writes: syndrome[0]; pending: none; decodes: syndrome[0]; routing: local }
spec program:
  resource { qubits: 1 total, runtime: 2300 ns }
gadget readout[data: 1, ancilla: 0, c: 0, syndrome: 1]() spans 2300 ns:
  @0 ns measure basis=Z data[0] -> syndrome[0]
  @300 ns syndrome[0] -> decode_syndrome rounds=1
program[data: 1, ancilla: 0, c: 0, syndrome: 1]:
  @0 ns call readout()
'''
        result = self.run_text(text)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (1, 2300))
        with self.assertRaises(VMError):
            self.run_text(text.replace('pending: none', 'pending: syndrome[0]'))

    def test_imported_record_decoding_effect(self):
        machine = next(line for line in source().splitlines() if line.startswith('machine '))
        text = machine + '''
spec decode:
  resource { qubits: 0 total, runtime: 2000 ns, gates: 0 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }
  resource_interface { borrows: none; private: none; returns: none; private_qubits: 0 total; reads: syndrome[0]; controls: none; writes: none; pending: none; decodes: syndrome[0]; routing: local }
spec program:
  resource { qubits: 1 total, runtime: 2300 ns }
gadget decode[data: 0, ancilla: 0, c: 0, syndrome: 1]() spans 2000 ns:
  @0 ns syndrome[0] -> decode_syndrome rounds=1
program[data: 1, ancilla: 0, c: 0, syndrome: 1]:
  @0 ns measure basis=Z data[0] -> syndrome[0]
  @300 ns call decode()
'''
        result = self.run_text(text)
        self.assertEqual(result['final_time_ns'], 2300)
        with self.assertRaises(VMError):
            self.run_text(text.replace('decodes: syndrome[0]', 'decodes: none'))

    def test_gadget_cannot_import_caller_route(self):
        machine = next(line for line in source().splitlines() if line.startswith('machine '))
        text = machine + '''
spec pair:
  resource { qubits: 2 total, runtime: 200 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }
  resource_interface { borrows: data[0:1]; private: none; returns: none; private_qubits: 0 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }
spec program:
  resource { qubits: 2 total, runtime: 1200 ns }
gadget pair[data: 2, ancilla: 0, c: 0, syndrome: 0]() spans 200 ns:
  @0 ns CNOT data[0], data[1]
program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns route data[0], data[1]
  @1000 ns call pair()
'''
        with self.assertRaises(VMError) as raised:
            self.run_text(text)
        self.assertEqual(raised.exception.info['code'], 'GADGET_ROUTE_REQUIRED')
        # Move routing inside the gadget: same hand-calculated program duration.
        text = text.replace('runtime: 200 ns', 'runtime: 1200 ns')
        text = text.replace('qubit_routing_bandwidth: 0 qubits/us',
                            'qubit_routing_bandwidth: 2 qubits/us')
        text = text.replace('spans 200 ns:', 'spans 1200 ns:')
        text = text.replace('  @0 ns CNOT', '  @0 ns route data[0], data[1]\n  @1000 ns CNOT')
        text = text.replace('  @0 ns route data[0], data[1]\n  @1000 ns call pair()',
                            '  @0 ns call pair()')
        self.assertEqual(self.run_text(text)['final_time_ns'], 1200)

    def test_parent_cannot_use_hidden_child_route(self):
        machine = next(line for line in source().splitlines() if line.startswith('machine '))
        interface = ('  resource_interface { borrows: data[0:1]; private: none; returns: none; '
                     'private_qubits: 0 total; reads: none; controls: none; writes: none; '
                     'pending: none; decodes: none; routing: local }\n')
        text = machine + '''
spec child:
  resource { qubits: 2 total, runtime: 1000 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 0 qubits/us }
''' + interface + '''spec parent:
  resource { qubits: 2 total, runtime: 1200 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 0 qubits/us }
''' + interface + '''spec program:
  resource { qubits: 2 total, runtime: 1200 ns }
gadget child[data: 2, ancilla: 0, c: 0, syndrome: 0]() spans 1000 ns:
  @0 ns route data[0], data[1]
gadget parent[data: 2, ancilla: 0, c: 0, syndrome: 0]() spans 1200 ns:
  @0 ns call child()
  @1000 ns CNOT data[0], data[1]
program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns call parent()
'''
        with self.assertRaises(VMError) as raised:
            self.run_text(text)
        self.assertEqual(raised.exception.info['code'], 'GADGET_ROUTE_REQUIRED')
        text = text.replace('1200 ns', '2200 ns').replace(
            '  @1000 ns CNOT', '  @1000 ns route data[0], data[1]\n  @2000 ns CNOT')
        self.assertEqual(self.run_text(text)['final_time_ns'], 2200)


if __name__ == '__main__':
    unittest.main()
