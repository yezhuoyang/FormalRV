"""Audit resource admission and the actual scheduled split on an entangled encoded input.

The small ideal simulator is an independent floating-point regression oracle. It is not a
production backend or a Lean premise. Gates reuse the existing small primitive oracle.
"""
from math import sqrt
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_maintenance_quantum import norm2, primitive
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/SplitBinding'
CASES = {'split1000': 7700, 'split2000': 12700, 'split_serial_decoder': 14300}


def project(state, wire, outcome):
    return [z if bool(i & (1 << wire)) == outcome else 0j for i, z in enumerate(state)]


def discard(state, wire, outcome):
    return [z for i, z in enumerate(state) if bool(i & (1 << wire)) == outcome]


def run_quantum(ops):
    # Choi input for the ZZ code: (|00>|0_ref> + |11>|1_ref>)/sqrt(2).
    initial = [1 / sqrt(2)] + [0j] * 6 + [1 / sqrt(2)]
    keys = [('data', 0), ('data', 1), ('reference', 0)]
    branches = [(keys, initial, {})]
    for op in sorted(ops, key=lambda item: (item.start, item.uid)):
        if op.kind in ('route', 'decode_syndrome'):
            continue
        after = []
        for keys, state, records in branches:
            if op.kind == 'request_ancilla':
                assert op.arg == len(op.qubits) and not set(keys).intersection(op.qubits)
                after.append((keys + list(op.qubits),
                              state + [0j] * (len(state) * (2**len(op.qubits) - 1)), records))
            elif op.kind == 'measure':
                assert len(op.qubits) == len(op.writes) == 1
                wire = keys.index(op.qubits[0])
                rotated = primitive(state, 'H', [wire]) if op.arg == 'X' else state
                assert op.arg in ('X', 'Z') and op.writes[0] not in records
                for bit in (False, True):
                    branch = project(rotated, wire, bit)
                    if norm2(branch) > 1e-24:
                        if op.arg == 'X':
                            branch = primitive(branch, 'H', [wire])
                        after.append((keys, branch, {**records, op.writes[0]: bit}))
            elif op.kind == 'release_ancilla':
                assert op.arg == len(op.qubits)
                current = [(keys, state, records)]
                for key in op.qubits:
                    children = []
                    for local_keys, local_state, local_records in current:
                        wire = local_keys.index(key)
                        for bit in (False, True):
                            child = discard(local_state, wire, bit)
                            if norm2(child) > 1e-24:
                                children.append((local_keys[:wire] + local_keys[wire+1:],
                                                 child, local_records))
                    current = children
                after.extend(current)
            else:
                assert op.kind in ('H', 'CZ', 'CNOT')
                after.append((keys, primitive(state, op.kind,
                                             [keys.index(key) for key in op.qubits]), records))
        branches = after
    densities = [[0j] * 64 for _ in range(2)]
    for final_keys, state, records in branches:
        assert final_keys == [('data', 0), ('data', 1), ('reference', 0)]
        assert records[('syndrome', 0)] is False
        result = records[('c', 0)] ^ records[('c', 1)]
        for i, a in enumerate(state):
            for j, b in enumerate(state):
                densities[result][8*i+j] += a * b.conjugate()
    return densities


def quantum_error(ops):
    actual = run_quantum(ops)
    expected = [[0j] * 64 for _ in range(2)]
    expected[0][0] = 0.5
    expected[1][63] = 0.5
    return max(abs(a - b) for left, right in zip(actual, expected) for a, b in zip(left, right))


class SplitBindingTests(unittest.TestCase):
    def test_resources_and_scheduled_quantum(self):
        for name, runtime in CASES.items():
            with self.subTest(name=name):
                source = parse_source(EXAMPLES / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (5, runtime))
                self.assertLess(quantum_error(expand(source)[0]), 1e-12)

    def test_resource_valid_wrong_pauli(self):
        source = read_program(EXAMPLES / 'split1000.sysprog').replace('\r\n', '\n')
        self.assertIn('CZ  ancilla[1]', source)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'wrong_pauli.sysprog'
            path.write_text(source.replace('CZ  ancilla[1]', 'CNOT  ancilla[1]'), encoding='utf-8')
            mutated = parse_source(path)
            self.assertEqual(execute(mutated)['final_time_ns'], 7700)
            # The wrong logical axis leaves the ZZ code: a nonzero syndrome branch appears.
            with self.assertRaises(AssertionError):
                quantum_error(expand(mutated)[0])

    def test_inadequate_machine(self):
        source = read_program(EXAMPLES / 'split2000.sysprog').replace('\r\n', '\n')
        changes = [('decoders: 2 total', 'decoders: 1 total'),
                   ('qubits: 5 total', 'qubits: 4 total'),
                   ('qubit_routing_bandwidth: 6 qubits/us', 'qubit_routing_bandwidth: 5 qubits/us'),
                   ('classical_data_bandwidth: 8 bits/us', 'classical_data_bandwidth: 3 bits/us')]
        with tempfile.TemporaryDirectory() as directory:
            for old, new in changes:
                with self.subTest(parameter=old):
                    path = Path(directory) / 'bad.sysprog'
                    self.assertIn(old, source)
                    path.write_text(source.replace(old, new, 1), encoding='utf-8')
                    with self.assertRaises(VMError):
                        execute(parse_source(path))


if __name__ == '__main__':
    unittest.main()
