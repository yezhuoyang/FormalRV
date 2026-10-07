"""Independent sparse statevector audit of actual exported CSS encoder words.

This does not use the compiler's symplectic propagation or Lean's checker. Basis amplitudes
are evolved directly, then tested against each declared signed Pauli operator.
"""
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
DIRECTORY = ROOT / 'FormalRV/Examples/EncoderWords'
NAMES = ['Steane', 'Surface3', 'Surface5', 'TwoLogical']


def run(gates):
    state = {0: 1 + 0j}
    for kind, q, *rest in gates:
        next_state = {}
        for basis, amplitude in state.items():
            bit = (basis >> q) & 1
            if kind == 'H':
                entries = [(basis & ~(1 << q), amplitude / math.sqrt(2)),
                           (basis | (1 << q), (-1 if bit else 1) * amplitude / math.sqrt(2))]
            elif kind in ('S', 'Sdg'):
                entries = [(basis, amplitude * ((1j if kind == 'S' else -1j) if bit else 1))]
            elif kind == 'X':
                entries = [(basis ^ (1 << q), amplitude)]
            elif kind == 'CNOT':
                entries = [(basis ^ ((1 << rest[0]) if bit else 0), amplitude)]
            else:
                raise AssertionError(f'unknown gate {kind}')
            for index, value in entries:
                next_state[index] = next_state.get(index, 0j) + value
        state = {i: a for i, a in next_state.items() if abs(a) > 1e-14}
    return state


def pauli(op, state):
    result = {}
    for basis, amplitude in state.items():
        index = basis
        value = -amplitude if op['negative'] else amplitude
        for q, kind in op['sites']:
            bit = (basis >> q) & 1
            if kind in ('X', 'Y'):
                index ^= 1 << q
            if kind == 'Y':
                value *= -1j if bit else 1j
            elif kind == 'Z' and bit:
                value = -value
        result[index] = value
    return result


def error(left, right):
    return sum(abs(left.get(i, 0j) - right.get(i, 0j)) ** 2
               for i in left.keys() | right.keys()) ** 0.5


def audit():
    hashes, cases = {}, []
    for name in NAMES:
        for suffix in ['.json', '.lean']:
            path = DIRECTORY / (name + suffix)
            hashes[path.relative_to(ROOT).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
        data = json.loads((DIRECTORY / (name + '.json')).read_text(encoding='utf-8'))
        state = run(data['gates'])
        norm = sum(abs(a) ** 2 for a in state.values())
        errors = [error(pauli(op, state), state) for op in data['stabs']]
        y = pauli(data['log_x'][0], pauli(data['log_z'][0], state))
        y = {i: 1j * a for i, a in y.items()}
        errors += [error(y, state)]
        errors += [error(pauli(op, state), state) for op in data['log_z'][1:]]
        assert abs(norm - 1) < 1e-10 and max(errors) < 1e-10, name
        wrong = run([['Sdg', *g[1:]] if g[0] == 'S' else g for g in data['gates']])
        wrong_y = pauli(data['log_x'][0], pauli(data['log_z'][0], wrong))
        wrong_y = {i: 1j * a for i, a in wrong_y.items()}
        wrong_error = error(wrong_y, wrong)
        assert abs(wrong_error - 2) < 1e-10, (name, wrong_error)
        cases.append(dict(name=name, physical_qubits=data['n'], logical_qubits=data['k'],
                          gates=len(data['gates']), occupied_basis_states=len(state),
                          checked_observables=len(errors), norm_squared=norm,
                          maximum_observable_error=max(errors), wrong_phase_error=wrong_error))
    for name, digest in hashes.items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest
    return dict(scope='Independent numerical sparse statevector audit; exact correctness is '
                      'proved separately by the Lean certificates.', artifacts=hashes, cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
