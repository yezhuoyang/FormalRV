"""Independent small state-vector audit of the actual maintenance gate instructions.

The VM separately checks the full program's resources. This deliberately small ideal
simulator is a regression oracle, not part of the Lean proof or a noise model.
"""
from itertools import product
from math import sqrt
from pathlib import Path
import unittest

from ftq_vm.sysprog import execute, expand, parse_source

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples'


def norm2(state):
    return sum(abs(z)**2 for z in state)


def primitive(state, kind, wires):
    out = [0j] * len(state)
    a = 1 << wires[0]
    for i, z in enumerate(state):
        bit = bool(i & a)
        if kind == 'H':
            out[i & ~a] += z / sqrt(2)
            out[i | a] += (-z if bit else z) / sqrt(2)
        elif kind == 'X':
            out[i ^ a] += z
        elif kind == 'Z':
            out[i] += -z if bit else z
        elif kind in ('CNOT', 'CZ', 'CY'):
            b = 1 << wires[1]
            if not bit:
                out[i] += z
            elif kind == 'CNOT':
                out[i ^ b] += z
            elif kind == 'CZ':
                out[i] += -z if i & b else z
            else:
                out[i ^ b] += (-1j if i & b else 1j) * z
        else:
            raise AssertionError(f'unsupported audit gate {kind}')
    return out


def branch(ops, width, initial, outcomes):
    """One fresh, exclusive scratch carrier; no branch normalization or sign erasure."""
    state = list(initial)
    active = None
    measured = False
    cursor = 0
    for op in ops:
        if op.kind == 'route':
            continue  # Its actual placement/readiness is checked by execute().
        if op.kind == 'request_ancilla':
            assert active is None and op.arg == 1
            active = op.qubits[0]
            measured = False
            state += [0j] * len(state)
        elif op.kind == 'release_ancilla':
            assert measured and op.qubits == (active,)
            active = None
        elif op.kind == 'measure':
            assert op.qubits == (active,) and not measured and cursor < len(outcomes)
            outcome = outcomes[cursor]
            cursor += 1
            half = 1 << width
            if op.arg == 'X':
                sign = -1 if outcome else 1
                state = [(state[i] + sign * state[i + half]) / sqrt(2)
                         for i in range(half)]
            else:
                assert op.arg == 'Z'
                state = state[half:] if outcome else state[:half]
            measured = True
        else:
            assert active is not None and not measured
            wires = []
            for key in op.qubits:
                assert key == active or (key[0] == 'data' and 0 <= key[1] < width)
                wires.append(width if key == active else key[1])
            state = primitive(state, op.kind, wires)
    assert active is None and cursor == len(outcomes)
    return state


def entangled_blocks():
    # Logical Bell pair of two [[4,2,2]] blocks. Each block has +XXXX and +ZZZZ.
    state = [0j] * 256
    for words in ((0, 15), (3, 12)):
        for low, high in product(words, repeat=2):
            state[low + 16 * high] = 1 / sqrt(8)
    return state


def five_state(negative):
    state = [1 + 0j] + [0j] * 31
    rows = ('XZZXI', 'IXZZX', 'XIXZZ', 'ZXIXZ')
    for j, row in enumerate(rows):
        acted = state
        for i, axis in enumerate(row):
            if axis != 'I':
                acted = primitive(acted, axis, [i])
        sign = -1 if negative and j == 0 else 1
        state = [(a + sign * b) / 2 for a, b in zip(state, acted)]
    scale = sqrt(norm2(state))
    assert scale > 0
    return [a / scale for a in state]


def cases():
    for rounds in (1, 3, 5):
        path = EXAMPLES / f'CompiledMaintenance/rounds_{rounds}.sysprog'
        source = parse_source(path)
        ops = expand(source)[0][17*rounds:34*rounds]
        yield path, source, ops, 8, entangled_blocks(), 2*rounds
    for name in ('five', 'five_negative', 'yy', 'yy_negative'):
        path = EXAMPLES / f'SignedExtraction/{name}.sysprog'
        source = parse_source(path)
        ops = expand(source)[0][:-1]
        if name.startswith('five'):
            state, width, count = five_state(name.endswith('negative')), 5, (
                8 if name.endswith('negative') else 4)
        else:
            state = ([1, 0, 0, 1] if name.endswith('negative') else [0, 1, 1, 0])
            state, width, count = [a / sqrt(2) for a in state], 2, (
                3 if name.endswith('negative') else 1)
        yield path, source, ops, width, state, count


def audit():
    observations = []
    for path, source, ops, width, initial, count in cases():
        resources = execute(source)
        expected = {'rounds_1': (19400, 9), 'rounds_3': (50200, 9),
                    'rounds_5': (81000, 9), 'five': (12340, 6),
                    'five_negative': (23360, 6), 'yy': (3950, 3),
                    'yy_negative': (10720, 3)}[path.stem]
        assert (resources['final_time_ns'], resources['peak_qubits']) == expected
        assert abs(norm2(initial) - 1) < 1e-12
        zero = branch(ops, width, initial, [False] * count)
        error = max(abs(a - b) for a, b in zip(zero, initial))
        # Exercise every syndrome position, plus the all-negative branch.
        patterns = [[i == j for i in range(count)] for j in range(count)]
        patterns += [[True] * count]
        impossible = max(norm2(branch(ops, width, initial, bits)) for bits in patterns)
        assert error < 1e-12 and impossible < 1e-24, (path, error, impossible)
        observations.append(dict(case=str(path.relative_to(EXAMPLES)),
            resources=resources, zero_branch_max_error=error,
            impossible_branch_max_weight=impossible, tested_branches=len(patterns) + 1))
    return observations


class MaintenanceQuantumTests(unittest.TestCase):
    def test_actual_gates_on_nonzero_code_states(self):
        self.assertEqual(len(audit()), 7)

    def test_lost_sign_changes_syndrome(self):
        case = next(c for c in cases() if c[0].stem == 'yy_negative')
        _, _, ops, width, initial, _ = case
        changed = [op for op in ops if op.kind != 'Z']
        self.assertLess(len(changed), len(ops))
        self.assertLess(norm2(branch(changed, width, initial, [False]*3)), 1e-24)
        self.assertAlmostEqual(norm2(branch(changed, width, initial, [True]*3)), 1)

    def test_out_of_codespace_is_not_silently_preserved(self):
        _, _, ops, width, _, count = next(cases())
        initial = [1 + 0j] + [0j] * 255  # Not fixed by XXXX on the idle block.
        self.assertAlmostEqual(norm2(branch(ops, width, initial, [False] * count)), 0.5)


if __name__ == '__main__':
    unittest.main()
