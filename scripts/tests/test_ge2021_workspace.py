"""Bounded coherent-channel checks of the OCaml-parsed GE lookup cells.

This is a component regression, not a paper-scale resource result or proof.
The reference acts on all complex amplitudes; measurements branch explicitly.
The circuit and feed-forward operations come from the authored .prog parser.
"""
from __future__ import annotations

import copy
import cmath
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(os.environ.get('GE_WORKSPACE_SOURCE',
              ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.prog'))
EXPORTER = ROOT / 'compiler/_build_three_paper_preflight/default/test/prog_channel_export.exe'
EPS = 1e-10


def evaluate(expr, env, arrays):
    if isinstance(expr, int):
        return expr
    op, *args = expr
    ev = lambda x: evaluate(x, env, arrays)
    if op == 'var':
        return env[args[0]]
    if op == 'arr':
        return arrays[args[0]][ev(args[1])]
    if op == 'iflt':
        return ev(args[2] if ev(args[0]) < ev(args[1]) else args[3])
    a, b = map(ev, args)
    if op == 'add': return a + b
    if op == 'sub': return max(0, a - b)
    if op == 'mul': return a * b
    if op == 'div': return a // b
    if op == 'pow': return a ** b
    if op == 'mod': return a % b
    raise ValueError(f'unsupported expression {op}')


def flatten(gadgets, name, values, arrays):
    """Elaborate just this bounded call; unsupported nodes fail closed."""
    out = []

    def run(node, env, guards=(), depth=0):
        if depth > 100:
            raise ValueError('unbounded call')
        op, *args = node
        ev = lambda x: evaluate(x, env, arrays)
        if op == 'skip': return
        if op in ('x', 'cx', 'ccx', 'h', 'measure'):
            out.append((op, tuple(map(ev, args)), guards))
        elif op == 'ctrl' and args[1][0] == 'rz' and ev(args[1][2]) == 0:
            out.append(('z', (ev(args[0]), ev(args[1][1])), guards))
        elif op == 'rz' and ev(args[1]) == 0:
            out.append(('z', (ev(args[0]),), guards))
        elif op == 'ctrl' and args[1][0] == 'rz':
            out.append(('phase', (ev(args[0]), ev(args[1][1]), ev(args[1][2])), guards))
        elif op == 'rz':
            out.append(('phase', (ev(args[0]), ev(args[1])), guards))
        elif op == 'seq':
            run(args[0], env, guards, depth)
            run(args[1], env, guards, depth)
        elif op in ('for', 'down'):
            var = args[0]
            indexes = (range(ev(args[1]), ev(args[2])) if op == 'for'
                       else reversed(range(ev(args[1]))))
            for i in indexes:
                run(args[-1], dict(env, **{var: i}), guards, depth)
        elif op == 'when':
            run(args[1], env, guards + (ev(args[0]),), depth)
        elif op == 'if':
            pred, left, right = args
            p, *pa = pred
            test = {'zero': lambda: ev(pa[0]) == 0,
                    'nonzero': lambda: ev(pa[0]) != 0,
                    'bit': lambda: (ev(pa[0]) >> ev(pa[1])) & 1}[p]()
            run(left if test else right, env, guards, depth)
        elif op == 'call':
            callee, actuals, mapping = args
            if mapping != ['gen', ['var', '#i']]:
                raise ValueError('component requires identity call maps')
            reverse = callee.startswith('!rev!')
            g = gadgets[callee[5:] if reverse else callee]
            if len(actuals) != len(g['params']):
                raise ValueError('call arity')
            bindings = dict(zip(g['params'], map(ev, actuals)))
            first = len(out)
            run(g['body'], env | bindings, guards, depth + 1)
            if reverse:
                segment = out[first:]
                if any(op not in ('x', 'cx', 'ccx', 'h', 'z') or guard for op, _, guard in segment):
                    raise ValueError('test interpreter only reverses unguarded self-inverse gates')
                out[first:] = reversed(segment)
        else:
            raise ValueError(f'unsupported circuit {op}')

    g = gadgets[name]
    run(g['body'], {'#recBase': 0} | values)
    return out


def channel(operations, initial, initial_records=None):
    branches = [(dict(initial), dict(initial_records or {}))]
    for op, wires, guards in operations:
        next_branches = []
        for state, records in branches:
            if not all(records[i] for i in guards):
                next_branches.append((state, records))
                continue
            if op == 'measure':
                q, rec = wires
                if rec in records:
                    raise ValueError('measurement record reused')
                for bit in (0, 1):
                    projected = {s: a for s, a in state.items() if (s >> q) & 1 == bit}
                    if projected:
                        next_branches.append((projected, records | {rec: bit}))
            elif op == 'z':
                next_branches.append(({s: (-a if all((s >> q) & 1 for q in wires) else a)
                                       for s, a in state.items()}, records))
            elif op == 'phase':
                *qubits, angle = wires
                if angle < 0 or len(set(qubits)) != len(qubits):
                    raise ValueError('invalid phase gate')
                phase = cmath.exp(-1j * math.pi / 2**angle)
                next_branches.append(({s: (a * phase if all((s >> q) & 1 for q in qubits) else a)
                                       for s, a in state.items()}, records))
            elif op == 'h':
                q, = wires
                new = {}
                for s, a in state.items():
                    zero = s & ~(1 << q)
                    new[zero] = new.get(zero, 0) + a / 2**0.5
                    one = zero | (1 << q)
                    new[one] = new.get(one, 0) + (-1 if s & (1 << q) else 1) * a / 2**0.5
                next_branches.append(({s: a for s, a in new.items() if abs(a) > 1e-14}, records))
            else:
                controls, target = wires[:-1], wires[-1]
                if len(set(wires)) != len(wires):
                    raise ValueError('aliased controlled gate')
                new = {(s ^ (1 << target) if all((s >> c) & 1 for c in controls) else s): a
                       for s, a in state.items()}
                next_branches.append((new, records))
        branches = next_branches
    return branches


def assert_channel(test, branches, expected):
    """Each outcome must return the same coherent vector up to a scalar."""
    pivot = next(iter(expected))
    total = 0.0
    for state, _ in branches:
        scalar = state.get(pivot, 0) / expected[pivot]
        test.assertGreater(abs(scalar), EPS)
        for s in state.keys() | expected.keys():
            test.assertLess(abs(state.get(s, 0) - scalar * expected.get(s, 0)), EPS)
        total += sum(abs(a)**2 for a in state.values())
    test.assertAlmostEqual(total, 1.0, places=9)


def phase_table(truth, width, output_bits):
    """Independent subset-parity definition, not the production fast transform."""
    low = 1 << (width // 2)
    high = 1 << (width - width // 2)
    result = {}
    for offset in range(0, len(truth), 1 << width):
        for bit in range(output_bits):
            for lo in range(low):
                word = 0
                for hi in range(high):
                    mask = lo + low * hi
                    coefficient = sum((truth[offset + a] >> bit) & 1
                                      for a in range(1 << width) if a & mask == a) % 2
                    word |= coefficient << hi
                result[offset * output_bits * low + bit * low + lo] = word
    return result


class WorkspaceChannel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory(prefix='ge-workspace-') as directory:
            output = Path(directory) / 'source.json'
            subprocess.run([str(EXPORTER), str(SOURCE), str(output)], cwd=ROOT, check=True)
            cls.gadgets = json.loads(output.read_text())['gadgets']

    def fixture(self, exponent_width=1):
        bits, wm = 2, 1
        width = exponent_width + wm
        stride = 2 * width + (1 << (width // 2)) + (1 << (width - width // 2))
        env = dict(wExp=exponent_width, wMul=wm, W=bits, bits=bits, gSep=bits,
                   pieceLen=bits, srcBase=0, tgtBase=5, addrZone=10,
                   eBase=10 + 2 * stride, eWin=0, m=0, k=0,
                   ctrl=10 + 2 * stride + exponent_width, tOff=0, cb=0)
        # Include a correlated spectator and nonuniform complex amplitudes.
        spectator = env['ctrl'] + 1
        states = []
        for x in range(4):
            for y in range(4):
                for e in range(1 << exponent_width):
                    s = x | (y << 5) | (e << env['eBase']) | (1 << env['ctrl'])
                    s |= ((x ^ y ^ e) & 1) << spectator
                    states.append(s)
        weights = {s: complex((i % 7) - 3, (i % 5) - 2) for i, s in enumerate(states)}
        weights = {s: a for s, a in weights.items() if a != 0}
        norm = sum(abs(a)**2 for a in weights.values())**0.5
        initial = {s: a / norm for s, a in weights.items()}
        size = 1 << width
        truth = [(a * a + 3 * (a >> 1) + block) % 4 for block in range(2) for a in range(size)]
        arrays = {'T': truth, 'Tbar': phase_table(truth, width, bits)}
        return env, stride, initial, arrays

    def ideal(self, state, env, arrays):
        out = {}
        for s, a in state.items():
            e = (s >> env['eBase']) & ((1 << env['wExp']) - 1)
            x = (s >> (env['srcBase'] + env['k'] * env['wMul'])) & ((1 << env['wMul']) - 1)
            old = (s >> env['tgtBase']) & 3
            new = (old + arrays['T'][env['tOff'] + e + (x << env['wExp'])]) % 4
            result = (s & ~(3 << env['tgtBase'])) | (new << env['tgtBase'])
            out[result] = a
        return out

    def operations(self, env, arrays, stride, reuse):
        operations = flatten(self.gadgets, 'gLaRwAtLoaded', env, arrays)
        if reuse:
            # Read-only preview of the proposed address repair. No artifact is
            # rewritten, and classical record identities are deliberately kept.
            lo = env['addrZone'] + env['k'] * stride
            hi = lo + stride
            def wire(q):
                return q - env['k'] * stride if lo <= q < hi else q
            operations = [(op, (wire(ws[0]), ws[1]) if op == 'measure'
                           else tuple(map(wire, ws)), guards) for op, ws, guards in operations]
        return operations

    def test_two_windows_all_outcomes_with_one_workspace(self):
        env, stride, state, arrays = self.fixture()
        ops = []
        expected = state
        for k in range(2):
            current = env | {'k': k, 'tOff': k * 4, 'cb': k * 5}
            ops.extend(self.operations(current, arrays, stride, True))
            expected = self.ideal(expected, current, arrays)
        branches = channel(ops, state)
        self.assertEqual(len(branches), 1024)
        assert_channel(self, branches, expected)

    def test_nonlinear_power_product_release_all_outcomes(self):
        env, stride, state, arrays = self.fixture(2)
        # Check each complete cell, retaining the preceding ideal coherent state.
        # This avoids constructing a million equivalent outcome histories.
        for k in range(2):
            current = env | {'k': k, 'tOff': k * 8, 'cb': k * 10}
            expected = self.ideal(state, current, arrays)
            branches = channel(self.operations(current, arrays, stride, True), state)
            self.assertEqual(len(branches), 1024)
            assert_channel(self, branches, expected)
            state = expected

    def test_unmodified_parsed_cell_channel(self):
        env, stride, state, arrays = self.fixture()
        current = env | {'k': 1, 'tOff': 4, 'cb': 5}
        assert_channel(self, channel(self.operations(current, arrays, stride, False), state),
                       self.ideal(state, current, arrays))

    @unittest.skipUnless(os.environ.get('GE_WORKSPACE_SOURCE'), 'requires staged shared-workspace source')
    def test_authored_repair_reuses_workspace_without_test_remapping(self):
        env, stride, state, arrays = self.fixture()
        ops = []
        expected = state
        for k in range(2):
            current = env | {'k': k, 'tOff': k * 4, 'cb': k * 5}
            cell = self.operations(current, arrays, stride, False)
            touched = {q for op, ws, _ in cell for q in (ws[:1] if op == 'measure' else ws)}
            self.assertTrue(touched.isdisjoint(range(env['addrZone'] + stride, env['eBase'])))
            ops.extend(cell)
            expected = self.ideal(expected, current, arrays)
        assert_channel(self, channel(ops, state), expected)

    @unittest.skipUnless(os.environ.get('GE_WORKSPACE_SOURCE'), 'requires staged shared-workspace source')
    def test_actual_paper_scale_cell_addresses(self):
        def calls(node):
            if node[0] == 'seq':
                return calls(node[1]) + calls(node[2])
            self.assertEqual(node[0], 'call')
            self.assertEqual(node[3], ['gen', ['var', '#i']])
            return [(node[1], node[2])]
        body = calls(self.gadgets['gLaRwAtLoaded']['body'])
        self.assertEqual([name for name, _ in body],
                         ['copyWindowTo', 'copyWindowTo', 'gLaRunwayAt',
                          'copyWindowTo', 'copyWindowTo'])
        # These are paper-scale address checks, not paper-scale state simulation.
        for k in (0, 1, 211, 423, 424):
            env = dict(wExp=5, wMul=5, W=2048, bits=2048, gSep=1024,
                       pieceLen=1062, srcBase=0, tgtBase=4250, addrZone=8500,
                       eBase=12681, eWin=605, m=605, k=k, ctrl=18741,
                       tOff=(1211 * 425 + k) * 1024, cb=k * 3123)
            actual = [list(evaluate(a, env, {}) for a in args) for _, args in body]
            self.assertEqual(actual[0], [5, env['eBase'], 605, 8500])
            self.assertEqual(actual[1], [5, 0, k, 8505])
            self.assertEqual(actual[2], [10, 2048, 2048, 1024, 1062,
                                        8500, 8510, 8520, 8552, 4250,
                                        env['ctrl'], env['tOff'], env['cb']])
            self.assertEqual(actual[3], actual[1])
            self.assertEqual(actual[4], actual[0])

    def test_missing_reset_is_detected(self):
        env, stride, state, arrays = self.fixture()
        ops = self.operations(env, arrays, stride, True)
        measured = {ws[0] for op, ws, _ in ops if op == 'measure'}
        bad = [(op, ws, guards) for op, ws, guards in ops
               if not (op == 'x' and guards and ws[0] in measured)]
        with self.assertRaises(AssertionError):
            assert_channel(self, channel(bad, state), self.ideal(state, env, arrays))

    def test_wrong_phase_correction_is_detected(self):
        env, stride, state, arrays = self.fixture()
        bad = copy.deepcopy(arrays)
        bad['Tbar'][1] ^= 2
        with self.assertRaises(AssertionError):
            assert_channel(self, channel(self.operations(env, bad, stride, True), state),
                           self.ideal(state, env, arrays))

    def test_record_reuse_is_rejected(self):
        env, stride, state, arrays = self.fixture()
        ops = self.operations(env, arrays, stride, True)
        second = env | {'k': 1, 'tOff': 4}
        with self.assertRaisesRegex(ValueError, 'record reused'):
            channel(ops + self.operations(second, arrays, stride, True), state)


if __name__ == '__main__':
    unittest.main()
