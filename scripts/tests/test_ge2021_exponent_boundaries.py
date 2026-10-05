"""Executable exponent/Fourier regressions; no paper-scale admission or Lean proof."""
from __future__ import annotations

import cmath
from dataclasses import replace
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts.generators.ge2021_tables import (Parameters, ORDERS, multiplier, reverse_bits,
    build_truth, build_phase, verify_tables, check_exponent_product, self_test)
from scripts.tests.test_ge2021_workspace import ROOT, EXPORTER, flatten, channel, evaluate
from scripts.tests.qparamspec_component_expr import Definitions
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_exponent_boundaries import STAGED, stage


def expected_fourier(state, n_a, n_e, offset=0):
    """Direct tensor-product DFT, independent of the ladder circuit."""
    out = {}
    band = ((1 << n_e) - 1) << offset
    for initial, amplitude in state.items():
        word = (initial & band) >> offset
        first = reverse_bits(word % (1 << n_a), n_a)
        second = reverse_bits(word >> n_a, n_e - n_a)
        for final in range(1 << n_e):
            a, b = final % (1 << n_a), final >> n_a
            phase = cmath.exp(-2j * math.pi * (first * a / 2**n_a
                                              + second * b / 2**(n_e - n_a)))
            key = (initial & ~band) | (final << offset)
            out[key] = out.get(key, 0j) + amplitude * phase / 2**(n_e / 2)
    return out


def distance(left, right):
    return max(abs(left.get(k, 0) - right.get(k, 0)) for k in left.keys() | right.keys())


def top_calls(body, env):
    """The entry body consists of sequential calls and X; do not inline arithmetic."""
    op, *args = body
    if op == 'seq':
        return top_calls(args[0], env) + top_calls(args[1], env)
    if op == 'skip' or op == 'x':
        return []
    if op == 'call':
        return [(args[0], [evaluate(a, env, {}) for a in args[1]])]
    raise ValueError('Unexpected entry node: ' + op)


class ExponentBoundaries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stage()
        cls.sources = {}
        with tempfile.TemporaryDirectory() as folder:
            for name, source in [('candidate', STAGED / 'GE2021.prog'),
                                 ('canonical', ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.prog')]:
                output = Path(folder) / (name + '.json')
                subprocess.run([str(EXPORTER), str(source), str(output)], check=True,
                               capture_output=True, timeout=30)
                cls.sources[name] = json.loads(output.read_text(encoding='utf-8'))

    def test_exact_fourier_columns_crossing_and_partial_windows(self):
        for n_a, n_e in [(1, 2), (2, 3), (3, 5), (3, 6), (4, 7)]:
            ops = flatten(self.sources['candidate']['gadgets'], 'gIdealIQFT',
                          dict(expWire=0, nA=n_a, nE=n_e), {})
            for word in range(1 << n_e):
                actual = channel(ops, {word: 1})
                self.assertEqual(len(actual), 1)
                self.assertLess(distance(actual[0][0], expected_fourier({word: 1}, n_a, n_e)), 1e-12)

    def test_complex_coherence_and_padding_spectator(self):
        # Include a correlated spectator in the would-be padding position.
        # IQFT must preserve it even if nonzero, not just on all-zero inputs.
        initial = {3 << 2: 1 / math.sqrt(3),
                   (17 << 2) | (1 << 7): 1j * math.sqrt(2 / 3)}
        ops = flatten(self.sources['candidate']['gadgets'], 'gIdealIQFT',
                      dict(expWire=2, nA=3, nE=5), {})
        self.assertLess(distance(channel(ops, initial)[0][0], expected_fourier(initial, 3, 5, 2)), 1e-12)

    def test_old_crossing_window_circuit_fails_independent_fourier(self):
        ops = flatten(self.sources['canonical']['gadgets'], 'gIdealIQFT',
                      dict(wExp=2, expWire=0, numMults=3, nA=3), {})
        self.assertGreater(distance(channel(ops, {8: 1})[0][0], expected_fourier({8: 1}, 3, 6)), 0.1)

    def test_wrong_rotation_sign_is_detected(self):
        ops = flatten(self.sources['candidate']['gadgets'], 'gIdealIQFT',
                      dict(expWire=0, nA=3, nE=5), {})
        actual = channel(ops, {5: 1})[0][0]
        self.assertGreater(distance({k: v.conjugate() for k, v in actual.items()},
                                    expected_fourier({5: 1}, 3, 5)), 0.1)

    def test_paper_entry_calls_use_exact_3029_bits(self):
        # N/Ninv below are inert placeholders for collecting call arguments.
        # Arithmetic bodies and entry admission are not executed by this test.
        env = dict(bits=2048, cm=38, N=3, Ninv=1, pBase=0, wBase=4250,
                   accBase=8584, addBase=10632, wExp=5, wMul=5, W=2048,
                   gSep=1024, pieceLen=1062, addrZone=8500, expWire=12681,
                   recBase=15711, numMults=606, numWin=0, numWinMul=425,
                   tSize=1024, ctrl=18741, nA=2026, ehL=1003, recSlots=0)
        program = self.sources['candidate']['programs']['ge2021Ideal']
        calls = dict(top_calls(program['body'], env))
        self.assertEqual(calls['hadamards'], [12681, 3029])
        self.assertEqual(calls['gIdealIQFT'], [12681, 2026, 3029])
        measure = calls['gExpAllMeasure']
        self.assertEqual(measure[:4], [1, 12681, 15711, 3029])
        self.assertEqual(calls['readout'][-1], measure[-1] + 3029)
        formals = self.sources['candidate']['gadgets']['gModExpIdealLoaded']['params']
        self.assertEqual(dict(zip(formals, calls['gModExpIdealLoaded']))['numMults'], 606)

    def test_paper_boundary_ladders_have_no_cross_register_edges(self):
        # Parse the actual bit-gadget calls; avoid expanding millions of gates.
        body = self.sources['candidate']['gadgets']['gIdealIQFT']['body']
        self.assertEqual(body[0:3], ['for', 'm', 0])
        self.assertEqual(evaluate(body[3], {'nE': 3029}, {}), 3029)
        self.assertEqual(body[4][0:2], ['call', 'gIdealIQFTRead'])
        for m in (0, 2024, 2025, 2026, 2029, 3028):
            values = [evaluate(arg, dict(m=m, expWire=0, nA=2026), {}) for arg in body[4][2]]
            self.assertEqual(values, [1, 0, m, 2026])
            ops = flatten(self.sources['candidate']['gadgets'], 'gIdealIQFTRead',
                          dict(wExp=1, expWire=0, m=m, nA=2026), {})
            expected_start = 0 if m < 2026 else 2026
            self.assertEqual(ops[-1], ('h', (m,), ()))
            self.assertEqual([w[0] for op, w, _ in ops if op == 'phase'], list(range(expected_start, m)))
            self.assertTrue(all(w[-1] == m - w[0] for op, w, _ in ops if op == 'phase'))

    def test_mixed_and_partial_table_products_all_assignments(self):
        for order in ORDERS:
            for w_exp, n_a, n_e in [(2, 3, 5), (3, 4, 7), (5, 2, 3), (2, 4, 6)]:
                p = Parameters(35, 2, 18, 6, w_exp, 1, 6, 6, 6,
                               n_a, (n_e + w_exp - 1) // w_exp, order, n_e)
                truth = build_truth(p)
                self.assertEqual(check_exponent_product(p, truth), 1 << (p.num_mults * w_exp))
                for m in range(p.num_mults):
                    for e in range(1 << w_exp):
                        self.assertEqual(multiplier(p, m, e) * multiplier(p, m, e, True) % p.modulus, 1)
                if w_exp <= 2:
                    verify_tables(p, truth, build_phase(p, truth))

    def test_aligned_tables_keep_previous_values(self):
        for order in ORDERS:
            p = Parameters(35, 2, 18, 6, 2, 1, 6, 6, 6, 4, 3, order)
            for m in range(p.num_mults):
                for e in range(1 << p.w_exp):
                    for inverse in (False, True):
                        first = m * p.w_exp < p.n_a
                        width = p.n_a if first else p.n_e - p.n_a
                        relative = m * p.w_exp - (0 if first else p.n_a)
                        digit = e
                        if order == 'reversed-within-register':
                            digit = reverse_bits(e, p.w_exp)
                            relative = width - p.w_exp - relative
                        base = p.base_inverse if inverse else p.base
                        if not first:
                            base = pow(p.base if inverse else p.base_inverse, p.modulus + 1, p.modulus)
                        self.assertEqual(multiplier(p, m, e, inverse), pow(base, digit << relative, p.modulus))

    def test_paper_bit_weights_and_padding(self):
        # Paper-scale exponent geometry; the small modulus is a component oracle.
        p = Parameters(35, 2, 18, 2048, 5, 5, 2048, 1024, 1062, 2026, 606,
                       exponent_bits=3029)
        p.validate()
        for e in range(32):
            first = e & 1
            second = reverse_bits(e >> 1, 4) << 999
            self.assertEqual(multiplier(p, 405, e), pow(2, first, 35) * pow(18, 36 * second, 35) % 35)
            self.assertEqual(multiplier(p, 605, e), multiplier(p, 605, e ^ 16))
        self.assertEqual((p.num_mults, p.n_e, p.num_mults * p.w_exp - p.n_e), (606, 3029, 1))

    def test_authored_table_definitions_match_independent_products(self):
        definitions = Definitions((STAGED / 'GE2021.shared.prog').read_text(encoding='utf-8'),
            {'bit', 'ceilDiv', 'pieceCount', 'geExpWord', 'geFactor', 'geSourceWindow', 'geTableValue'})
        p = Parameters(35, 2, 18, 6, 2, 1, 6, 6, 6, 3, 3, exponent_bits=5)
        truth = build_truth(p)
        index = 0
        for m in range(p.num_mults):
            for inv in range(2):
                for k in range(p.num_win_mul):
                    for a in range(p.table_size):
                        actual = definitions.call('geTableValue', p.bits, p.modulus, p.base,
                            p.base_inverse, p.w_exp, p.w_mul, p.g_sep, p.piece_len,
                            p.n_a, p.n_e, m, inv, k, a)
                        self.assertEqual(actual, truth[index])
                        index += 1
        for e in range(32):
            self.assertEqual(definitions.call('geExpWord', 5, 0, 2026, 405, e), e & 1)
            self.assertEqual(definitions.call('geExpWord', 5, 2026, 1003, 405, e),
                             reverse_bits(e >> 1, 4) << 999)
            self.assertEqual(definitions.call('geExpWord', 5, 2026, 1003, 605, e),
                             reverse_bits(e & 15, 4))

    def test_invalid_lengths_and_digits_are_rejected(self):
        p = Parameters(35, 2, 18, 6, 2, 1, 6, 6, 6, 3, 3, exponent_bits=5)
        for bad in (3, 4, 7, 0, -1):
            with self.assertRaises(ValueError):
                replace(p, exponent_bits=bad).validate()
        for m, e in [(-1, 0), (3, 0), (0, -1), (0, 4)]:
            with self.assertRaises(ValueError):
                multiplier(p, m, e)

    def test_existing_table_self_checks(self):
        self.assertEqual(self_test()['runway_and_partial_window_checks'], 'passed')

    def test_public_table_cli_partial_length_and_legacy_default(self):
        with tempfile.TemporaryDirectory() as folder:
            for extra in ([], ['--exponent-bits', '5']):
                output = Path(folder) / 'tables.json'
                command = [sys.executable, str(ROOT / 'scripts/generators/ge2021_tables.py'), 'build',
                    '--modulus', '35', '--base', '2', '--base-inverse', '18', '--bits', '6',
                    '--w-exp', '2', '--w-mul', '1', '--word-bits', '6', '--g-sep', '6',
                    '--piece-len', '6', '--n-a', '3', '--num-mults', '3', '--output', str(output)] + extra
                subprocess.run(command, check=True, capture_output=True, timeout=30)
                result = json.loads(output.read_text())
                self.assertEqual(result['parameters']['exponent_bits'], 5 if extra else None)
                self.assertEqual(result['checks']['truth_words'], 288)


if __name__ == '__main__':
    unittest.main()
