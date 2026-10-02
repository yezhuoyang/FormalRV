"""Independent channel/basis tests of paper-derived padded/runway components."""
import json
import math
import subprocess
import tempfile
import unittest
from pathlib import Path

from scripts.tests.test_ge2021_workspace import EXPORTER, flatten, channel, assert_channel
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_padded_arithmetic import STAGED, stage


class PaddedArithmetic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stage()
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'parsed.json'
            subprocess.run([str(EXPORTER), str(STAGED / 'GE2021.prog'), str(output)], check=True)
            cls.gadgets = json.loads(output.read_text(encoding='utf-8'))['gadgets']

    def test_padded_cosets_and_entangled_runway_encoding(self):
        for bits, cm, modulus in [(4, 1, 9), (4, 1, 15), (6, 2, 35), (6, 2, 63)]:
            sep, piece = bits // 2, bits // 2 + cm
            for offset in (0, 1, modulus - 1):
                env = dict(bits=bits, cm=cm, N=modulus, Ninv=pow(modulus, -1, 1 << (bits+cm)),
                    k=offset, gSep=sep, pieceLen=piece, regBase=0,
                    accBase=2*piece+7, addBase=2*piece+7+bits+cm+7)
                spectator = env['addBase'] + bits + cm + 4
                initial = {0: 1/math.sqrt(3), 1 << spectator: 1j*math.sqrt(2/3)}
                expected = {}
                for outside, amplitude in initial.items():
                    for j in range(1 << cm):
                        value = offset + j*modulus
                        self.assertLess(value, 1 << (bits+cm))
                        for runway in range(1 << cm):
                            low = value % (1 << sep) + (runway << sep)
                            high = ((value >> sep) - runway) % (1 << piece)
                            expected[outside | low | (high << piece)] = amplitude / (1 << cm)
                ops = flatten(self.gadgets, 'gePreparePaddedTwoPieces', env, {})
                assert_channel(self, channel(ops, initial), expected)

    def test_old_unpadded_preparation_fails_the_coset_oracle(self):
        env = dict(bits=4, cm=1, N=15, Ninv=15, k=1, regBase=0, accBase=12, addBase=24)
        ops = flatten(self.gadgets, 'cosetPrepFromZero', env, {})
        actual = channel(ops, {0: 1})[0][0]
        # The desired second term is |16>, but the old four-bit preparation wraps to |0>.
        self.assertNotIn(16, actual)
        self.assertGreater(abs(actual[0]), 0.7)

    def test_fold_is_the_paper_short_add_and_preserves_spectator(self):
        for sep, cm in [(2, 1), (2, 2), (3, 2)]:
            piece = sep + cm
            env = dict(gSep=sep, cm=cm, pieceLen=piece, srcBase=0)
            ops = flatten(self.gadgets, 'geFoldRunway', env, {})
            spectator = 2*piece+cm+4
            initial, expected = {}, {}
            for low in range(1 << piece):
                for high in range(1 << piece):
                    outside = ((low ^ high) & 1) << spectator
                    key = low | (high << piece) | outside
                    amplitude = complex(1+(low % 3), (high % 5)-2)
                    initial[key] = amplitude
                    small_sum = (high % (1 << cm)) + (low >> sep)
                    high_new = (high >> cm << cm) + small_sum % (1 << cm)
                    carry = small_sum >> cm
                    target = low | (high_new << piece) | (carry << (2*piece)) | outside
                    expected[target] = amplitude
                    self.assertEqual(low % (1 << sep) + (high_new << sep) + (carry << (sep+cm)),
                                     low + (high << sep))
            norm = sum(abs(a)**2 for a in initial.values())**0.5
            initial = {s:a/norm for s,a in initial.items()}
            expected = {s:a/norm for s,a in expected.items()}
            assert_channel(self, channel(ops, initial), expected)
            assert_channel(self, channel(list(reversed(ops)), expected), initial)

    def test_every_folded_window_and_final_padding(self):
        sep, cm = 2, 1
        piece, wm, addr = sep+cm, 2, 16
        for low in range(1 << piece):
            for high in range(1 << piece):
                for carry in range(2):
                    state = low | high << piece | carry << (2*piece)
                    folded = (low % (1 << sep)) | (high << sep) | (carry << (sep+piece))
                    for k in range(4):
                        env = dict(gSep=sep, cm=cm, pieceLen=piece, srcBase=0,
                                   wMul=wm, k=k, addrBase=addr)
                        ops = flatten(self.gadgets, 'geCopyFoldedWindow', env, {})
                        expected = state | (((folded >> (k*wm)) % (1 << wm)) << addr)
                        actual = channel(ops, {state:1})[0][0]
                        self.assertEqual(actual, {expected:1})
                        self.assertEqual(channel(ops, actual)[0][0], {state:1})

    def test_paper_scale_copy_addresses_cover_only_2087_live_bits(self):
        sources, targets = [], []
        for k in range(418):
            env = dict(gSep=1024, cm=38, pieceLen=1062, srcBase=0,
                       wMul=5, k=k, addrBase=5000)
            ops = flatten(self.gadgets, 'geCopyFoldedWindow', env, {})
            self.assertTrue(all(op == 'cx' and not guard for op, _, guard in ops))
            sources += [wire[0] for _, wire, _ in ops]
            targets += [k*5 + wire[1]-5000 for _, wire, _ in ops]
        self.assertEqual(sources, list(range(1024)) + list(range(1062, 2124)) + [2124])
        self.assertEqual(targets, list(range(2087)))
        self.assertEqual(len(set(sources)), 2087)

    def test_missing_runway_subtraction_is_detected(self):
        # |0> with an unentangled |+> runway is not the paper's encoding.
        naive = {0: 1/math.sqrt(2), 4: 1/math.sqrt(2)}
        proper = {0: 1/math.sqrt(2), 4 | (7 << 3): 1/math.sqrt(2)}
        with self.assertRaises(AssertionError):
            assert_channel(self, [(naive,{})], proper)


if __name__ == '__main__':
    unittest.main()
