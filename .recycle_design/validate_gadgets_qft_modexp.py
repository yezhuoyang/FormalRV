#!/usr/bin/env python3
"""
validate_gadgets_qft_modexp.py
==============================
TASK E -- NUMERICAL CONFIDENCE for six GE2021 ideal-QFT gadgets, tested on the SHIPPED,
INSTANTIATED objects exported out of Lean, not on a Python transcription of them.

  QFT stages    gIdealIQFTRead, gIdealIQFT
  MODEXP chain  gModExpIdealLoaded -> gMultiplicationRwLoaded -> gMultiplyAddRwLoaded
                                   -> gLaRwAtLoaded

HOW THE SUBJECT GETS HERE (regeneration recipe, verbatim)
---------------------------------------------------------
Every instruction list below was produced by `mcp__lean-lsp__lean_run_code` with a
STRUCTURE-PRESERVING serializer over `Circ.instantiate GE2021IdealQFT.idealEnv aenv fuel env c`.
`GidneyWeld.flatC`'s flat `Instr` list could NOT be used as-is: its `cifOn`/`ctrlOn` markers have
no closing bracket, so the SCOPE of a `cif`/`ctrl` body is not recoverable from it.  The serializer
emits S-expressions instead -- `(CIF c ...)`, `(CTRL c ...)` -- and is checked against the three
`flatC` outputs the parent confirmed (see Q0).

    private partial def ser (aenv : ArrEnv) (env : VarEnv) (off : Nat) : Circ -> String
      | .skip => "" | .X q => s!"(X {off + q.eval env aenv})" | ...
      | .cif c b  => s!"(CIF {off + c.eval env aenv} {ser aenv env off b})"
      | .ctrl q b => s!"(CTRL {off + q.eval env aenv} {ser aenv env off b})"
      | .embed o b => ser aenv env (off + o.eval env aenv) b
      | .forRange vv lo hi b | .forRangeH vv lo hi b => <unrolled at env>
    private def emitS (aenv env fuel c) := ser aenv env 0 (Circ.instantiate idealEnv aenv fuel env c)

and the array environment was overridden per run by PREPENDING to `GidneyPrograms.arrs`
(`GExpr.eval`'s `.idx` arm is `aenv.find?`, first match wins -- `GateLang.lean:65-68`):

    mkArr T := ("T", T) :: ("Tbar", GidneyPrograms.tbarGE T 1 2) :: GidneyPrograms.arrs

  tSrc          the SHIPPED binding, `GidneyPrograms.lean:1431/1476`
  ehTableGE     `EHTable.shippedEHTable` = ehTableGE 2 8 8 2 (fun _ => 2) 1 3 6 32 2 15
  ehPerturbed   ehTableGE with T[7]  += 1   (a cell unreachable FROM A CLEAN RUNWAY, but REACHABLE
                                             once the piece-0 carry-in is set -- see NCM-3 / M4b)
  ehPerturbReach ehTableGE with T[36] += 1  (a cell reachable from a clean runway -- see NCM-2)
  tSliceConst   T[a] = tSrc(a % 32): identical on every table slice (attribution control NCM-4)
  tProg32/64    an ORACLE table built to the PROGRAM's own address convention (see M7)

The var environment is `GE2021Paper.fullEnvG`'s values: wExp=2 wMul=1 W=5 bits=6 gSep=3
pieceLen=4 pBase=0 wBase=20 addrZone=40 expWire=400 ctrl=900 numWin=2 tSize=32 numMults=3 nA=4.

THE SIMULATOR IS EXACT ON COMPUTATIONAL-BASIS INPUTS
----------------------------------------------------
The modexp chain contains H only in three places, and in all of them the H is the opening half of
an X-BASIS MEASUREMENT (`H q ; measure q q`): Gidney's AND-uncompute in `unaryQROMSegCoh`, the
measured unlookup in `ge2021Unlookup`, and `powerProductRelease`.  On a basis state |v> that gives
outcome s with amplitude (-1)^(s*v)/sqrt2 and leaves |s> on the wire -- so the state stays a SINGLE
basis state times a tracked phase, and the simulation is exact (normalisation dropped, phase kept
as an exact Fraction in units of pi).

  !! ONE PEEPHOLE IS LOAD-BEARING (NCM-6).  `unaryQROMSegCoh`'s correction is written as the
  framework's own definition of CZ, `H a ; CX c a ; H a` (`GidneyPrograms.lean:276-278`), with NO
  measurement between the two H's.  Reading those H's as measurements gives the WRONG circuit.
  `peephole()` rewrites that sandwich to CZ first, and `check_h_discipline()` then REFUSES to
  simulate any block containing a surviving H that is not immediately followed by `MEAS q q`.
  That refusal fires on the FULL program (16 coherent H: stage-2 `hadamards` and the IQFT), which
  is therefore NOT simulated here and NOT claimed.

WHAT THIS SCRIPT DOES NOT DO
----------------------------
  * It does not simulate `ge2021IdealQFTFullShor` end to end (coherent H -- see above).
  * The phase it tracks is exact for basis inputs; it does NOT compute amplitudes, so it decides
    "is the map a phase-decorated permutation, and is the phase input-independent" and nothing
    finer.
  * It says nothing about `cosetPrepFromZero`, `gLaRunwayAt` or the other 27 gadgets.

No dependencies beyond numpy.
"""

import base64
import hashlib
import random
import sys
import zlib
from collections import defaultdict
from fractions import Fraction

import numpy as np

TOL = 1e-10
FAIL, FIRED, NOTE = [], [], []


def chk(t, c, m, x=""):
    if not c:
        FAIL.append(t)
    print(f"  [{'PASS' if c else 'FAIL'}] {t:<8} {m}" + (f"   {x}" if x else ""))
    return c


def control(t, fires, m, x=""):
    if fires:
        FIRED.append(t)
        print(f"  [PASS] {t:<8} NEG CTRL FIRED: {m}" + (f"   {x}" if x else ""))
    else:
        FAIL.append(t)
        print(f"  [FAIL] {t:<8} NEG CTRL DID NOT FIRE: {m}" + (f"   {x}" if x else ""))
    return fires


def hdr(s):
    print("\n" + "=" * 92 + f"\n{s}\n" + "=" * 92)


def note(s):
    NOTE.append(s)
    print(f"  [MEAS] {s}")


# ============================================================ S-expression parser
def tokenize(s):
    return s.replace("(", " ( ").replace(")", " ) ").split()


def parse(tokens, i=0):
    out = []
    while i < len(tokens) and tokens[i] != ")":
        assert tokens[i] == "(", tokens[i:i + 5]
        i += 1
        head = tokens[i]; i += 1
        if head in ("CIF", "CTRL"):
            c = int(tokens[i]); i += 1
            body, i = parse(tokens, i)
            assert tokens[i] == ")"; i += 1
            out.append((head, c, body))
        else:
            arity = {"X": 1, "CX": 2, "CCX": 3, "H": 1, "RZ": 2, "MEAS": 2}[head]
            args = [int(tokens[i + j]) for j in range(arity)]
            i += arity
            assert tokens[i] == ")"; i += 1
            out.append(tuple([head] + args))
    return out, i


def peephole(prog):
    """`H q ; CX c q ; H q`  ==  CZ c q  (a COHERENT conjugation, not a measurement)."""
    out, i = [], 0
    while i < len(prog):
        n = prog[i]
        if (n[0] == "H" and i + 2 < len(prog)
                and prog[i + 1][0] == "CX" and prog[i + 1][2] == n[1]
                and prog[i + 2] == ("H", n[1])):
            out.append(("CZ", prog[i + 1][1], n[1])); i += 3; continue
        out.append((n[0], n[1], peephole(n[2])) if n[0] in ("CIF", "CTRL") else n)
        i += 1
    return out


def check_h_discipline(prog, bad=None):
    """Every surviving H must be `H q ; MEAS q q` -- otherwise the basis simulation is invalid."""
    bad = [] if bad is None else bad
    for i, n in enumerate(prog):
        if n[0] == "H":
            if not (i + 1 < len(prog) and prog[i + 1] == ("MEAS", n[1], n[1])):
                bad.append(n)
        elif n[0] in ("CIF", "CTRL"):
            check_h_discipline(n[2], bad)
    return bad


def gate_count(prog):
    return sum(1 + (gate_count(n[2]) if n[0] in ("CIF", "CTRL") else 0) for n in prog)


def touched(prog, acc=None):
    acc = set() if acc is None else acc
    for n in prog:
        if n[0] in ("CIF", "CTRL"):
            acc.add(n[1]); touched(n[2], acc)
        elif n[0] == "RZ":
            acc.add(n[1])          # n[2] is the ANGLE INDEX, not a wire
        elif n[0] in ("MEAS", "CX", "CZ"):
            acc.update(n[1:3])
        elif n[0] == "CCX":
            acc.update(n[1:4])
        else:                      # X, H
            acc.add(n[1])
    return acc


def load_blocks(text, ph=True):
    out, lines = {}, text.split("\n")
    for j in range(0, len(lines) - 1, 2):
        k = lines[j].strip()
        if not k:
            continue
        p = parse(tokenize(lines[j + 1]))[0]
        out[k] = peephole(p) if ph else p
    return out


# ==================================================================== simulator
class Sim:
    def __init__(self, rng, ctrlwire=900):
        self.st = defaultdict(int)
        self.ph = Fraction(0)
        self.rng = rng
        self.coins = []
        self.reads = []
        self.ctrlwire = ctrlwire

    def run(self, prog, under_ctrl=False):
        for n in prog:
            h = n[0]
            if h == "CCX":
                # QROM entry: `CCX ctrl addr[d-1] anc[d-1]` with anc = addr + 3 at this layout
                if n[1] == self.ctrlwire and n[3] == n[2] + 3:
                    ab = n[2] - 2
                    self.reads.append(self.st[ab] + 2 * self.st[ab + 1] + 4 * self.st[ab + 2])
                self.st[n[3]] ^= self.st[n[1]] & self.st[n[2]]
            elif h == "X":
                self.st[n[1]] ^= 1
            elif h == "CX":
                self.st[n[2]] ^= self.st[n[1]]
            elif h == "CZ":
                self.ph += self.st[n[1]] & self.st[n[2]]
            elif h == "H":
                v = self.st[n[1]]
                s = self.rng.randint(0, 1)
                self.st[n[1]] = s
                self.coins.append(s)
                self.ph += v * s
            elif h == "RZ":
                if self.st[n[1]]:
                    self.ph -= Fraction(1, 2 ** n[2])
            elif h == "MEAS":
                pass
            elif h == "CIF":
                if self.st[n[1]]:
                    self.run(n[2], under_ctrl)
            elif h == "CTRL":
                if self.st[n[1]]:
                    self.run(n[2], True)
        d = self.ph.denominator
        self.ph = Fraction(self.ph.numerator % (2 * d), d)
        return self


# ------------------------------------------------- the shipped register layout
PB, WB, N_MOD, G_BASE = 0, 20, 15, 2
GSEP, PIECELEN, NPIECE, BITS, WEXP, WMUL, NUMWIN, NUMMULTS, TSIZE, WWORD = \
    3, 4, 2, 6, 2, 1, 2, 3, 32, 5
PSTRIDE = 2 * PIECELEN + 1          # 9


def val_wires(base):
    """Cuccaro `b` wires: value bit j of runway piece p is at base + 9p + 2j + 1."""
    return [[base + p * PSTRIDE + 2 * k + 1 for k in range(PIECELEN)] for p in range(NPIECE)]


def add_wires(base):
    return [[base + p * PSTRIDE + 2 * k + 2 for k in range(PIECELEN)] for p in range(NPIECE)]


def carry_wires(base):
    return [base + p * PSTRIDE for p in range(NPIECE)]


def read_runway(st, base):
    return sum((sum(st[w] << k for k, w in enumerate(ws))) << (GSEP * p)
               for p, ws in enumerate(val_wires(base)))


def write_runway(st, base, value):
    for p, ws in enumerate(val_wires(base)):
        v = (value >> (GSEP * p)) & ((1 << GSEP) - 1)
        for k, w in enumerate(ws):
            st[w] = (v >> k) & 1


def run_chain(prog, exp, pval, wval=0, seed=7, srcbit=None, ctrl=1):
    s = Sim(random.Random(seed))
    s.st[900] = ctrl
    for i in range(6):
        s.st[400 + i] = (exp >> i) & 1
    write_runway(s.st, PB, pval)
    write_runway(s.st, WB, wval)
    if srcbit is not None:
        s.st[0] = srcbit
    s.run(prog)
    dirty = sorted(w for w, b in s.st.items() if b and not (
        0 <= w < 18 or 20 <= w < 38 or 400 <= w < 406 or w == 900))
    return read_runway(s.st, PB), read_runway(s.st, WB), s.ph, dirty, s


# ====================================================== the reference IQFT model
def wire_bit(x, n, q):
    return (x >> (n - 1 - q)) & 1


def mat_H(n, q):
    M = np.zeros((2 ** n, 2 ** n), dtype=complex)
    s = 1 / np.sqrt(2)
    for x in range(2 ** n):
        b = wire_bit(x, n, q)
        M[x & ~(1 << (n - 1 - q)), x] += s
        M[x | (1 << (n - 1 - q)), x] += s * (-1 if b else 1)
    return M


def mat_cphase(n, c, t, k):
    d = np.ones(2 ** n, dtype=complex)
    ph = np.exp(-1j * np.pi / 2.0 ** k)
    for x in range(2 ** n):
        if wire_bit(x, n, c) and wire_bit(x, n, t):
            d[x] = ph
    return np.diag(d)


def build_unitary(prog, n, angle_offset=0, drop_h=False):
    """The unitary of an EXPORTED ladder.  Earlier instruction applied FIRST (leftmost factor last)."""
    M = np.eye(2 ** n, dtype=complex)
    for node in prog:
        if node[0] == "H":
            if not drop_h:
                M = mat_H(n, node[1]) @ M
        elif node[0] == "CTRL":
            assert len(node[2]) == 1 and node[2][0][0] == "RZ", node
            M = mat_cphase(n, node[1], node[2][0][1], node[2][0][2] + angle_offset) @ M
        else:
            raise AssertionError("unexpected node in an IQFT export: " + str(node))
    return M


def perm(n, wp):
    M = np.zeros((2 ** n, 2 ** n), dtype=complex)
    for x in range(2 ** n):
        y = 0
        for q in range(n):
            if wire_bit(x, n, wp[q]):
                y |= 1 << (n - 1 - q)
        M[y, x] = 1
    return M


def iqft_cf(n):
    """CLOSED FORM, built from the DFT and never from the gates under test:
       IQFT[y,x] = exp(-2 pi i x y / 2^n) / sqrt(2^n)."""
    j = np.arange(2 ** n)
    return np.exp(-2j * np.pi * np.outer(j, j) / 2 ** n) / np.sqrt(2 ** n)


def br_blocked(a, b):
    return [a - 1 - i for i in range(a)] + [a + (b - 1 - j) for j in range(b)]


def repo_IQFT(n):
    """The repo's GATE-LEVEL inverse QFT, transcribed from IQFTDefinitions.lean:89-118:
       `real_QFTinv_layer n = seq (bit_reversal_swaps n) (countdown n)` -- BR FIRST, then targets
       DESCENDING, each with controls ABOVE it at angle index (j - target).  Used ONLY to justify
       substituting the closed-form DFT for `IQFT` inside `twoRegQFT` (check Q2b)."""
    M = np.eye(2 ** n, dtype=complex)
    for t in range(n - 1, -1, -1):
        L = np.eye(2 ** n, dtype=complex)
        for j in range(t + 1, n):
            L = mat_cphase(n, j, t, j - t) @ L
        M = (mat_H(n, t) @ L) @ M
    return M @ perm(n, [n - 1 - i for i in range(n)])


def rebuild_ladder(wExp, numMults, nA, cross_blocks=False, angle_offset=0):
    """Re-emit `gIdealIQFT`'s ladder in Python.  Used ONLY to build negative controls, by
       perturbing exactly one knob; Q2 itself is checked against the Lean EXPORT."""
    prog = []
    for m in range(numMults):
        lo = 0 if cross_blocks else (m * wExp // nA) * nA
        for i in range(wExp):
            g = m * wExp + i
            for t in range(lo, g):
                prog.append(("CTRL", t, [("RZ", g, (g - t) + angle_offset)]))
            prog.append(("H", g))
    return prog


ARCHIVE = (
    "eNrtnV2P3Dayhu/nVwjwTQz0hfgh9fSFL3wSZ2cBB+sTe3GMc2dnByeLJJtg7Pz/Q4qkxJYoqTvTYnerHxjJqCmKooolVb0v"
    "i8UXL178/b+//3Bn/1fIQhX67puHonxZfPPthx/fFmXxzY//W4hCvDQlD+bPXrks5MtQInyJryn3a6pC9Wqq6FrpS/y1qvm/"
    "Dmd1c7YKZ6uXTWd/fPP6O9fhopzucr+6uMvyDP3byrv5hzLt+opTIxD1bOKuTVNBNv3ifRkkheUqNp2Rg2J1N3V/e92pHqNp"
    "6pghlu7xZls311f2OU6l7U5vm7OqOavDWb0nPnPT1KjY4oNGxVaUh6tw/9LmidWgWN9Ndd00qK/hy7BXXkftVL7E16z3a26j"
    "PlS+pLu29iX+2u2etunjvj/6PN8ffeD3J6oe3vAcsrQPkutV3CuvonYmJNJ0b26Yi7/wSrqGxd2pevzixYsf/vHdm4/v7t6+"
    "Lr6+f/qp+O1VWfzx6csX8+eXV+YJvv1Y6LI0/9lG7LH5ngt3bEobjTOHO1vF6EHlf+vK1Cq0Dj+NgpgKyrdhnqLuDrU/1HsV"
    "5H7pg/vzw5vX7+1pV/Pv39tje67sapcv2xLb0kt/pprojRLDjum57i7Xxwf3x7Wjfb9tO7o5J7razio2f2zDvp1mMA4eiaT4"
    "UxI516DoZHevQPwP7o9rqPJDYhuqmnMyqu4+Qs0f27RvSZqvgugOSy8qWZri9vGl+VKr7jC8kfaCTlzSfI+r7jAI3V5QtSMs"
    "7wu57Q7rUMlcYD7J94mfUUV/It1w3XVE+44Mu6i7R5L+kYYPG8TgT7hDJQpVtodyFy7dmeJWj5RRKdkdCl/JXmu+qV6Cyrg2"
    "ujsMnbAXGAvnJaiMyaq7w/A49oLalCR+RhX9iXTDVdcR5Tsy7GL3ajQn0g8bxOBPOEMigzZaMTqVk62qW/k79W+GzZXV7seD"
    "a7gpszd1iq/a1832STndDV8Lo9RbV+I1xX6FfJeMpaiCMutd81P4d8P0zNsqZ/n1vbGgrf3aRmXhAj11gS/bzTVST13gyqoy"
    "0cguasQIZr4RMdaT/TJXLzSsioFQ3ahU7aiYC1oZVm1Hdu4G0t3go60yOhhhpPwg2HctlrF9QWNx2bc6fnKrc1GH7e/wYS3b"
    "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"
    "ITiRKWD05BAMCO5DTw7AfbbWuGr0NWNcMfp6Ma4Wfa0YV4q+ToyrRF8jxhVioA+T6rCnDZPKsKcLk6qwpwmTirCnB5NqsKcF"
    "k0ogQ8Kk8NcnPir9IvPSp18qffqk0kUL7Mqy2ym+SyIiyIdOPnTyoZMPnbyk5CUlHzr50I/Kh572JGx5l4dEkA+dfOjkQycf"
    "On4Hfgf50MmHfoJ86Gn/YswfIR86+dDJh04+dBKekg+dfOiryod+HAFBPnTyoZMPnXzouAfkQycf+g3kQx/jCWTkNqhT8wQz"
    "wDWqmRPD1jN9qVdKI0DgwB7gHsAewB7AHvTZg7QbYMs7t0GdgD0YA4HnwaszIHVV9ABkDTwBjgCOADwBPMEET5A2+GMOwnNW"
    "ShCff04yYETQs4OScyTSa1Zmes76CeIYiWNk/QTrJ65q/cRxBMQzoheI2r84lqKee/bM4p9dycJKCTwMPAxWSrBS4opWSowx"
    "GzryPCpyQJADAo4JDgMPAw8DDgMO4ygOI+1J2PLO86jIAUEOCNgkmA38DvwOmA2YjRMwG2n/YswfIQcEOSDIAcEqDoI3WcXB"
    "Ko5VreI4joAgBwQ5IMgBwdoO3APWdrC24wbWdiTcgLB7hnNmzPer8WZMhoimwbCnRu+s9F1zpaItba+Rw2sMmZW4Ru21JNvS"
    "tqV4Bw9fS/taVVerg25NGqwgxebuIftF6T2wshkJX1uEB2xqiy4/RumBYimi2jI8WlNbdnElpQeDpYxqK999V1t1kSeld+JL"
    "FdXW4SGb2robsVL72jqqXfmHdrWrbkz9Fif2bPt9CZviWL0qG8XqRNDuampPNqokuydutznt0VfuZNjtxp5slE52z9NuhNoj"
    "utzJsKeNPVk1J6Peena0T4m5k1vPhtuT2+bktjt57wl0e/K+OXnfndx57tae3DUnd+1Jy/EGCalGQqqTUKBm+5ycOyk9WWxP"
    "NhJSnYQCgdtn79xJ7bloe7KRkOokZDnrICHVSEh1ErIEeJCQaiSkOglZSjxISDUSMj9f3r19XTz+/OHT518f//am+O1VWfzx"
    "6csX8+eXV+XdQjvhqLloF6XOHHBz1cu3kC6BS0wgMoGYK3CpM+adcR7EBiVoP6VSlN16t32ZMLXibuktYY4MwKkvKQilH9N0"
    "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"
    "j1z8hxjGf5w8Yxr8B/wH/Af8B/4H/Af8xw3xHwNPYtL/EHeLpKOD/4D/gP+A/8D/gP+A/7gp/mPgSYz6HwL+A/4D/gP+A/8D"
    "/wP+A/4jM/8h4D/gP+A/4D/wP/A/4D/gP3LxH3IY/5FlXwT4D/gP+A/4D/wP+A/4j5XyHwNPYtL/EHcZN4eA/4D/gP+A/8D/"
    "gP+A/1gp/3FA/lM5jP+A/4D/gP+A/8D/wP+A/4D/yMF/CPgP+A/4D/gP/A/8D/gP+I+F+I8XL158eP1fb9+8v/tgHJGnnwq1"
    "ud8ItZGb7UbIjdjUGyE25abaiHIjqo3e7DZCT52KGhg/E18/fia+fnvQPcuD7rk76J7yoHvOiMA3oA+657zcbQP1QfecFXtz"
    "/f1B9xSH3bM85Kbo11H6dffh86cn92aaMfVj0ch6Zy7Z+2fe4MefP3z6/Ovj394UzdCamqYdudHlRt9vqnpzilLzw3Thvums"
    "bMbK9P9+I80ZaWtLc839RpX2MmUurjfqvrneXKg3um4aMk8rN5W2LVZGo8tNLfuP8xf+mZ7Yvt6f+nDBR15qlJYSxbOHyAhT"
    "GXFWRqBb0/ddI1TRyFU1oq0a6W6tgMWukbFoxKwaSVeNsLdW3nLXiFws1upSY7NIqftQxB+AvthNxd7H4t3j09c/nz4//iv5"
    "udjyueBzwedi3Z+L/U/A1Afj/wFDkE/S"
)


# ============================================================ THE EXPORTED SUBJECT
def _unpack():
    raw = zlib.decompress(base64.b64decode(ARCHIVE)).decode()
    parts = {}
    cur = None
    for line in raw.split("\n"):
        if line.startswith("###"):
            cur = line[3:]; parts[cur] = []
        elif cur is not None:
            parts[cur].append(line)
    return raw, {k: "\n".join(v) for k, v in parts.items()}


RAW_ARCHIVE, PARTS = _unpack()
IQFT_RAW = PARTS["IQFT"]
MODEXP_RAW = PARTS["MODEXP"]
TABLES = {}
for _line in PARTS["TABLES"].strip().split("\n"):
    _k, _t, _r = _line.split(" ", 2)
    TABLES[(_k, _t)] = [int(x) for x in _r.split(",")]
TSRC = TABLES[("T", "tSrc")]
EHT = TABLES[("T", "ehTableGE")]


# ================================================================== the checks
def section_Q(IQ):
    hdr("Q.  THE QFT STAGES -- gIdealIQFTRead / gIdealIQFT, FROM THE SHIPPED EXPORT")

    def flat(prog):
        out = []
        for n in prog:
            if n[0] == "CTRL":
                out.append(f"CTRL {n[1]}"); out.extend(flat(n[2]))
            elif n[0] == "H":
                out.append(f"H {n[1]}")
            elif n[0] == "RZ":
                out.append(f"RZ {n[1]} {n[2]}")
        return out

    got = ";".join(flat(IQ["IQFTREAD 2 3 4 1"]))
    want = "CTRL 0;RZ 2 2;CTRL 1;RZ 2 1;H 2;CTRL 0;RZ 3 3;CTRL 1;RZ 3 2;CTRL 2;RZ 3 1;H 3"
    chk("Q0", got == want,
        "the S-expr export flattens to the `flatC` string the parent CONFIRMED "
        "(gIdealIQFTRead wExp=2 expWire=0 m=1 nA=4)", "" if got == want else got)

    shapes = []
    for key in sorted(k for k in IQ if k.startswith("IQFT ")):
        _, wE, nM, nA = key.split()
        shapes.append((key, int(wE), int(nM), int(nA)))

    okcat = True
    for key, wE, nM, nA in shapes:
        cat = []
        for m in range(nM):
            cat += IQ[f"IQFTREAD {wE} {nM} {nA} {m}"]
        okcat &= (cat == IQ[key])
    chk("Q1", okcat,
        "gIdealIQFT == concat_m gIdealIQFTRead(m), instruction for instruction, at all "
        f"{len(shapes)} shapes")

    okQ2 = okQ3 = True
    for key, wE, nM, nA in shapes:
        n = wE * nM; a, b = nA, n - nA
        M = build_unitary(IQ[key], n)
        ref = perm(n, br_blocked(a, b)) @ np.kron(iqft_cf(a), iqft_cf(b))
        joint = perm(n, [n - 1 - i for i in range(n)]) @ iqft_cf(n)
        d, dj = float(np.max(np.abs(M - ref))), float(np.max(np.abs(M - joint)))
        okQ2 &= d <= TOL
        okQ3 &= dj > TOL
        note(f"{key:12s} nExp={n} (a={a},b={b}): |M - BR_ab.(IQFT_a (x) IQFT_b)| = {d:.2e} ; "
             f"|M - BR_n.IQFT_n| = {dj:.2e}")
    chk("Q2", okQ2,
        "the SHIPPED ladder IS (BR_a (x) BR_b) o twoRegQFT(a,b) -- EXACT at every shape",
        "reference is the closed-form DFT, never the gates under test")
    chk("Q3", okQ3,
        "...and it is NOT the JOINT inverse QFT over all nExp wires -- the two-block split is real")
    dref = max(float(np.max(np.abs(repo_IQFT(k) - iqft_cf(k)))) for k in (1, 2, 3, 4))
    chk("Q2b", dref <= TOL,
        "Q2's reference is JUSTIFIED: the repo's own gate-level IQFT (bit_reversal_swaps then "
        "countdown, IQFTDefinitions.lean:89-118) IS the closed-form DFT, so substituting the DFT "
        "for `IQFT` inside `twoRegQFT` is not an assumption", f"max|delta| = {dref:.2e}, n = 1..4")

    okQ4, wit = True, []
    for key, wE, nM, nA in shapes:
        for m in range(nM):
            ws = touched(IQ[f"IQFTREAD {wE} {nM} {nA} {m}"])
            lo = (m * wE // nA) * nA
            if not (ws and min(ws) >= lo and max(ws) < lo + nA):
                okQ4 = False; wit.append((key, m, sorted(ws), lo, nA))
    chk("Q4", okQ4,
        "BLOCK-RESPECTING: every group's ladder stays inside [blockBase, blockBase+nA) -- no "
        "phase crosses the e1/e2 boundary", f"witnesses {wit[:3]}" if wit else "")
    m2 = sorted(touched(IQ["IQFTREAD 2 3 4 2"]))
    chk("Q4b", min(m2) >= 4,
        "at the SHIPPED shape (wExp=2, numMults=3, nA=4) group m=2's ladder touches only "
        "wires >= nA = 4", f"wires {m2}")

    okQ5 = all(IQ[f"IQFTREAD {wE} {nM} {nA} {m}"]
               and IQ[f"IQFTREAD {wE} {nM} {nA} {m}"][-1][0] == "H"
               for key, wE, nM, nA in shapes for m in range(nM))
    nH = sum(1 for n in IQ["IQFT 2 3 4"] if n[0] == "H")
    nC = sum(1 for n in IQ["IQFT 2 3 4"] if n[0] == "CTRL")
    chk("Q5", okQ5 and (nH, nC) == (6, 7),
        "ANTI-VACUITY: no group's ladder is empty and each closes with its own H",
        f"shipped shape emits {nH} H + {nC} controlled-Rz")

    hdr("Q.  ATTRIBUTABLE NEGATIVE CONTROLS (each named by what its FIRING means)")
    key, wE, nM, nA = shapes[0]
    n = wE * nM; a, b = nA, n - nA
    ref = perm(n, br_blocked(a, b)) @ np.kron(iqft_cf(a), iqft_cf(b))
    control("NCQ-1", float(np.max(np.abs(build_unitary(IQ[key], n, angle_offset=1) - ref))) > TOL,
            "THE ANGLE INDEX IS LOAD-BEARING: a `gap+1` ladder is NOT the per-block IQFT, so Q2 "
            "could not have passed for a mis-angled ladder")
    control("NCQ-2", float(np.max(np.abs(
        build_unitary(rebuild_ladder(wE, nM, nA, cross_blocks=True), n) - ref))) > TOL,
            "THE BLOCK FLOOR IS LOAD-BEARING: a ladder allowed to cross the nA boundary is a "
            "DIFFERENT unitary, so Q4 is not free")
    d22 = float(np.max(np.abs(build_unitary(rebuild_ladder(2, 2, 4), 4)
                              - build_unitary(rebuild_ladder(2, 2, 4, cross_blocks=True), 4))))
    control("NCQ-2b", d22 <= TOL,
            "NCQ-2 IS ATTRIBUTED TO THE BOUNDARY AND NOT TO THE REBUILD: where nA >= nExp the "
            "same crossing knob is a NO-OP", f"max|delta| = {d22:.1e} at (wExp=2,numMults=2,nA=4)")
    control("NCQ-3", float(np.max(np.abs(build_unitary(IQ[key], n, drop_h=True) - ref))) > TOL,
            "THE CLOSING H IS LOAD-BEARING: without it the stage is diagonal, not an IQFT")
    pb, pj = br_blocked(4, 2), [5 - i for i in range(6)]
    control("NCQ-4", pb != pj,
            "Q3's INEQUALITY IS ATTRIBUTED TO THE BLOCK SPLIT: per-block and joint bit reversal "
            "are different permutations at a NAMED wire",
            f"per-block {pb} vs joint {pj}: wire 0 <- {pb[0]}, not {pj[0]}")


def section_M(MX, MXRAW):
    hdr("M.  THE MODEXP CHAIN -- gModExpIdealLoaded -> ... -> gLaRwAtLoaded")

    sim_blocks = {k: v for k, v in MX.items() if not k.startswith("FULL")}
    chk("M0a", all(not check_h_discipline(p) for p in sim_blocks.values()),
        "every exported modexp block lies in the EXACT basis fragment: after the CZ peephole "
        "every surviving H is `H q ; MEAS q q`", f"{len(sim_blocks)} blocks")
    fullbad = check_h_discipline(MX["FULL tSrc"])
    chk("M0b", len(fullbad) == 16,
        "...and the discipline check REFUSES the full program (stage-2 `hadamards` + the ideal "
        "IQFT): it is NOT simulated here and nothing is claimed about it",
        f"{len(fullbad)} coherent H on wires {sorted(set(x[1] for x in fullbad))}")
    note("MEASURED SIZE (Lean `flatC` instrs / `Circ.wires` distinct wires, at fullEnvG): "
         "gLaRwAtLoaded 205/34 ; gMultiplyAddRwLoaded 412/47 ; gMultiplicationRwLoaded 824/63 ; "
         "gModExpIdealLoaded 2472/67 -- small enough to simulate exactly, no size obstruction")
    note(f"exported gModExpIdealLoaded(tSrc): {gate_count(MX['MODEXP tSrc'])} gate nodes over "
         f"{len(touched(MX['MODEXP tSrc']))} distinct wires")

    # ---------------------------------------------------------------- M1
    hdr("M1.  gLaRwAtLoaded IS A CORRECT LOOKUP-ADD")
    prog = MX["LA tSrc m=0 pass=0 k=0"]
    okv, okclean, vals, wit = True, True, [], []
    for e in range(4):
        for sb in (0, 1):
            p, w, ph, dirty, s = run_chain(prog, e, 0, 0, srcbit=sb)
            vals.append(w)
            okv &= (w == TSRC[e + 4 * sb])
            clean = (dirty == [] and p == 0 and s.st[0] == sb
                     and all(s.st[400 + i] == ((e >> i) & 1) for i in range(6))
                     and all(s.st[q] == 0 for r in add_wires(WB) for q in r))
            okclean &= clean
            if not clean:
                wit.append((e, sb, dirty, p, s.st[0]))
    chk("M1a", okv,
        "target' = T[addr] at ALL 8 addresses of slice 0, with addr = expWindow + 2^wExp*srcWire",
        f"read {vals} against T[0..7] = {TSRC[0:8]}")
    chk("M1b", okclean,
        "...and NOTHING is left dirty: address register, unary ancillas, power-product workspace "
        "and lookup output all return to |0>, the exponent window and the source wire are "
        "PRESERVED, and the target's addend wires are back to 0", f"witnesses {wit[:3]}")
    chk("M1c", len(set(vals)) == 8,
        "...and the check is not vacuous: 8 addresses give 8 DISTINCT increments")
    phs = {run_chain(prog, e, 0, 0, seed=sd, srcbit=sb)[2]
           for e in range(4) for sb in (0, 1) for sd in range(8)}
    chk("M1d", phs == {Fraction(0)},
        "...and at slice 0 the measured unlookup is COHERENT: residual phase exactly 0 over "
        "8 addresses x 8 coin sequences")
    vm = {(e, sb): {run_chain(prog, e, 0, 0, seed=sd, srcbit=sb)[1] for sd in range(8)}
          for e in range(4) for sb in (0, 1)}
    chk("M1e", all(len(v) == 1 for v in vm.values()),
        "...and the VALUE map is coin-independent: the X-basis releases never move the data")

    # ---------------------------------------------------------------- M2
    hdr("M2.  ** THE WIRE MAP: WHAT THE LOOKUP ADDRESS CAN ACTUALLY SEE **")
    first3 = MX["LA tSrc m=0 pass=0 k=0"][:3]
    note(f"the three `copyWindowTo` CX that load the address: {first3}")
    note(f"the p register's VALUE bits are at {val_wires(PB)} (Cuccaro `b` wires, "
         f"base + 9p + 2j + 1); its CARRY-IN wires are {carry_wires(PB)}")
    chk("M2a", first3 == [("CX", 400, 40), ("CX", 401, 41), ("CX", 0, 42)],
        "`copyWindowTo wMul srcBase k addr` reads wire srcBase + k*wMul CONTIGUOUSLY; at k=0 "
        "that is wire 0 -- the piece-0 CARRY-IN, not a value bit at all")
    base = run_chain(MX["MODEXP tSrc"], 0, 0)[1]
    movers = []
    for wf in range(18):
        s = Sim(random.Random(7)); s.st[900] = 1; s.st[wf] = 1
        s.run(MX["MODEXP tSrc"])
        if read_runway(s.st, WB) != base:
            movers.append(wf)
    chk("M2b", set(movers) == {0, 1, 2},
        "flipping any p-register wire above 2 leaves the TARGET register unchanged: only wire 0 "
        "(carry-in, an address source), wire 1 (value bit 0, the other address source) and wire 2 "
        "(a pre-dirtied addend) can move it", f"movers {movers}")

    # ---------------------------------------------------------------- M3
    hdr("M3.  *** THE TARGET IS A FUNCTION OF (exponent, x mod 2) ALONE ***")
    # (a) STRUCTURAL, table-independent: every address load in the exported program
    addr_wires = {40 + 12 * k + j for k in range(NUMWIN) for j in range(3)}
    loads = [n for n in MX["MODEXP tSrc"] if n[0] == "CX" and n[2] in addr_wires]
    src_of_high = sorted({n[1] for n in loads if (n[2] - 40) % 12 == 2})
    src_of_low = sorted({n[1] for n in loads if (n[2] - 40) % 12 in (0, 1)})
    note(f"the exported program loads its lookup addresses with {len(loads)} CX; the address's "
         f"HIGH bit comes from wires {src_of_high} and the two LOW bits from wires {src_of_low}")
    chk("M3a", src_of_high == [0, 1, 20, 21] and src_of_low == [400, 401, 402, 403, 404, 405],
        "STRUCTURAL: at every one of the 12 lookups the 3-bit address is "
        "(2 exponent-register bits) || (ONE bit read from wire srcBase + k*wMul), and that one "
        "bit is only ever wire 0/1 of p or wire 20/21 of w -- the piece-0 carry-in or value "
        "bit 0.  No table content can widen this.")
    # (b) EMPIRICAL, over the WHOLE 8-wire accumulator including both runway bits
    bw = [q for r in val_wires(PB) for q in r]
    allok = True
    for tag in ("tSrc", "ehTableGE", "tProg32"):
        for e in (0, 1, 3):
            f, nd = {}, set()
            for x in range(256):
                s = Sim(random.Random(7)); s.st[900] = 1
                for i in range(6):
                    s.st[400 + i] = (e >> i) & 1
                for j, q in enumerate(bw):
                    s.st[q] = (x >> j) & 1
                s.run(MX[f"MODEXP {tag}"])
                w = read_runway(s.st, WB)
                nd.add(w)
                key = s.st[bw[0]]
                if key in f and f[key] != w:
                    allok = False
                f[key] = w
            note(f"{tag:10s} e={e}: {len(nd)} distinct target values over ALL 256 states of the "
                 f"source register's 8 value wires -> {sorted(nd)}")
    chk("M3b", allok,
        "*** EMPIRICAL: the chain's target depends on the multiplicand ONLY through wire "
        "srcBase+1 -- 2 values over all 256 accumulator states, runway bits included -- so NO "
        "table content can make it x -> a*x mod N ***")

    # ---------------------------------------------------------------- M4
    hdr("M4.  HOW MUCH OF THE TABLE IS REACHABLE")
    reach = defaultdict(set)
    for e in range(64):
        for x in range(64):
            s = Sim(random.Random(7)); s.st[900] = 1
            for i in range(6):
                s.st[400 + i] = (e >> i) & 1
            write_runway(s.st, PB, x)
            s.run(MX["MODEXP tSrc"])
            assert len(s.reads) == 12, len(s.reads)
            for i, a in enumerate(s.reads):
                reach[i].add(a)
    tot = sum(len(v) for v in reach.values())
    half = [i for i in range(12) if len(reach[i]) == 4]
    for i in range(12):
        m, pas, k = i // 4, (i // 2) % 2, i % 2
        note(f"lookup {i:2d} (m={m},pass={pas},k={k}) slice={(2*m+pas)*NUMWIN+k:2d}: "
             f"addresses {sorted(reach[i])}")
    chk("M4", tot == 60 and len(half) == 9,
        "FROM A CLEAN RUNWAY only 60 of the 96 (slice,address) table cells are reachable over ALL "
        "64 exponents x ALL 64 multiplicands; 9 of 12 lookups see 4 of their 8 addresses -- their "
        "address bit 2 comes from a wire that is 0 in a clean runway state", f"{tot}/96")
    # ...and 60/96 must NEVER be quoted unqualified.  The address bit that is 0 above is a Cuccaro
    # CARRY-IN wire, and NOTHING in the program forces it to 0 on entry, so the "dead" half is dead
    # only relative to that INPUT CLASS.  Sweep the carry-ins and it comes alive.
    CARRYW = carry_wires(PB) + carry_wires(WB)
    reachC = defaultdict(set)
    for mask in range(1 << len(CARRYW)):
        for e in range(64):
            for x in range(4):
                s = Sim(random.Random(7)); s.st[900] = 1
                for i in range(6):
                    s.st[400 + i] = (e >> i) & 1
                write_runway(s.st, PB, x)
                for i, w in enumerate(CARRYW):
                    s.st[w] = (mask >> i) & 1
                s.run(MX["MODEXP tSrc"])
                for i, a in enumerate(s.reads):
                    reachC[i].add(a)
    totC = sum(len(v) for v in reachC.values())
    chk("M4b", totC >= 84 and len(reachC[0]) == 8,
        f"[QUALIFIES M4] allowing the {len(CARRYW)} Cuccaro carry-in wires {CARRYW} to be set on "
        f"entry -- nothing in the program forces them to 0 -- lifts reachability to AT LEAST "
        f"{totC}/96, and lookup 0 then sees ALL 8 of its addresses {sorted(reachC[0])}.  So the "
        f"'dead half of the address space' is a property of the clean-runway INPUT CLASS, not of "
        f"the circuit.  Per-lookup: {[len(reachC[i]) for i in range(12)]}.  (This sweep uses x<4, "
        f"so {totC} is a LOWER bound; the full 64x64 grid at all 16 carry settings gives exactly "
        f"84.)", f"{totC}/96")

    # ---------------------------------------------------------------- M5 / M6
    hdr("M5.  *** DOES THE CHAIN COMPUTE  x -> (g^e . x) mod N ?  ***")
    for tag in ("tSrc", "ehTableGE"):
        rows = [(e,) + run_chain(MX[f"MODEXP {tag}"], e, 1)[:2] + (pow(G_BASE, e, N_MOD),)
                for e in range(8)]
        note(f"{tag}: e -> (p, w, w mod 15 | want g^e mod 15) = " +
             " ".join(f"{e}:({p},{w},{w % N_MOD}|{g})" for e, p, w, g in rows))
        hits = sum(1 for e, p, w, g in rows if p == 0 and w % N_MOD == g)
        chk(f"M5-{tag}", hits == 0,
            f"[THE FINDING] with `{tag}` the chain does NOT compute g^e mod N: {hits}/8 exponents "
            f"land on (p=0, w = g^e mod N)")
        ident = [(x,) + run_chain(MX[f"MODEXP {tag}"], 0, x)[:2] for x in (0, 1, 2, 5)]
        note(f"{tag}: e=0 must act as x -> x; got " +
             " ".join(f"x={x}->(p={p},w={w})" for x, p, w in ident))
        chk(f"M5z-{tag}", any((p, w) != (x, 0) and (p, w) != (0, x) for x, p, w in ident),
            f"...and `{tag}` fails the ZERO-EXPONENT IDENTITY: e=0 does not act as x -> x")
    mod4 = defaultdict(set)
    for e in range(64):
        mod4[e % 4].add(run_chain(MX["MODEXP tSrc"], e, 1)[:2])
    chk("M5c", any(len(v) > 1 for v in mod4.values()),
        "and the map is not even a function of e mod 4, which a correct modexp at ord_15(2)=4 "
        "would have to be", f"class sizes {[len(mod4[i]) for i in range(4)]}")

    hdr("M6.  *** WHY ehTableGE DOES NOT FIX IT -- mismatches independent of circuit shape")
    bad = []
    for m in range(NUMMULTS):
        for pas in range(2):
            for k in range(NUMWIN):
                sl = (2 * m + pas) * NUMWIN + k                                # program tOff
                dec = (sl // (2 * NUMWIN), (sl // 2) % NUMWIN, sl % 2)          # ehTableGE
                if dec != (m, k, pas):
                    bad.append((sl, (m, k, pas), dec))
    chk("M6a", len(bad) == 6,
        "SLICE DECOMPOSITION MISMATCH: the program's tOff is ((2m+pass)*numWin + k)*tSize "
        "(GE2021Paper.lean:387, k fastest); ehTableGE (EHTable.lean:86-88) decodes "
        "m = slice/(2*numWin), k = (slice/2)%numWin, pass = slice%2 (pass fastest). "
        "6 of 12 slices decode to the WRONG (m,k,pass)", f"slices {[b[0] for b in bad]}")
    note("ADDRESS CONVENTION MISMATCH: the program's in-slice offset is "
         "addr = expWindow + 2^wExp * mulDigit -- the EXPONENT WINDOW is in the LOW bits (M2a) -- "
         "while ehTableGE takes v = a % tSize as the whole multiplicand digit and expects the "
         "round multiplier to ride on the SLICE.  Its entries are therefore LINEAR in the "
         "exponent window where they must be EXPONENTIAL in it.")
    over = [a for a in range(384) if EHT[a] >= 2 ** WWORD]
    chk("M6b", len(over) > 0 and max(TSRC) < 2 ** WWORD,
        f"WORD-WIDTH TRUNCATION: W = {WWORD} but bits = {BITS}, and the QROM emits bits [0,W) "
        f"only, so {len(over)}/384 ehTableGE entries lose their top bit; tSrc is 16-valued and "
        f"never trips this", f"e.g. T[{over[0]}] = {EHT[over[0]]}")

    # ---------------------------------------------------------------- M7
    hdr("M7.  *** AN ORACLE TABLE BUILT TO THE PROGRAM'S OWN CONVENTION STILL FAILS")
    note("tProg32[a]: slice decoded the PROGRAM's way (k = slice%numWin, pass = (slice/numWin)%2, "
         "m = slice/(2*numWin)); in-slice offset split the PROGRAM's way (e = r % 2^wExp, "
         "d = r / 2^wExp); entry = mult(m,pass,e) * d * 2^(wMul*k) mod 2^bits, with "
         "mult = g^(e*2^(wExp*m)) on even passes and -(that)^-1 on odd passes (GE2021's "
         "w += p*a ; p += w*(-a^-1) alternation, main.tex:519-521).")
    rows = [(e,) + run_chain(MX["MODEXP tProg32"], e, 1)[:2] + (pow(G_BASE, e, N_MOD),)
            for e in range(4)]
    note("tProg32 at x=1: " + " ".join(f"e={e}:(p={p},w={w},w%15={w % N_MOD}|want {g}, p=0)"
                                       for e, p, w, g in rows))
    chk("M7a", all(w % N_MOD == (2 * g) % N_MOD for e, p, w, g in rows),
        "the oracle's answer is off by EXACTLY A FACTOR 2 at every exponent -- the table weights "
        "window k by 2^(wMul*k) = 2 while the wire it reads (srcBase+1) is value bit 0, weight 1",
        "an attributed WIRE-MAP error, not a table error")
    chk("M7b", all(p != 0 for e, p, w, g in rows),
        "...and the source register never returns to 0: GE2021's p += w*(-a^-1) cancellation "
        "needs the WHOLE multiplicand, and only one bit of it reaches the address")
    a32 = run_chain(MX["MODEXP tProg32"], 0, 1)[:2]
    a64 = run_chain(MX["MODEXP tProg64W6"], 0, 1)[:2]
    chk("M7c", a32 == a64,
        "widening the lookup word to W=6 / tSize=64 changes NOTHING -- M6b's truncation is real "
        "but is NOT the binding reason", f"(p,w) = {a32} either way")

    # ---------------------------------------------------------------- M8
    hdr("M8.  *** THE DEFERRED-PHASE FIXUP IS SLICE-BLIND")
    note("`ge2021Unlookup` (GE2021Paper.lean:182-184) is called with NO table-slice argument -- "
         "its params are [W,posBase,posStride,segLen,segStride,w,addrBase,ppLow,ppHigh] and its "
         "fixup reads `Tbar` at band i*2^(w/2).  `arrs` binds Tbar = tbarGE T 1 2, whose zeta "
         "transform reads T at addresses 0..7 = SLICE 0 ONLY.  Every slice's fixup therefore uses "
         "slice 0's table.")
    coh = {}
    for m in range(NUMMULTS):
        for pas in range(2):
            for k in range(NUMWIN):
                key = f"LA tSrc m={m} pass={pas} k={k}"
                phs = {run_chain(MX[key], e, 0, 0, seed=sd, srcbit=sb)[2]
                       for e in range(4) for sb in (0, 1) for sd in range(3)}
                coh[(2 * m + pas) * NUMWIN + k] = sorted(phs)
    incoh = sorted(s for s, c in coh.items() if len(c) > 1)
    for s in sorted(coh):
        note(f"slice {s:2d}: residual phases over (address x coin) = {coh[s]}"
             f"   {'COHERENT' if len(coh[s]) == 1 else '<-- INCOHERENT'}")
    chk("M8a", len(coh[0]) == 1 and len(incoh) > 0,
        "slice 0's lookup-add is phase-COHERENT (a single residual phase over every address x "
        "coin) while other slices are NOT", f"incoherent slices {incoh}")
    for tag in ("tSrc", "ehTableGE"):
        for sd in (0, 3):
            ph = sorted({run_chain(MX[f"MODEXP {tag}"], e, 1, seed=sd)[2] for e in range(8)})
            note(f"whole chain, {tag:10s} seed={sd}: residual phases over e=0..7 = {ph}")
    ncoin = {len(run_chain(MX["MODEXP tSrc"], e, x)[4].coins) for e in range(8) for x in range(8)}
    chk("M8c", len(ncoin) == 1,
        "M8b's comparison is WELL POSED: the number of measurements is input-independent, so one "
        "seed really is ONE coin sequence shared by every branch of a superposition -- which is "
        "what the AND-uncompute / measured-unlookup cancellation argument assumes",
        f"{ncoin.pop()} measurements on every one of 64 inputs")
    chk("M8b", len({run_chain(MX["MODEXP tSrc"], e, 1, seed=0)[2] for e in range(8)}) > 1,
        "over the WHOLE chain, at a FIXED coin sequence, the residual phase depends on the "
        "EXPONENT -- on the superposition the ideal QFT then reads, that is a real RELATIVE "
        "phase error, not a global phase")

    # ---------------------------------------------------------------- controls
    hdr("M.  ATTRIBUTABLE NEGATIVE CONTROLS (each named by what its FIRING means)")
    d = [e for e in range(8)
         if run_chain(MX["MODEXP tSrc"], e, 1)[:2] != run_chain(MX["MODEXP ehTableGE"], e, 1)[:2]]
    control("NCM-1", len(d) >= 1,
            "THE TABLE REACHES THE CIRCUIT: tSrc and ehTableGE give DIFFERENT maps",
            f"differ at exponents {d}")
    d2 = [e for e in range(8)
          if run_chain(MX["MODEXP ehTableGE"], e, 1)[:2]
          != run_chain(MX["MODEXP ehPerturbReach"], e, 1)[:2]]
    control("NCM-2", len(d2) >= 1,
            "A SINGLE REACHABLE TABLE CELL IS LOAD-BEARING: moving T[36] (slice 1, address 4) by "
            "one changes the chain's output", f"changes at exponents {d2}")
    # NCM-3 USED TO fire on `len(d3) == 0` ALONE -- fire-on-ABSENCE, indistinguishable from a
    # fixture that perturbs nothing -- under the label "the dead half is REALLY DEAD", which is
    # FALSE of the shipped program (M4b).  Both halves are repaired: the control now needs the
    # SAME perturbation to be VISIBLE from a carry-in-set input, and says what that means.
    d3 = [e for e in range(8)
          if run_chain(MX["MODEXP ehTableGE"], e, 1)[:2]
          != run_chain(MX["MODEXP ehPerturbed"], e, 1)[:2]]
    d3c = [(e, x) for e in range(8) for x in range(4)
           if run_chain(MX["MODEXP ehTableGE"], e, x, srcbit=1)[:2]
           != run_chain(MX["MODEXP ehPerturbed"], e, x, srcbit=1)[:2]]
    control("NCM-3", len(d3) == 0 and len(d3c) > 0,
            "SLICE-0 ADDRESS 7 IS DEAD ONLY RELATIVE TO A CLEAN RUNWAY -- IT IS NOT DEAD.  Moving "
            "T[7] by one is INVISIBLE over all 8 exponents from a clean runway, but the IDENTICAL "
            "perturbation IS visible once wire 0 -- the piece-0 Cuccaro carry-in, which supplies "
            "the k=0 window's address bit 2 -- starts at 1.  The second half is what makes the "
            "first half meaningful: an empty difference set on its own is indistinguishable from a "
            "fixture that perturbs nothing.  M4's 60/96 is therefore a statement about the "
            "clean-runway INPUT CLASS (M4b: >=84 cells once the carry-ins sweep), NOT about the "
            "table or the circuit.",
            f"clean: no change at any exponent; carry-in set: changes at (e,x) {d3c}")
    allcoh = all(len({run_chain(MX[f"LA tSliceConst m={m} pass={pas} k={k}"], e, 0, 0,
                                seed=sd, srcbit=sb)[2]
                      for e in range(4) for sb in (0, 1) for sd in range(3)}) == 1
                 for m in range(3) for pas in range(2) for k in range(2))
    flatph = len({run_chain(MX["MODEXP tSliceConst"], e, 1, seed=sd)[2]
                  for e in range(8) for sd in (0, 3)}) == 1
    control("NCM-4", allcoh and flatph,
            "M8 IS ATTRIBUTED TO THE MISSING SLICE ARGUMENT: with a table IDENTICAL on every "
            "slice, all 12 slices become coherent and the whole chain's residual phase collapses "
            "to one constant")
    s1 = Sim(random.Random(0)); s1.st[5] = 0; s1.run([("CIF", 5, [("X", 9)])])
    s2 = Sim(random.Random(0)); s2.st[5] = 1; s2.run([("CIF", 5, [("X", 9)])])
    s3 = Sim(random.Random(0)); s3.st[9] = 1; s3.run([("CTRL", 5, [("RZ", 9, 1)])])
    s4 = Sim(random.Random(0)); s4.st[5] = 1; s4.st[9] = 1
    s4.run([("CTRL", 5, [("RZ", 9, 1)])])
    control("NCM-5", s1.st[9] != s2.st[9] and s3.ph != s4.ph,
            "THE SIMULATOR HONOURS cif/ctrl SCOPE: a `cif`ed X fires only on a set wire, a "
            "`ctrl`ed Rz phases only on a set control -- the exact confusion `cifOn`/`ctrlOn` "
            "were introduced to prevent")
    naive = MXRAW["LA tSrc m=0 pass=0 k=0"]
    true_ = MX["LA tSrc m=0 pass=0 k=0"]
    dn = [(e, sb, run_chain(naive, e, 0, 0, srcbit=sb)[1],
           run_chain(naive, e, 0, 0, srcbit=sb)[3])
          for e in range(4) for sb in (0, 1)]
    dt = [(e, sb, run_chain(true_, e, 0, 0, srcbit=sb)[1],
           run_chain(true_, e, 0, 0, srcbit=sb)[3])
          for e in range(4) for sb in (0, 1)]
    badv = [(a[0], a[1], a[2], b[2]) for a, b in zip(dn, dt) if a[2] != b[2]]
    badd = [(a[0], a[1], a[2 + 1]) for a, b in zip(dn, dt) if a[3] != b[3]]
    control("NCM-6", bool(badv) and bool(badd),
            "THE `H;CX;H` PEEPHOLE IS LOAD-BEARING: reading `unaryQROMSegCoh`'s CZ correction as "
            "a measurement gives WRONG lookup values AND leaves the address register dirty",
            f"value differs at (e,src)->(naive,correct) {badv}; address left dirty at {badd}")
    control("NCM-7", run_chain(MX["MODEXP tProg32"], 0, 0)[:2] == (0, 0),
            "THE ZERO-EXPONENT IDENTITY PREDICATE IS SATISFIABLE: at x=0 the chain DOES act as "
            "the identity, so M5z's failure at x=1 is a property of the circuit, not of the check")


def main():
    print(__doc__.split("No dependencies")[0])
    print(f"  export archive sha256[:16] = {hashlib.sha256(RAW_ARCHIVE.encode()).hexdigest()[:16]}"
          f"   ({len(RAW_ARCHIVE)} bytes of Lean-emitted S-expression)")
    section_Q(load_blocks(IQFT_RAW))
    section_M(load_blocks(MODEXP_RAW), load_blocks(MODEXP_RAW, ph=False))

    hdr("RESULT")
    if FAIL:
        print(f"  FAILURES: {FAIL}\n  NOT ALL CHECKS PASSED.")
        return 1
    if not FIRED:
        print("  !! NO CONTROL FIRED -- treat this run as INVALID.")
        return 1
    print(f"  ALL CHECKS PASS.   controls fired: {FIRED}")
    print("""
  FINDINGS
  --------
  QFT stages (gIdealIQFTRead, gIdealIQFT) -- CONFIRMED CORRECT, on the SHIPPED export:
    * the exported ladder IS  (BR_a (x) BR_b) o twoRegQFT(a,b)  EXACTLY (max|delta| ~ 1e-15) at
      six shapes, against a closed-form DFT reference;
    * it is NOT the joint IQFT over nExp wires -- the two-register split is real;
    * BLOCK-RESPECTING: at the shipped shape group m=2 touches only wires >= nA = 4;
    * gIdealIQFT is instruction-for-instruction the concatenation of its per-group reads.
    This CONFIRMS validate_idealqft_reference_unitary.py's conclusion on the object Lean ships
    rather than on a Python transcription of the ladder.

  MODEXP chain -- gLaRwAtLoaded is a CORRECT LOOKUP-ADD; the chain is NOT modular exponentiation
  at the shipped environment, for reasons that survive replacing the table:
    * gLaRwAtLoaded: target' = T[expWindow + 2^wExp*srcWire] at all 8 addresses of slice 0,
      workspace fully restored, value map coin-independent, slice-0 residual phase exactly 0.
    * *** STRUCTURALLY (M3a, table-independent): all 72 address-loading CX in the exported program
      draw the address's HIGH bit from wires {0,1,20,21} only.  `copyWindowTo wMul srcBase k`
      reads wire srcBase + k*wMul CONTIGUOUSLY, but the accumulator is in the interleaved Cuccaro
      runway layout (value bit j of piece p at srcBase + 9p + 2j + 1), so the two windows land on
      the piece-0 CARRY-IN (structurally zero) and value bit 0.  EMPIRICALLY (M3b): the chain's
      target then takes exactly 2 values over ALL 256 states of the source register's 8 value
      wires, runway bits included.  NO table content can repair this. ***
    * FROM A CLEAN RUNWAY only 60/96 (slice,address) cells are reachable and 9 of 12 lookups see
      4 of their 8 addresses -- but that is a fact about the INPUT CLASS, not the circuit: letting
      the four Cuccaro carry-in wires be set on entry lifts it to >=84/96 and lookup 0 to all 8
      (M4b).  Do not quote 60/96 unqualified.
    * ehTableGE does not fix it, and adds two further NAMED mismatches: the SLICE DECOMPOSITION
      (program (2m+pass)*numWin+k with k fastest vs ehTableGE's pass-fastest -- 6/12 wrong) and
      the ADDRESS CONVENTION (the program puts the exponent window in the LOW address bits, so
      ehTableGE's entries are linear in the exponent where they must be exponential).  Plus the
      W=5 < bits=6 truncation, which M7c shows is NOT the binding reason.
    * an ORACLE table built to the program's own convention is off by EXACTLY A FACTOR 2 (window k
      weighted 2^(wMul*k) against a wire that is value bit 0) and never returns the source
      register to 0.
    * COHERENCE: `ge2021Unlookup` takes no table-slice argument, so its deferred-phase fixup
      always uses `Tbar` = the zeta transform of SLICE 0.  Slice 0 is phase-exact; other slices
      are not; over the whole chain the residual phase depends on the EXPONENT at a fixed coin
      sequence.  With a slice-constant table every slice becomes coherent -- that is the
      attribution.

  WHAT IS NOT CLAIMED
  -------------------
  Nothing about `ge2021IdealQFTFullShor` end to end (M0b: 16 coherent H the basis simulator
  refuses), nothing about amplitudes or success probability, nothing about the other 27 gadgets,
  and nothing here is a PROOF -- these are exact numerics on the shipped instantiated object at
  ONE environment.
""")
    return 0


if __name__ == "__main__":
    sys.exit(main())
