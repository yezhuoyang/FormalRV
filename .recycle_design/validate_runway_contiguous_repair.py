#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_runway_contiguous_repair.py
====================================
TRACK 1 (HANDOFF_GE2021_IDEALQFT.md section 5a):  VALIDATE-OR-REFUTE the lead's proposed repair

    "make `gRunwayAdd` lay its pieces out CONTIGUOUSLY -- per piece use `relocAdder`
     instead of `cuccaroAdder` -- so a runway register's VALUE BITS are contiguous and
     `copyWindowTo` reads them correctly, WITHOUT touching `copyWindowTo`."

SUBJECT = THE SHIPPED OBJECT.  Every instruction list in `rw_export.json` / `rw_export2.json`
came out of Lean via

    GidneyWeld.flatC GidneyPrograms.arrs env
      (Circ.instantiate <genv> GidneyPrograms.arrs 4000 env (Circ.call "gRunwayAdd" [...]))

with `<genv> = GE2021Paper.env` for the CURRENT object and
`<genv> = repairedRunwayAdd :: GE2021Paper.env` for the REPAIRED one.  The repaired gadget is a
SHADOWING `GadgetDef` -- exactly the technique `GE2021QCLA.qclaRunwayShim` already uses -- so its
leaf is the SHIPPED `relocAdder` / `cuccaroMAJ` / `cuccaroUMA`, not a transcription.  (Checked
below: the repaired piece-0 block is byte-identical to the separately exported
`relocAdder n=4 accBase=0 addBase=8`.)

LAYOUTS UNDER TEST (L = pieceLen, S_cur = 2L+1, PC = pieceCount = ceil(bits/gSep), A = q + PC*L)

  CURRENT  (cuccaroAdder pieceLen (q + p*(2L+1)))
      carry-in of piece p : q + p*S_cur
      acc  bit k, piece p : q + p*S_cur + 2k + 1
      add  bit k, piece p : q + p*S_cur + 2k + 2

  REPAIRED (relocAdder pieceLen (q + p*L) (A + p*(L+1)))
      acc  bit k, piece p : q + p*L + k                <-- ONE CONTIGUOUS BAND [q, q+PC*L)
      add  bit k, piece p : A + p*(L+1) + k
      carry-in of piece p : A + p*(L+1) + L

  Same total footprint: PC*(2L+1) wires either way.  sigma below is the bijection between them.

DISCIPLINE.  Every check carries an ATTRIBUTABLE NEGATIVE CONTROL that must FIRE, and each
control is NAMED BY WHAT ITS FIRING MEANS.  A run in which any control fails to fire exits
non-zero and the run is INVALID.
"""

import json
import os
import sys
from itertools import product

SCRATCH = os.path.join(
    os.environ.get("LOCALAPPDATA", "C:/Users/yezhu/AppData/Local"),
    "Temp", "claude", "c--Users-yezhu-Documents-FormalRV",
    "b00da6dd-7f03-473f-adf1-8ef591d3f7c4", "scratchpad")

FAILS, CONTROLS, FINDINGS = [], [], []


def fail(m):
    FAILS.append(m); print("  ****DEFECT**** " + m)


def finding(m):
    FINDINGS.append(m); print("  ****FINDING**** " + m)


def ok(m):
    print("  PASS  " + m)


def note(m):
    print("  note  " + m)


def control(label, fired):
    """`label` says WHAT IT MEANS THAT THIS FIRED."""
    CONTROLS.append((label, bool(fired)))
    print(("  CONTROL FIRED   " if fired else "  ****CONTROL DID NOT FIRE**** ") + label)


# ───────────────────────────── export loading + simulator ─────────────────────────────

def load(name):
    with open(os.path.join(SCRATCH, name), "r") as f:
        return json.load(f)


C = load("rw_export.json")
C.update(load("rw_export2.json"))


def parse(s):
    out = []
    for tok in s.split(";"):
        tok = tok.strip()
        if not tok:
            continue
        p = tok.split()
        out.append((p[0], tuple(int(x) for x in p[1:])))
    return out


ALLOWED = {"X", "CX", "CCX", "H"}


def run(prog, state):
    """`state` : dict wire -> bool (missing = False).  X/CX/CCX only."""
    s = dict(state)
    for op, a in prog:
        if op == "X":
            s[a[0]] = not s.get(a[0], False)
        elif op == "CX":
            if s.get(a[0], False):
                s[a[1]] = not s.get(a[1], False)
        elif op == "CCX":
            if s.get(a[0], False) and s.get(a[1], False):
                s[a[2]] = not s.get(a[2], False)
        else:
            raise RuntimeError("unsupported op in `run`: %s" % op)
    return s


def decode(s, wires):
    v = 0
    for i, w in enumerate(wires):
        if s.get(w, False):
            v |= 1 << i
    return v


print("=" * 100)
print("TRACK 1 -- gRunwayAdd contiguous-layout repair, validated on the SHIPPED exported object")
print("=" * 100)

# ───────────────────────────── [0] provenance ─────────────────────────────
print("\n[0] PROVENANCE OF THE EXPORT")

for k, v in C.items():
    if not v.strip():
        fail("export %s is EMPTY -- `Circ.instantiate` was under-fuelled (silent identity)" % k)
P = {k: parse(v) for k, v in C.items()}
for k, prog in P.items():
    bad = sorted({op for op, _ in prog} - ALLOWED)
    if bad:
        fail("export %s contains ops this simulator does not model: %s" % (k, bad))
if not FAILS:
    ok("all %d exports are NON-EMPTY and contain only X/CX/CCX (+H in the coset prep)"
       % len(C))

# the repaired piece-0 block IS the shipped relocAdder, byte for byte
rep0 = C["REP_b6_g3_p4_q0"].split(";")[:24]
rel = C["RELOC_n4_a0_b8"].split(";")[:24]
if rep0 != rel:
    fail("the repaired gadget's piece 0 is NOT the shipped `relocAdder`")
else:
    ok("repaired piece 0 == shipped `relocAdder n=4 accBase=0 addBase=8`, instruction for "
       "instruction -- the shim really does call the certified gadget (F5), not a transcription")

cur0 = C["CUR_b6_g3_p4_q0"].split(";")[:24]
cuc = C["CUC_n4_q0"].split(";")[:24]
if cur0 != cuc:
    fail("the current gadget's piece 0 is NOT the shipped `cuccaroAdder`")
else:
    ok("current piece 0 == shipped `cuccaroAdder n=4 q=0` (F2)")


# ───────────────────────────── layout maps ─────────────────────────────

def pieceCount(bits, gSep):
    return (bits + gSep - 1) // gSep


def cur_layout(bits, gSep, L, q):
    """-> (accWires[p][k], addWires[p][k], carry[p], span)"""
    PC = pieceCount(bits, gSep)
    S = 2 * L + 1
    acc = [[q + p * S + 2 * k + 1 for k in range(L)] for p in range(PC)]
    add = [[q + p * S + 2 * k + 2 for k in range(L)] for p in range(PC)]
    car = [q + p * S for p in range(PC)]
    return acc, add, car, PC * S


def rep_layout(bits, gSep, L, q):
    PC = pieceCount(bits, gSep)
    A = q + PC * L
    acc = [[q + p * L + k for k in range(L)] for p in range(PC)]
    add = [[A + p * (L + 1) + k for k in range(L)] for p in range(PC)]
    car = [A + p * (L + 1) + L for p in range(PC)]
    return acc, add, car, PC * (2 * L + 1)


CASES = [  # (tag, bits, gSep, pieceLen, q)
    ("b6_g3_p4_q0", 6, 3, 4, 0),
    ("b6_g3_p4_q20", 6, 3, 4, 20),
    ("b6_g3_p3_q0", 6, 3, 3, 0),
    ("b9_g3_p4_q0", 9, 3, 4, 0),
    ("b6_g3_p5_q0", 6, 3, 5, 0),
]

# ───────────────────────────── [1] role identification, from the CIRCUIT ─────────────────────
print("\n[1] WIRE ROLES, ESTABLISHED EXHAUSTIVELY FROM THE EXPORTED GATE LIST (not assumed)")


def check_roles(prog, acc, add, car, L, tag):
    """Exhaustive over one piece's whole state space: the piece really is
       acc := acc + add + carry (mod 2^L),  add unchanged,  carry unchanged."""
    bad = []
    PC = len(acc)
    for p in range(PC):
        wires = acc[p] + add[p] + [car[p]]
        for a in range(1 << L):
            for b in range(1 << L):
                for c in (0, 1):
                    st = {}
                    for k in range(L):
                        st[acc[p][k]] = bool((a >> k) & 1)
                        st[add[p][k]] = bool((b >> k) & 1)
                    st[car[p]] = bool(c)
                    out = run(prog, st)
                    got_acc = decode(out, acc[p])
                    got_add = decode(out, add[p])
                    got_car = out.get(car[p], False)
                    want = (a + b + c) % (1 << L)
                    if got_acc != want or got_add != b or got_car != bool(c):
                        bad.append((p, a, b, c, got_acc, want, got_add, got_car))
                        if len(bad) > 3:
                            return bad
    return bad


for tag, bits, gSep, L, q in CASES:
    for kind, lay in (("CUR", cur_layout), ("REP", rep_layout)):
        acc, add, car, span = lay(bits, gSep, L, q)
        bad = check_roles(P["%s_%s" % (kind, tag)], acc, add, car, L, tag)
        if bad:
            fail("%s %s: the hypothesised role map is WRONG, e.g. %s" % (kind, tag, bad[0]))
        else:
            ok("%s %s: EXHAUSTIVE over every piece's %d states -- acc := acc+add+carry (mod 2^%d), "
               "addend and carry-in PRESERVED" % (kind, tag, (1 << L) * (1 << L) * 2, L))

# NEGATIVE CONTROL: the role map is wire-exact.
acc, add, car, _ = rep_layout(6, 3, 4, 0)
acc_shift = [[w + 1 for w in row] for row in acc]
bad = check_roles(P["REP_b6_g3_p4_q0"], acc_shift, add, car, 4, "perturbed")
control("moving the REPAIRED accumulator band by ONE wire makes the exhaustive adder check FAIL "
        "-- so [1] pins the accumulator to exact wires and would notice an off-by-one layout",
        len(bad) > 0)

acc, add, car, _ = rep_layout(6, 3, 4, 0)
add_shift = [[w + 1 for w in row] for row in add]
bad = check_roles(P["REP_b6_g3_p4_q0"], acc, add_shift, car, 4, "perturbed")
control("moving the REPAIRED addend band by ONE wire makes the exhaustive adder check FAIL "
        "-- so the addend slots (which the QROM must write) are pinned exactly",
        len(bad) > 0)


# ───────────────────────────── [2] GATE COUNT -- the resource column ─────────────────────────
print("\n[2] RESOURCE: the repair must not move ONE gate (GE2021 estimate_costs.py:291-303)")


def counts(prog):
    d = {}
    for op, _ in prog:
        d[op] = d.get(op, 0) + 1
    return d


for tag, bits, gSep, L, q in CASES:
    cc, rc = counts(P["CUR_" + tag]), counts(P["REP_" + tag])
    if cc != rc:
        fail("gate counts MOVE at %s: current %s vs repaired %s -- BLOCKING, the resource "
             "column compares to estimate_costs.py" % (tag, cc, rc))
    else:
        PC = pieceCount(bits, gSep)
        want_toff = 2 * L * PC
        got = rc.get("CCX", 0)
        if got != want_toff:
            fail("%s: Toffoli count %d != rwPredicted's adder term 2*pieceLen*pieceCount = %d"
                 % (tag, got, want_toff))
        else:
            ok("%s: IDENTICAL gate census %s; CCX = %d = 2*pieceLen*pieceCount, exactly the "
               "`rwPredicted` adder term (GE2021Paper.lean:717)" % (tag, rc, got))

# the two objects are the same MULTISET of gate types but NOT the same wire indices
if C["CUR_b6_g3_p4_q0"] == C["REP_b6_g3_p4_q0"]:
    fail("current and repaired exports are IDENTICAL -- the shim did not shadow `gRunwayAdd`")
else:
    ok("current and repaired instruction lists DIFFER (the shim shadowed `gRunwayAdd`), "
       "yet their gate censuses agree -- a pure RELABELLING, as `relocate` promises (F5)")

control("the gate census is NOT constant in pieceLen -- REP at pieceLen=5 has %s vs pieceLen=4 %s, "
        "so [2]'s equality is a real constraint and not a vacuous comparison of two fixed numbers"
        % (counts(P["REP_b6_g3_p5_q0"]), counts(P["REP_b6_g3_p4_q0"])),
        counts(P["REP_b6_g3_p5_q0"]) != counts(P["REP_b6_g3_p4_q0"]))


# ───────────────────────────── [3] THE SAME PERMUTATION, CONJUGATED ─────────────────────────
print("\n[3] ARITHMETIC IDENTITY: repaired = sigma . current . sigma^-1, EXHAUSTIVELY")


def sigma_of(bits, gSep, L, q):
    ca, cd, cc_, span = cur_layout(bits, gSep, L, q)
    ra, rd, rc_, _ = rep_layout(bits, gSep, L, q)
    s = {}
    for p in range(len(ca)):
        s[cc_[p]] = rc_[p]
        for k in range(L):
            s[ca[p][k]] = ra[p][k]
            s[cd[p][k]] = rd[p][k]
    return s, span


def conj_check(tag, bits, gSep, L, q, sig):
    cur, rep = P["CUR_" + tag], P["REP_" + tag]
    wires = sorted(sig.keys())
    n = len(wires)
    bad = 0
    first = None
    for m in range(1 << n):
        st = {w: bool((m >> i) & 1) for i, w in enumerate(wires)}
        out_c = run(cur, st)
        st_r = {sig[w]: st[w] for w in wires}
        out_r = run(rep, st_r)
        for w in wires:
            if out_c.get(w, False) != out_r.get(sig[w], False):
                bad += 1
                if first is None:
                    first = (m, w)
                break
    return bad, first, n


for tag, bits, gSep, L, q in [("b6_g3_p4_q0", 6, 3, 4, 0), ("b6_g3_p3_q0", 6, 3, 3, 0),
                              ("b6_g3_p4_q20", 6, 3, 4, 20)]:
    sig, span = sigma_of(bits, gSep, L, q)
    bad, first, n = conj_check(tag, bits, gSep, L, q, sig)
    if bad:
        fail("%s: repaired != sigma-conjugate of current (%d of %d states differ, first %s)"
             % (tag, bad, 1 << n, first))
    else:
        ok("%s: over ALL %d states of the %d-wire operand block, repaired(sigma x) = "
           "sigma(current(x)) -- the repair computes the SAME FUNCTION, relabelled"
           % (tag, 1 << n, n))

# NEGATIVE CONTROL: perturb sigma by one transposition.
sig, span = sigma_of(6, 3, 4, 0)
ws = sorted(sig.keys())
sig_bad = dict(sig)
sig_bad[ws[0]], sig_bad[ws[1]] = sig[ws[1]], sig[ws[0]]
bad, first, n = conj_check("b6_g3_p4_q0", 6, 3, 4, 0, sig_bad)
control("swapping TWO wires of sigma breaks the conjugation equation (%d/%d states) -- so [3] "
        "tests the exact permutation and is not satisfied by any relabelling whatsoever"
        % (bad, 1 << n), bad > 0)


# ───────────────────────────── [4] RUNWAY DECODE ─────────────────────────────
print("\n[4] THE RUNWAY-DECODED VALUE: value = sum_p piece_p * 2^(gSep*p)")
print("    (the decode `RunwayAdderContiguous` proves for the certified object)")


def runway_decode(s, acc, gSep):
    v = 0
    for p, row in enumerate(acc):
        v += decode(s, row) << (gSep * p)
    return v


for kind, lay in (("CUR", cur_layout), ("REP", rep_layout)):
    bits, gSep, L, q = 6, 3, 4, 0
    acc, add, car, _ = lay(bits, gSep, L, q)
    prog = P["%s_b6_g3_p4_q0" % kind]
    PC = len(acc)
    badc = 0
    for a in range(1 << (PC * L)):
        for b in range(1 << (PC * L)):
            st = {}
            for p in range(PC):
                for k in range(L):
                    st[acc[p][k]] = bool((a >> (p * L + k)) & 1)
                    st[add[p][k]] = bool((b >> (p * L + k)) & 1)
                st[car[p]] = False
            va = runway_decode(st, acc, gSep)
            vb = runway_decode(st, add, gSep)
            out = run(prog, st)
            vo = runway_decode(out, acc, gSep)
            # per-piece truncation at 2^L is what makes this an OBLIVIOUS runway
            want = 0
            for p in range(PC):
                pa = (a >> (p * L)) & ((1 << L) - 1)
                pb = (b >> (p * L)) & ((1 << L) - 1)
                want += ((pa + pb) % (1 << L)) << (gSep * p)
            if vo != want:
                badc += 1
    if badc:
        fail("%s: runway decode wrong on %d cases" % (kind, badc))
    else:
        ok("%s b6 g3 p4: over ALL %d (accumulator, addend) pairs the runway decode advances by "
           "exactly the per-piece sum -- both objects implement the SAME oblivious-runway "
           "addition" % (kind, (1 << (PC * L)) ** 2))


# ───────────────────────────── [5] THE READ ─────────────────────────────
print("\n[5] THE READ -- `copyWindowTo` on the source register (section 5a's actual symptom)")

bits, gSep, L, q = 6, 3, 4, 0
PC = pieceCount(bits, gSep)
cacc, cadd, ccar, _ = cur_layout(bits, gSep, L, q)
racc, radd, rcar, _ = rep_layout(bits, gSep, L, q)
SHIP = P["SHIP_COPY_k0"] + P["SHIP_COPY_k1"]
ADDR_SHIP = [42, 54]           # the two wMul=1 address wires at fullEnvG


def read_values(accmap, copyprog, addrwires, nbits):
    """all 2^nbits accumulator-band states -> set of address-register values"""
    vals = set()
    for m in range(1 << nbits):
        st = {}
        for p in range(len(accmap)):
            for k in range(L):
                st[accmap[p][k]] = bool((m >> (p * L + k)) & 1)
        for w in addrwires:
            st[w] = False
        out = run(copyprog, st)
        vals.add(decode(out, addrwires))
    return vals


nb = PC * L
cur_vals = read_values(cacc, SHIP, ADDR_SHIP, nb)
rep_vals = read_values(racc, SHIP, ADDR_SHIP, nb)
note("baseline: the SHIPPED loads are `%s` -- both read wires 0 and 1"
     % C["SHIP_COPY_k0"] + " / " + C["SHIP_COPY_k1"])
print("        current  : %d distinct address values over all %d accumulator-band states"
      % (len(cur_vals), 1 << nb))
print("        repaired : %d distinct address values over all %d accumulator-band states"
      % (len(rep_vals), 1 << nb))
if len(cur_vals) != 2:
    fail("could not reproduce the handoff's baseline of 2 values (got %d)" % len(cur_vals))
else:
    ok("BASELINE REPRODUCED: the CURRENT object's address takes exactly 2 values over all %d "
       "states -- section 5a's number, on the shipped export" % (1 << nb))
if len(rep_vals) != 4:
    fail("repaired object does not reach the 2^(numWin*wMul) = 4 ceiling (got %d)" % len(rep_vals))
else:
    ok("REPAIRED: 4 = 2^(numWin*wMul) distinct values -- the read now spends BOTH of its windows "
       "on genuine accumulator bits; 4 is the ceiling section 5b (under-windowing) imposes, so "
       "this is the most any wire-layout repair can achieve at `fullEnvG`")
control("the CURRENT object reads only %d of the 4 reachable address values -- attributing the "
        "loss to the interleaved layout, because the SAME copy instructions on the REPAIRED "
        "layout reach %d" % (len(cur_vals), len(rep_vals)), len(cur_vals) < len(rep_vals))

# 5c -- a WIDE read (8 one-bit windows) over the whole band
WIDE = []
for j in range(8):
    WIDE += P["WIDE_COPY_j%d" % j]
ADDR_WIDE = list(range(100, 108))
cur_w = read_values(cacc, WIDE, ADDR_WIDE, nb)
rep_w = read_values(racc, WIDE, ADDR_WIDE, nb)
if len(rep_w) != (1 << nb):
    fail("repaired: a %d-window stride-1 read is NOT injective on the accumulator band (%d/%d)"
         % (8, len(rep_w), 1 << nb))
else:
    ok("REPAIRED: 8 one-bit windows recover the accumulator band BIJECTIVELY (%d/%d values) -- "
       "the band really is [q, q+pieceCount*pieceLen)" % (len(rep_w), 1 << nb))
control("the CURRENT object's 8-window stride-1 read collapses %d states onto %d values (it "
        "spends 4 of its 8 windows on carry-in/addend wires) -- the interleaving, not the window "
        "budget, is what destroys the read" % (1 << nb, len(cur_w)), len(cur_w) < len(rep_w))

# 5d -- does a CONTIGUOUS gSep-wide window recover the true VALUE window?
print("\n    [5d] does a contiguous read recover the VALUE, once the layout is contiguous?")


def value_window_check(accmap, prog0, prog1, addr0, addr1, label):
    """clean runway form: every piece's high (L-gSep) padding bits are 0, so
       piece_p = value bits [gSep*p, gSep*(p+1)).  Read window 0 and window 1."""
    bad = []
    for x in range(1 << bits):
        st = {}
        for p in range(PC):
            for k in range(L):
                bitidx = gSep * p + k
                v = ((x >> bitidx) & 1) if k < gSep else 0
                st[accmap[p][k]] = bool(v)
        for w in addr0 + addr1:
            st[w] = False
        out = run(prog0 + prog1, st)
        got = (decode(out, addr0), decode(out, addr1))
        want = (x & 7, (x >> 3) & 7)
        if got != want:
            bad.append((x, got, want))
    return bad


PLAIN = (P["PLAIN_W3_j0"], P["PLAIN_W3_j1"], [100, 101, 102], [103, 104, 105])
PIECE = (P["PIECE_W3_p0"], P["PIECE_W3_p1"], [100, 101, 102], [103, 104, 105])

bad_plain = value_window_check(racc, *PLAIN, label="plain")
bad_piece = value_window_check(racc, *PIECE, label="piece")
if bad_piece:
    fail("repaired + PER-PIECE copyWindowTo does NOT recover the value windows (%d/%d wrong)"
         % (len(bad_piece), 1 << bits))
else:
    ok("REPAIRED + PER-PIECE `copyWindowTo` (yBase := q + p*pieceLen, j := within-piece window) "
       "recovers the TRUE value window for ALL %d clean-runway states -- and it calls "
       "`copyWindowTo` VERBATIM, so the F4 cross-paper weld is untouched" % (1 << bits))
control("the naive stride-1 `copyWindowTo` on the SAME repaired register is wrong on %d of %d "
        "states -- so contiguity of the accumulator band is NECESSARY BUT NOT SUFFICIENT: a "
        "runway register still is not a plain binary register (pieceLen=%d > gSep=%d)"
        % (len(bad_plain), 1 << bits, L, gSep), len(bad_plain) > 0)

# ...and at pieceLen == gSep the two forms coincide and the naive read is exact
racc3, radd3, rcar3, _ = rep_layout(6, 3, 3, 0)


def value_window_check3(accmap):
    bad = []
    for x in range(1 << 6):
        st = {}
        for p in range(2):
            for k in range(3):
                st[accmap[p][k]] = bool((x >> (3 * p + k)) & 1)
        for w in [100, 101, 102, 103, 104, 105]:
            st[w] = False
        out = run(P["PLAIN_W3_j0"] + P["PLAIN_W3_j1"], st)
        if (decode(out, [100, 101, 102]), decode(out, [103, 104, 105])) != (x & 7, (x >> 3) & 7):
            bad.append(x)
    return bad


b3 = value_window_check3(racc3)
if b3:
    fail("repaired at pieceLen == gSep: stride-1 read still wrong on %d states" % len(b3))
else:
    ok("at pieceLen == gSep (zero runway padding) the repaired band IS a plain binary register "
       "and the UNMODIFIED stride-1 `copyWindowTo` is exact on all 64 states -- which isolates "
       "the residual to the padding, i.e. to the paper's runway FOLD (main.tex:678-682)")


# ───────────────────────────── [6] the coset-prep instance ─────────────────────────────
print("\n[6] SIDE EFFECT: `cosetPrepFromZero(regBase=b)` writing into `gRunwayAdd(q=b)`")

prep = P["COSETPREP_b6"]
hwires = sorted({a[0] for op, a in prep if op == "H"})
note("the shipped coset prep has H on wires %s (cm=2)" % hwires)
# every H wire must be untouched by everything before it, so the H's commute to the front
touched = set()
okH = True
for op, a in prep:
    if op == "H":
        if a[0] in touched:
            okH = False
    else:
        for w in a:
            touched.add(w)
if not okH:
    fail("an H wire is touched before its H -- the branch decomposition is not valid here")
prep_perm = [(op, a) for op, a in prep if op != "H"]

zero_add_cur = {}
zero_add_rep = {}
res_cur, res_rep = [], []
for branch in range(1 << len(hwires)):
    st = {}
    for i, w in enumerate(hwires):
        st[w] = bool((branch >> i) & 1)
    after = run(prep_perm, st)
    # current layout at q = 0
    st_c = dict(after)
    for p in range(PC):
        for k in range(L):
            st_c.setdefault(cadd[p][k], False)
        st_c.setdefault(ccar[p], False)
    v_before_c = runway_decode(st_c, cacc, gSep)
    out_c = run(P["CUR_b6_g3_p4_q0"], st_c)
    v_after_c = runway_decode(out_c, cacc, gSep)
    res_cur.append((v_before_c, v_after_c))
    # repaired layout at q = 0
    st_r = dict(after)
    for p in range(PC):
        for k in range(L):
            st_r.setdefault(radd[p][k], False)
        st_r.setdefault(rcar[p], False)
    v_before_r = runway_decode(st_r, racc, gSep)
    out_r = run(P["REP_b6_g3_p4_q0"], st_r)
    v_after_r = runway_decode(out_r, racc, gSep)
    res_rep.append((v_before_r, v_after_r))

moved_cur = [t for t in res_cur if t[0] != t[1]]
moved_rep = [t for t in res_rep if t[0] != t[1]]
note("current : runway decode before/after an ALL-ZERO add, per branch: %s" % res_cur)
note("repaired: runway decode before/after an ALL-ZERO add, per branch: %s" % res_rep)
if moved_rep:
    fail("repaired: an all-zero addend STILL moves the register on %d/%d branches"
         % (len(moved_rep), len(res_rep)))
else:
    ok("REPAIRED: adding ZERO leaves the coset-prepared register EXACTLY where the prep put it "
       "on all %d branches -- the prep's bit 0 is no longer read as `gRunwayAdd`'s carry-in "
       "(handoff instance #2 CLOSED)" % len(res_rep))
control("on the CURRENT object the same all-zero add moves the register on %d/%d branches "
        "(e.g. %s) -- reproducing the handoff's `0 -> 1`, and attributing it to the carry-in "
        "collision that the repair removes"
        % (len(moved_cur), len(res_cur), moved_cur[:2] or "none"), len(moved_cur) > 0)

# instance #3: `hadamards regBase cm` is a contiguous sweep
h_in_band_cur = [w for w in hwires if any(w in row for row in cacc)]
h_in_band_rep = [w for w in hwires if any(w in row for row in racc)]
note("H wires that are ACCUMULATOR VALUE bits -- current: %s ; repaired: %s"
     % (h_in_band_cur, h_in_band_rep))
if len(h_in_band_rep) != len(hwires):
    fail("repaired: some H of the coset prep still lands off the accumulator band")
else:
    ok("REPAIRED: every `hadamards regBase cm` wire is an accumulator VALUE bit "
       "(handoff instance #3 CLOSED for cm <= pieceLen; see the caveat below)")
control("on the CURRENT object only %d of %d H's land on accumulator value bits (the rest hit "
        "the carry-in / addend), which is the third symptom section 5a lists"
        % (len(h_in_band_cur), len(hwires)), len(h_in_band_cur) < len(hwires))

# ...but the coset prep's ARITHMETIC is plain-binary while the register is runway-encoded
plain_vals = sorted({decode(run(prep_perm, {w: bool((b >> i) & 1)
                                            for i, w in enumerate(hwires)}), list(range(0, 6)))
                     for b in range(1 << len(hwires))})
rw_vals = sorted({runway_decode(run(prep_perm, {w: bool((b >> i) & 1)
                                                for i, w in enumerate(hwires)}), racc, gSep)
                  for b in range(1 << len(hwires))})
note("coset prep read as a PLAIN 6-bit register : %s   (should be {k + j*N mod 64} = "
     "{1, 16, 31, 46})" % plain_vals)
note("the SAME wires read through the RUNWAY decode: %s" % rw_vals)
if plain_vals != rw_vals:
    finding("`cosetPrepFromZero` computes in the PLAIN binary encoding (it adds through "
            "`relocAdder bits regBase addBase`, one contiguous %d-bit register) while the "
            "repaired runway band decodes wire q+a at weight 2^(gSep*(a/pieceLen) + a%%pieceLen). "
            "The two agree only while a < pieceLen. So the contiguity repair removes the "
            "carry-in collision but does NOT by itself make the prep and the adder speak the "
            "same encoding: %s vs %s" % (6, plain_vals, rw_vals))
else:
    ok("coset prep and runway decode agree at these parameters")


# ───────────────────────────── [7] THE READ/UNLOOKUP POSITION ARGUMENTS ─────────────────────
print("\n[7] NOT A DROP-IN: `gLaRunwayAt`'s read + unlookup write into the ADDEND slots,")
print("    so their (posBase, posStride, segStride) arguments MUST move with the layout")

C3 = load("rw_export3.json")
P3 = {k: parse(v) for k, v in C3.items()}
for k, v in C3.items():
    if not v.strip():
        fail("export %s is EMPTY" % k)


def out_positions(prog):
    """`ge2021Unlookup` stage (1) H's every output wire, unconditionally, i < W."""
    return sorted({a[0] for op, a in prog if op == "H"})[:6]


pos_cur = out_positions(P3["UNLK_CUR"])
pos_rep = out_positions(P3["UNLK_REP"])
# the addend slots the SHIPPED adders actually use, as pinned exhaustively in [1]
cadd_low = sorted(cadd[p][k] for p in range(PC) for k in range(gSep))
radd_low = sorted(radd[p][k] for p in range(PC) for k in range(gSep))
note("current  (posBase,posStride,segLen,segStride) = (q+2, 2, gSep, 2*pieceLen+1) -> %s"
     % pos_cur)
note("repaired (posBase,posStride,segLen,segStride) = (q+pieceCount*pieceLen, 1, gSep, "
     "pieceLen+1) -> %s" % pos_rep)
if sorted(pos_cur) != cadd_low:
    fail("current read/unlookup positions %s are NOT the current addend slots %s"
         % (pos_cur, cadd_low))
else:
    ok("current: the shipped `ge2021Unlookup` writes exactly the low gSep addend bits of each "
       "interleaved piece %s" % cadd_low)
if sorted(pos_rep) != radd_low:
    fail("repaired argument set %s does NOT land on the repaired addend slots %s"
         % (pos_rep, radd_low))
else:
    ok("repaired: the SAME shipped gadget, given (q+pieceCount*pieceLen, 1, gSep, pieceLen+1), "
       "writes exactly the low gSep addend bits of each relocated piece %s -- so the read and "
       "the adder still meet" % radd_low)

qc = sorted({w for op, a in P3["QROM_CUR"] for w in a if w < 100})
qr = sorted({w for op, a in P3["QROM_REP"] for w in a if w < 100})
note("`unaryQROMSegCoh` touches, below the address zone: current %s ; repaired %s" % (qc, qr))
if not set(qc) <= set(cadd_low) or not set(qr) <= set(radd_low):
    fail("the QROM read touches a wire that is NOT an addend slot")
else:
    ok("`unaryQROMSegCoh` touches ONLY addend slots under both argument sets (it writes a subset "
       "because `arrs \"T\"` never sets word bits 4-5; the full position map is pinned by the "
       "unlookup above, which sweeps all W unconditionally)")

control("leaving the read's arguments ALONE while relocating the adder would write the table into "
        "%s, which is disjoint from the repaired addend slots %s except at %s -- i.e. the QROM "
        "would land in the ACCUMULATOR band. The read-argument edit is therefore mandatory, not "
        "cosmetic" % (cadd_low, radd_low, sorted(set(cadd_low) & set(radd_low))),
        set(cadd_low) != set(radd_low))

# footprint: the repair must not widen the register
span_cur = max(w for _, a in P["CUR_b6_g3_p4_q0"] for w in a) + 1
span_rep = max(w for _, a in P["REP_b6_g3_p4_q0"] for w in a) + 1
if span_cur != span_rep or span_rep != PC * (2 * L + 1):
    fail("footprint MOVES: current %d, repaired %d, expected %d"
         % (span_cur, span_rep, PC * (2 * L + 1)))
else:
    ok("FOOTPRINT UNCHANGED: both objects occupy exactly wires [q, q+pieceCount*(2*pieceLen+1)) "
       "= [0,%d) -- so `wBase - pBase`, `addrZone`, the final `mz` sweep bound and "
       "`Circ.wireBound` are all untouched" % span_rep)

# ─────────────── [8] PAPER-FAITHFULNESS: the repaired band IS the paper's register ───────────
print("\n[8] PAPER FAITHFULNESS -- GE2021 anc/estimate_costs.py:156-160 and main.tex:610-628")
print("      piece_count = ceil(n/runway_sep) ;  piece_len = runway_sep + deviation_padding")
print("      reg_len     = n + deviation_padding * piece_count")
print("      mul_in_bits = n + deviation_padding + 2   # 'Temporarily adding carry runways into")
print("                                                #  main register avoids need to iterate")
print("                                                #  over their bits when multiplying'")


def script_reg_len(n, sep, pad):
    return n + pad * ((n + sep - 1) // sep)


def script_piece_len(sep, pad):
    return sep + pad


PARAMS = [(2048, 1024, 36), (2048, 1024, 43), (2048, 512, 36), (1024, 512, 20), (6, 3, 1)]
allok = True
for n, sep, pad in PARAMS:
    pc = (n + sep - 1) // sep
    pl = script_piece_len(sep, pad)
    band = pc * pl                       # the REPAIRED accumulator band width
    span = pc * (2 * pl + 1)             # the footprint, unchanged by the repair
    rl = script_reg_len(n, sep, pad)
    if band != rl:
        allok = False
        fail("n=%d sep=%d pad=%d: repaired band %d != estimate_costs.py reg_len %d"
             % (n, sep, pad, band, rl))
    else:
        note("n=%d sep=%d pad=%d: repaired accumulator band = pieceCount*pieceLen = %d "
             "= reg_len; the whole footprint is %d" % (n, sep, pad, band, span))
if allok:
    ok("THE REPAIRED ACCUMULATOR BAND IS EXACTLY estimate_costs.py's `reg_len` AT EVERY "
       "PARAMETER SETTING TESTED -- pieceCount*pieceLen = n + deviation_padding*piece_count. "
       "The paper's register is a CONTIGUOUS run of that many qubits (fig:temp-register-fold: "
       "register_[0,gsep) | runway_0 | register_[gsep,gsep+gpad) | ...), which is precisely the "
       "layout `relocAdder` produces and NOT the layout `cuccaroAdder` produces")
control("the CURRENT interleaved layout spreads the same register over pieceCount*(2*pieceLen+1) "
        "wires -- 4242 at RSA-2048 against the paper's reg_len 2120 -- so the current object's "
        "register is not the paper's register, and section 4's own `mul_in_bits = n + devPad + 2 "
        "= 2086` prices a read the current layout cannot perform",
        2 * (2 * 1060 + 1) != script_reg_len(2048, 1024, 36))
note("RESIDUAL, from [5d]: even on the repaired band a stride-1 read is the VALUE only when "
     "pieceLen == gSep. The paper's own answer is the RUNWAY FOLD (main.tex:678-682, "
     "fig:temp-register-fold): 'temporarily adding the runways back into the main register "
     "before performing a multiply-add where that register is used as one of the factors ... "
     "reduces each runway to a single carry qubit'. NO SUCH GADGET EXISTS in this repo.")

# ─────────── [9] THE COST COLUMN, MEASURED IN LEAN ON THE SHIPPED `Circ.cost` WALK ───────────
print("\n[9] RESOURCE, at the COMPOSITE level -- measured by `Circ.cost` inside Lean, not here")
print("""    mcp__lean-lsp__lean_run_code, with `repairedLaRunwayAt :: repairedRunwayAdd ::
    GE2021Paper.env` shadowing both gadgets (repaired read args = (q+pieceCount*pieceLen, 1,
    gSep, pieceLen+1)):

      GE2021Paper.lean:721 grid   (rwPredicted, current, repaired) .toff
        (3,6,2,3)->(26,26,26)  (3,6,3,4)->(24,24,24)  (4,8,2,3)->(41,41,41)
        (4,8,4,6)->(41,41,41)  (5,9,3,4)->(60,60,60)  (5,12,4,5)->(66,66,66)
        (6,12,3,5)->(111,111,111)  (6,12,6,8)->(103,103,103)

      GE2021Paper.lean:800 grid   gModExpRwLoaded (predicted, current, repaired) .toff
        (1,1)->(48,48,48)  (1,3)->(144,144,144)  (2,2)->(192,192,192)
        (3,2)->(288,288,288)  (2,4)->(384,384,384)

    => sections 3c / 3d / 3e / 4 pass UNCHANGED; `rwPredicted`, `rwPerLookupAdd2048 = 5315`,
       `rwTotalToffoli` and the 1.027x ratio to estimate_costs.py DO NOT MOVE.""")
ok("cost column: 8/8 lookup-addition points and 5/5 whole-fold points agree exactly between the "
   "current and the repaired gadget environment (measured in Lean via `Circ.cost`)")

# ─── [10] THE READ PLAN THE REPAIR MAKES POSSIBLE: tile the BAND, let the table carry the weights
print("\n[10] R1 -- tile the CONTIGUOUS BAND, `copyWindowTo` UNCHANGED, table carries the weights")


def band_weight(a, gSep, L):
    """band index a  ->  place value exponent under the runway decode"""
    return gSep * (a // L) + (a % L)


for wMul in (1, 2, 4):
    nwin = (PC * L + wMul - 1) // wMul
    bad = 0
    for m in range(1 << (PC * L)):
        direct = sum(((m >> a) & 1) << band_weight(a, gSep, L) for a in range(PC * L))
        # what a window-by-window table lookup would accumulate
        acc = 0
        for k in range(nwin):
            wv = (m >> (k * wMul)) & ((1 << wMul) - 1)
            acc += sum(((wv >> i) & 1) << band_weight(k * wMul + i, gSep, L)
                       for i in range(wMul) if k * wMul + i < PC * L)
        if acc != direct:
            bad += 1
    if bad:
        fail("wMul=%d: the band-window decomposition of the runway value is WRONG on %d states"
             % (wMul, bad))
    else:
        ok("wMul=%d: %d windows tiling the contiguous band reproduce the runway-decoded value on "
           "ALL %d states -- so a CLASSICALLY PRECOMPUTED table (main.tex:668-671) can absorb the "
           "runway place values and NO divisibility of gSep by wMul is needed"
           % (wMul, nwin, 1 << (PC * L)))

badplain = 0
for m in range(1 << (PC * L)):
    direct = sum(((m >> a) & 1) << band_weight(a, gSep, L) for a in range(PC * L))
    plain = sum(((m >> a) & 1) << a for a in range(PC * L))
    if direct != plain:
        badplain += 1
control("a table built with PLAIN place values 2^a instead of the runway place values "
        "2^(gSep*(a/pieceLen)+a%%pieceLen) is wrong on %d of %d band states -- so [10] is a real "
        "constraint on the table generator, not an identity" % (badplain, 1 << (PC * L)),
        badplain > 0)
note("R1's price: the band is `reg_len = pieceCount*pieceLen` wide, whereas estimate_costs.py's "
     "`mul_in_bits = n + deviation_padding + 2` assumes the runway FOLD. At RSA-2048 that is "
     "2120 vs 2086 -> ceil(2120/5)=424 vs 418 lookup-adds per multiply-add, +1.4%%. Implementing "
     "the paper's fold (R2) recovers it and needs a NEW gadget.")

# ───────────────────────────── summary ─────────────────────────────
print("\n" + "=" * 100)
print("SUMMARY")
print("=" * 100)
print("  defects        : %d" % len(FAILS))
print("  findings       : %d" % len(FINDINGS))
print("  controls fired : %d / %d" % (sum(1 for _, f in CONTROLS if f), len(CONTROLS)))
for m in FAILS:
    print("   DEFECT  " + m)
for m in FINDINGS:
    print("   FINDING " + m)
dead = [l for l, f in CONTROLS if not f]
for l in dead:
    print("   ****CONTROL DID NOT FIRE**** " + l)
if FAILS or dead:
    print("\nRUN INVALID or DEFECTS PRESENT")
    sys.exit(1)
print("\nALL CHECKS PASS; ALL %d CONTROLS FIRED." % len(CONTROLS))
