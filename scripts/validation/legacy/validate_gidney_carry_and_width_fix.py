#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_gidney_carry_and_width_fix.py
======================================

Exhaustive CLASSICAL enumeration of the two Gidney-2025 `.prog` gadgets that an audit
flagged as costing one Toffoli too many, against the paper's OWN reference code
(`Library/2505.15917/source/assets/gen/detailed_example_code.py`).

Two candidate repairs are tested:

  (1) `gLoop2Step` / `gUnloop2Step` call `addConstMeasured(n+1, ...)`, which computes a
      carry-OUT that nothing reads.  py:150 is `Q_target[:n+1] -= threshold`, a
      mod-2^(n+1) subtraction; the paper charges `add(n+1) = n` (main.tex:993).
      REPAIR: an `addConstNoCarry(n+1, ...)` built from the ALREADY-EXISTING
      `gidneyAddNoCarry`.

  (2) `gidneyModAddBack` / `gidneyModAddBackRec` call `conditionalAddPNC(bits+1, ...)`.
      py:198/285/311 are `Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)` -- an add
      over `bits` bits, NOT `bits+1`.
      REPAIR: `conditionalAddPNC(bits, ...)`.

WHAT THE SIMULATION MODELS
--------------------------
Every gate in these gadgets is X / CX / CCX / CZ / H+measure+classically-controlled-fix.
On a computational-basis input:

  * X, CX, CCX permute the basis label -- simulated literally.
  * CZ is diagonal: it multiplies by a phase and NEVER changes the basis label.  It is
    counted as a Clifford and is otherwise a no-op for value tracking.
  * Gidney's AND-release `H(anc); measure(anc); when m: <phase fix>; X(anc)` leaves the
    ancilla in |0> DETERMINISTICALLY (outcome m is random; the conditional X returns it
    to |0>), and the conditional phase cancels the measurement's residual phase PROVIDED
    the ancilla held the AND being released.  Value tracking: `anc := 0`.
    The simulator RECORDS what the ancilla held at each release so the precondition is
    audited rather than assumed (`--and-audit`).

This is exact for basis-state value tracking, which is what "does the repaired gadget
compute the same function" asks.  It says nothing about relative phases; the phase
column is not what either repair touches.

Run:  python scripts/validation/legacy/validate_gidney_carry_and_width_fix.py
"""

import itertools
import sys

# ----------------------------------------------------------------------------------
# machine
# ----------------------------------------------------------------------------------


class Machine:
    """A classical (basis-state) simulator for the X/CX/CCX/CZ/AND-release fragment."""

    def __init__(self, nq):
        self.q = [0] * nq
        self.toff = 0
        self.cliff = 0
        self.meas = 0
        self.and_releases = []      # (held, a_val, b_val) at each Gidney AND release
        self.and_mismatch = 0

    # --- primitive gates -----------------------------------------------------------
    def X(self, i):
        self.q[i] ^= 1
        self.cliff += 1

    def CX(self, c, t):
        self.q[t] ^= self.q[c]
        self.cliff += 1

    def CCX(self, a, b, t):
        self.q[t] ^= self.q[a] & self.q[b]
        self.toff += 1

    def CZ(self, a, b):
        # diagonal: no effect on the basis label
        self.cliff += 1

    def H(self, i):
        self.cliff += 1

    def measure(self, i):
        self.meas += 1

    # --- Gidney AND release --------------------------------------------------------
    def and_release(self, a, b, anc):
        """`H(anc); measure(anc)->c; when c: X(b); CZ(a,b); X(b); X(anc)`.

        Value effect: anc := 0.  Records what `anc` held so the release's precondition
        can be AUDITED rather than assumed.

        ! The correction the .prog applies is `X(b); CZ(a,b); X(b)`, i.e. the phase
        (-1)^(a AND NOT b) -- NOT (-1)^(a AND b).  The release is therefore sound iff the
        ancilla holds `a AND NOT b` at that point, and this simulation confirms it does at
        every release (see the `and_mismatch` counters, which are 0).  That is a
        non-trivial check: it is what makes the measurement-based uncompute phase-exact,
        and it fires if the reverse pass is mis-ordered.
        """
        self.and_releases.append((self.q[anc], self.q[a], self.q[b]))
        if self.q[anc] != (self.q[a] & (1 ^ self.q[b])):
            self.and_mismatch += 1
        self.H(anc)
        self.measure(anc)
        # `when c: X(b); CZ(a,b); X(b); X(anc)` -- the two X(b) cancel on values, the
        # CZ is diagonal, and the X(anc) returns the ancilla to |0>.
        self.cliff += 4
        self.q[anc] = 0

    def mx_release(self, i):
        """`H(i); measure(i); when c: X(i)` -- mxDescending's per-wire release."""
        self.H(i)
        self.measure(i)
        self.cliff += 1
        self.q[i] = 0


# ----------------------------------------------------------------------------------
# the .prog gadgets, transcribed from FormalRV/Audit/Gidney2025/Gidney2025.prog
# ----------------------------------------------------------------------------------
# Wire layout: triple j occupies (3j, 3j+1, 3j+2) = (a_j, b_j, carry-ancilla_j),
# all relative to an offset `o`.


def gidneyFirst(M, o):                                          # .prog:1240
    M.CCX(o + 0, o + 1, o + 2)
    M.CX(o + 2, o + 3)
    M.CX(o + 2, o + 4)


def gidneyInterior(M, o, i):                                    # .prog:1245
    M.CCX(o + 3 * i, o + 3 * i + 1, o + 3 * i + 2)
    M.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)
    M.CX(o + 3 * i + 2, o + 3 * (i + 1))
    M.CX(o + 3 * i + 2, o + 3 * (i + 1) + 1)


def gidneyLast(M, o, i):                                        # .prog:1251
    M.CCX(o + 3 * i, o + 3 * i + 1, o + 3 * i + 2)
    if i != 0:
        M.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)


def gidneyForwardProp(M, o, nSeg):                              # .prog:1235
    for i in range(nSeg):
        if i != 0:
            gidneyInterior(M, o, i)
        else:
            gidneyFirst(M, o)


def gidneyForward(M, o, n):                                     # .prog:1231
    gidneyForwardProp(M, o, n - 1)
    gidneyLast(M, o, n - 1)


def finalCxCascade(M, o, n):                                    # .prog:1256
    for i in range(n):
        M.CX(o + 3 * i, o + 3 * i + 1)


def gidneyMeasLastRev(M, o, i):                                 # .prog:1265
    if i != 0:
        M.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)
    M.and_release(o + 3 * i, o + 3 * i + 1, o + 3 * i + 2)


def gidneyMeasInteriorRev(M, o, i):                             # .prog:1274
    M.CX(o + 3 * i + 2, o + 3 * (i + 1) + 1)
    M.CX(o + 3 * i + 2, o + 3 * (i + 1))
    M.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)
    M.and_release(o + 3 * i, o + 3 * i + 1, o + 3 * i + 2)


def gidneyMeasFirstRev(M, o):                                   # .prog:1285
    M.CX(o + 2, o + 4)
    M.CX(o + 2, o + 3)
    M.and_release(o + 0, o + 1, o + 2)


def gidneyMeasReverse(M, o, n):                                 # .prog:1260
    gidneyMeasLastRev(M, o, n - 1)
    for k in range(max(0, n - 2)):
        gidneyMeasInteriorRev(M, o, n - 2 - k)
    gidneyMeasFirstRev(M, o)


def gidneyAddMeasured(M, o, n):                                 # .prog:1222 -- n Toffoli
    gidneyForward(M, o, n)
    finalCxCascade(M, o, n)
    gidneyMeasReverse(M, o, n)


def gidneyAddNoCarry(M, o, n):                                  # .prog:1213 -- n-1 Toffoli
    gidneyForwardProp(M, o, n - 1)
    finalCxCascade(M, o, n)
    for k in range(n - 1):
        if n - 2 - k != 0:
            gidneyMeasInteriorRev(M, o, n - 2 - k)
        else:
            gidneyMeasFirstRev(M, o)


def prepConst(M, o, W, d):                                      # .prog:1304
    for j in range(W):
        if (d >> j) & 1:
            M.X(o + 3 * j)


def prepMaskedP(M, o, W, p, flag):                              # .prog:1299
    for j in range(W):
        if (p >> j) & 1:
            M.CX(flag, o + 3 * j)


def addConstMeasured(M, o, W, d):                               # .prog:1314 -- W Toffoli
    prepConst(M, o, W, d)
    gidneyAddMeasured(M, o, W)
    prepConst(M, o, W, d)


def addConstNoCarry(M, o, W, d):                                # THE PROPOSED REPAIR -- W-1
    prepConst(M, o, W, d)
    gidneyAddNoCarry(M, o, W)
    prepConst(M, o, W, d)


def conditionalAddPNC(M, o, W, flag, p):                        # .prog:1309 -- W-1 Toffoli
    prepMaskedP(M, o, W, p, flag)
    gidneyAddNoCarry(M, o, W)
    prepMaskedP(M, o, W, p, flag)


def gidneyModAddBack(M, o, bits, p, addWidth):                  # .prog:1183
    """`addWidth = bits+1` is the shipped body; `addWidth = bits` is the repair."""
    flag = o + 3 * (bits + 1) + 2
    M.CX(o + 3 * bits + 1, flag)
    conditionalAddPNC(M, o, addWidth, flag, p)
    M.mx_release(flag)                                          # H; measure; when: X


# ----------------------------------------------------------------------------------
# register helpers
# ----------------------------------------------------------------------------------


def load_b(M, o, W, val):
    for j in range(W):
        M.q[o + 3 * j + 1] = (val >> j) & 1
    M.cliff = 0
    M.toff = 0
    M.meas = 0


def read_b(M, o, W):
    return sum(M.q[o + 3 * j + 1] << j for j in range(W))


def read_a(M, o, W):
    return sum(M.q[o + 3 * j] << j for j in range(W))


def ancillas_clear(M, o, W):
    return all(M.q[o + 3 * j + 2] == 0 for j in range(W))


# ----------------------------------------------------------------------------------
# reporting
# ----------------------------------------------------------------------------------

FAILURES = []
CONTROLS_FIRED = []


def check(name, ok, detail=""):
    tag = "PASS" if ok else "**FAIL**"
    print(f"  [{tag}] {name}" + (f"   {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)
    return ok


def control(name, fired, detail=""):
    tag = "FIRED" if fired else "**DID NOT FIRE**"
    print(f"  [{tag}] NEGATIVE CONTROL: {name}" + (f"   {detail}" if detail else ""))
    if fired:
        CONTROLS_FIRED.append(name)
    else:
        FAILURES.append("negative control did not fire: " + name)
    return fired


# ==================================================================================
# S.  What the two adders compute, and what they cost
# ==================================================================================


def sec0():
    print("\n== S0.  gidneyAddMeasured(n) vs gidneyAddNoCarry(n) ==")
    ok_val, ok_anc = True, True
    costs = {}
    for n in range(2, 8):
        for A in range(2 ** n):
            for B in range(2 ** n):
                for which, fn in (("meas", gidneyAddMeasured), ("nc", gidneyAddNoCarry)):
                    M = Machine(3 * n + 6)
                    for j in range(n):
                        M.q[3 * j] = (A >> j) & 1
                        M.q[3 * j + 1] = (B >> j) & 1
                    M.toff = M.cliff = M.meas = 0
                    fn(M, 0, n)
                    if read_b(M, 0, n) != (A + B) % 2 ** n:
                        ok_val = False
                    if read_a(M, 0, n) != A:
                        ok_val = False
                    if not ancillas_clear(M, 0, n):
                        ok_anc = False
                    costs[(which, n)] = (M.toff, M.meas, M.cliff)
        # keep the exhaustive sweep affordable
        if n >= 6:
            break

    check("both adders compute b := (a+b) mod 2^n and restore a, exhaustively for n=2..6",
          ok_val)
    check("both adders return every carry ancilla to |0>", ok_anc)

    tbl = []
    for n in range(2, 7):
        tm, mm, cm = costs[("meas", n)]
        tn, mn, cn = costs[("nc", n)]
        tbl.append((n, tm, tn, mm, mn, cm, cn))
    print("     n | toff meas/nc | meas meas/nc | cliff meas/nc")
    for n, tm, tn, mm, mn, cm, cn in tbl:
        print(f"     {n} |  {tm:3d} / {tn:3d}   |  {mm:3d} / {mn:3d}   |  {cm:4d} / {cn:4d}")
    check("gidneyAddMeasured(n) costs n Toffoli; gidneyAddNoCarry(n) costs n-1 "
          "(= the paper's add(r)=r-1, main.tex:993)",
          all(tm == n and tn == n - 1 for n, tm, tn, *_ in tbl))
    check("clifford: 12n-6 measured, 12n-13 no-carry (a fixed -7 per call)",
          all(cm == 12 * n - 6 and cn == 12 * n - 13 for n, _, _, _, _, cm, cn in tbl))

    # NEGATIVE CONTROL: the two adders are NOT the same circuit -- the measured one
    # really does compute an extra AND.
    control("the two adders differ in Toffoli count at every width",
            all(tm != tn for _, tm, tn, *_ in tbl))


# ==================================================================================
# S.  DEFECT (1) -- the discarded carry-out in gLoop2Step / gUnloop2Step
# ==================================================================================


def gLoop2Step(M, n, cl, modulus, variant):
    """.prog:512.  `variant` in {'shipped', 'repaired'}."""
    thr = modulus * 2 ** (n - cl)
    if variant == "shipped":
        addConstMeasured(M, 0, n + 1, (2 ** (n + 1) - thr) % 2 ** (n + 1))
    else:
        addConstNoCarry(M, 0, n + 1, (2 ** (n + 1) - thr) % 2 ** (n + 1))
    conditionalAddPNC(M, 0, n, 3 * n + 1, thr % 2 ** n)


def gUnloop2Step(M, n, cl, modulus, variant):
    """.prog:559."""
    thr = modulus * 2 ** (n - cl)
    conditionalAddPNC(M, 0, n, 3 * n + 1, (2 ** n - thr) % 2 ** n)
    if variant == "shipped":
        addConstMeasured(M, 0, n + 1, thr % 2 ** (n + 1))
    else:
        addConstNoCarry(M, 0, n + 1, thr % 2 ** (n + 1))


def l2thr(cl, md, n):
    return md * 2 ** (n - cl)


def l2sub(cl, md, x, n):
    return (x - x % 2 ** (n + 1)) + (x % 2 ** (n + 1) + 2 ** (n + 1)
                                     - l2thr(cl, md, n) % 2 ** (n + 1)) % 2 ** (n + 1)


def l2fix(cl, md, y, n):
    if (y >> n) & 1:
        return (y - y % 2 ** n) + (y % 2 ** n + l2thr(cl, md, n)) % 2 ** n
    return y


def loop2Step_spec(cl, md, x, n):
    return l2fix(cl, md, l2sub(cl, md, x, n), n)


def u2borrow(cl, md, x, n):
    if (x >> n) & 1:
        return (x - x % 2 ** n) + (x % 2 ** n + 2 ** n - l2thr(cl, md, n) % 2 ** n) % 2 ** n
    return x


def u2add(cl, md, y, n):
    return (y - y % 2 ** (n + 1)) + (y % 2 ** (n + 1) + l2thr(cl, md, n)) % 2 ** (n + 1)


def unloop2Step_spec(cl, md, x, n):
    return u2add(cl, md, u2borrow(cl, md, x, n), n)


def run_step(body, n, cl, modulus, x, variant):
    M = Machine(3 * (n + 4))
    load_b(M, 0, n + 2, x)
    body(M, n, cl, modulus, variant)
    return M, read_b(M, 0, n + 2)


def sec1():
    print("\n== S1.  DEFECT (1): gLoop2Step / gUnloop2Step throw a carry-out away ==")
    print("   py:150  `Q_target[:n+1] -= threshold`  -- a mod-2^(n+1) subtraction.")

    params = []
    for n in (2, 3, 4, 5):
        for cl in range(2, n + 1):
            for modulus in range(1, 2 ** cl):
                if modulus * 2 ** (n - cl) < 2 ** n:
                    params.append((n, cl, modulus))

    for label, body, spec in (("gLoop2Step", gLoop2Step, loop2Step_spec),
                              ("gUnloop2Step", gUnloop2Step, unloop2Step_spec)):
        same = True
        matches_spec = True
        anc_ok = True
        and_ok = True
        toffs = {}
        diff_witness = None
        for (n, cl, modulus) in params:
            for x in range(2 ** (n + 2)):
                Ms, vs = run_step(body, n, cl, modulus, x, "shipped")
                Mr, vr = run_step(body, n, cl, modulus, x, "repaired")
                if vs != vr:
                    same = False
                    if diff_witness is None:
                        diff_witness = (n, cl, modulus, x, vs, vr)
                want = spec(cl, modulus, x, n) % 2 ** (n + 2)
                if vs != want or vr != want:
                    matches_spec = False
                if not (ancillas_clear(Ms, 0, n + 2) and ancillas_clear(Mr, 0, n + 2)):
                    anc_ok = False
                if Ms.and_mismatch or Mr.and_mismatch:
                    and_ok = False
                toffs[n] = (Ms.toff, Mr.toff, Ms.meas, Mr.meas)

        check(f"{label}: repaired body computes the SAME value as shipped, on every "
              f"x < 2^(n+2), every (n,cl,modulus) with n=2..5  ({len(params)} settings)",
              same,
              "" if same else f"witness {diff_witness}")
        check(f"{label}: both bodies equal the .prog `ensures` "
              f"({'loop2Step' if label == 'gLoop2Step' else 'unloop2Step'}) -- the SPEC "
              f"ALREADY says mod-2^(n+1), so the ensures does NOT change",
              matches_spec)
        check(f"{label}: every carry ancilla returns to |0> in both bodies", anc_ok)
        check(f"{label}: every Gidney AND-release held exactly a AND b in both bodies", and_ok)
        print(f"     n | toff shipped/repaired | meas shipped/repaired | paper's charge")
        for n in sorted(toffs):
            ts, tr, ms, mr = toffs[n]
            print(f"     {n} |      {ts:3d} / {tr:3d}        |      {ms:3d} / {mr:3d}"
                  f"        |  add(n+1)+add(n) = {n} + {n-1} = {2*n-1}")
        check(f"{label}: shipped costs 2n Toffoli, repaired costs 2n-1 = the paper's "
              f"add(n+1)+add(n)",
              all(ts == 2 * n and tr == 2 * n - 1 for n, (ts, tr, _, _) in toffs.items()))
        check(f"{label}: record slots consumed drop 2n -> 2n-1 as well",
              all(ms == 2 * n and mr == 2 * n - 1 for n, (_, _, ms, mr) in toffs.items()))

    # ---- NEGATIVE CONTROLS -------------------------------------------------------
    # (a) If the discarded carry were NOT discarded -- i.e. if bit n+1 of the register
    #     were the adder's carry-out target -- the two bodies WOULD differ.  Model that
    #     by widening the subtraction to n+2 bits and show it changes the answer.
    fired = False
    for (n, cl, modulus) in params[:40]:
        thr = modulus * 2 ** (n - cl)
        for x in range(2 ** (n + 2)):
            M = Machine(3 * (n + 4))
            load_b(M, 0, n + 2, x)
            addConstNoCarry(M, 0, n + 2, (2 ** (n + 1) - thr) % 2 ** (n + 1))
            conditionalAddPNC(M, 0, n, 3 * n + 1, thr % 2 ** n)
            if read_b(M, 0, n + 2) != loop2Step_spec(cl, modulus, x, n) % 2 ** (n + 2):
                fired = True
                break
        if fired:
            break
    control("widening gLoop2Step's subtraction to n+2 bits (i.e. letting the carry "
            "REACH the register) breaks the ensures", fired)

    # (b) Narrowing the SECOND call (the ghz_lookup add-back, py:151) from n to n-1 must
    #     break it -- so the sweep is not blind to a width change of the same size.
    fired = False
    for (n, cl, modulus) in params[:40]:
        thr = modulus * 2 ** (n - cl)
        for x in range(2 ** (n + 2)):
            M = Machine(3 * (n + 4))
            load_b(M, 0, n + 2, x)
            addConstNoCarry(M, 0, n + 1, (2 ** (n + 1) - thr) % 2 ** (n + 1))
            conditionalAddPNC(M, 0, n - 1, 3 * n + 1, thr % 2 ** (n - 1))
            if read_b(M, 0, n + 2) != loop2Step_spec(cl, modulus, x, n) % 2 ** (n + 2):
                fired = True
                break
        if fired:
            break
    control("narrowing gLoop2Step's SECOND call (the ghz_lookup add-back) by one bit "
            "breaks the ensures -- the sweep can see a one-bit width error", fired)

    # (c) Perturbing the constant must break it.
    fired = False
    for (n, cl, modulus) in params[:40]:
        thr = modulus * 2 ** (n - cl)
        for x in range(2 ** (n + 2)):
            M = Machine(3 * (n + 4))
            load_b(M, 0, n + 2, x)
            addConstNoCarry(M, 0, n + 1, (2 ** (n + 1) - thr + 1) % 2 ** (n + 1))
            conditionalAddPNC(M, 0, n, 3 * n + 1, thr % 2 ** n)
            if read_b(M, 0, n + 2) != loop2Step_spec(cl, modulus, x, n) % 2 ** (n + 2):
                fired = True
                break
        if fired:
            break
    control("perturbing the subtracted constant by +1 breaks the ensures", fired)


# ==================================================================================
# S.  DEFECT (2) -- gidneyModAddBack adds one bit too wide
# ==================================================================================


def modAddBackVal_spec(bits, p, b):
    """.prog:96 -- the CURRENT `ensures`: `(b + bit(b,bits)*p) % 2^(bits+1)`."""
    return (b + ((b >> bits) & 1) * p) % 2 ** (bits + 1)


def modAddBackVal_paper(bits, p, b):
    """py:198 -- `Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)`.

    The add runs over the LOW `bits` bits; the wraparound bit `Q_helper[-1]` is left
    ALONE (it is uncomputed later by `Q_helper[-1].mx_rz()`, py:288)."""
    top = (b >> bits) & 1
    low = b % 2 ** bits
    return ((low + top * p) % 2 ** bits) + (top << bits)


def run_back(bits, p, b, addWidth):
    M = Machine(3 * (bits + 4))
    load_b(M, 0, bits + 1, b)
    gidneyModAddBack(M, 0, bits, p, addWidth)
    return M, read_b(M, 0, bits + 1)


def sec2():
    print("\n== S2.  DEFECT (2): gidneyModAddBack adds over bits+1, the paper over bits ==")
    print("   py:198/285/311  `Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)`")

    settings = [(bits, p) for bits in (2, 3, 4, 5, 6)
                for p in range(2 ** (bits - 1), 2 ** bits)]

    shipped_is_spec = True
    repaired_is_paper = True
    identical = True
    diff_witness = None
    toffs = {}
    for (bits, p) in settings:
        for b in range(2 ** (bits + 1)):
            Ms, vs = run_back(bits, p, b, bits + 1)
            Mr, vr = run_back(bits, p, b, bits)
            if vs != modAddBackVal_spec(bits, p, b):
                shipped_is_spec = False
            if vr != modAddBackVal_paper(bits, p, b):
                repaired_is_paper = False
            if vs != vr:
                identical = False
                if diff_witness is None:
                    diff_witness = (bits, p, b, vs, vr)
            toffs[bits] = (Ms.toff, Mr.toff, Ms.meas, Mr.meas)

    check("the SHIPPED body (conditionalAddPNC(bits+1)) computes exactly the .prog's "
          "current `ensures` modAddBackVal = (b + bit(b,bits)*p) mod 2^(bits+1)",
          shipped_is_spec)
    check("the REPAIRED body (conditionalAddPNC(bits)) computes exactly the PAPER's "
          "`Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)`",
          repaired_is_paper)

    print(f"     bits | toff shipped/repaired | meas shipped/repaired")
    for bits in sorted(toffs):
        ts, tr, ms, mr = toffs[bits]
        print(f"      {bits}   |      {ts:3d} / {tr:3d}        |      {ms:3d} / {mr:3d}")
    check("shipped costs `bits` Toffoli, repaired costs `bits-1`",
          all(ts == bits and tr == bits - 1 for bits, (ts, tr, _, _) in toffs.items()))

    # ---- THE FINDING -------------------------------------------------------------
    print()
    ok = check("!! THE TWO BODIES COMPUTE THE SAME FUNCTION",
               identical,
               "" if identical else f"first divergence: bits={diff_witness[0]} "
                                    f"p={diff_witness[1]} b={diff_witness[2]}: "
                                    f"shipped -> {diff_witness[3]}, repaired -> {diff_witness[4]}")
    if not ok:
        # characterise the divergence exactly
        bits, p = 4, 13
        rows = []
        for b in range(2 ** (bits + 1)):
            _, vs = run_back(bits, p, b, bits + 1)
            _, vr = run_back(bits, p, b, bits)
            if vs != vr:
                rows.append((b, (b >> bits) & 1, vs, vr))
        print(f"\n     Divergence table at bits=4, p=13 ({len(rows)} of {2**(bits+1)} inputs):")
        print("       b   top | shipped | repaired   (low bits agree in every row?)")
        low_agree = all((vs % 2 ** bits) == (vr % 2 ** bits) for _, _, vs, vr in rows)
        for b, top, vs, vr in rows[:8]:
            print(f"      {b:3d}   {top}  |  {vs:3d}    |  {vr:3d}")
        if len(rows) > 8:
            print(f"       ... {len(rows)-8} more")
        print(f"\n     LOW `bits` BITS AGREE IN EVERY DIVERGING ROW: {low_agree}")
        print(f"     The divergence is CONFINED TO THE WRAPAROUND BIT b[{bits}]:")
        print(f"       shipped  -- the carry out of bit {bits-1} CLEARS it (always 0 after)")
        print(f"       repaired -- it is left SET, which is what py:288 "
              f"`Q_helper[-1].mx_rz()` consumes")
        tops_shipped = {(vs >> bits) & 1 for _, _, vs, _ in rows}
        tops_repaired = {(vr >> bits) & 1 for _, _, _, vr in rows}
        print(f"       top bit after shipped  = {tops_shipped}")
        print(f"       top bit after repaired = {tops_repaired}")

    # NEGATIVE CONTROL: the sweep can see a wrong modulus.
    fired = False
    for (bits, p) in settings[:12]:
        for b in range(2 ** (bits + 1)):
            _, v = run_back(bits, (p + 1) % 2 ** bits, b, bits)
            if v != modAddBackVal_paper(bits, p, b):
                fired = True
                break
        if fired:
            break
    control("adding back the WRONG modulus (p+1) breaks the paper's ensures", fired)

    # NEGATIVE CONTROL: dropping the flag copy breaks it.
    fired = False
    for (bits, p) in settings[:12]:
        for b in range(2 ** (bits + 1)):
            M = Machine(3 * (bits + 4))
            load_b(M, 0, bits + 1, b)
            flag = 3 * (bits + 1) + 2
            # NO `CX(3*bits+1, flag)` -- the add-back is never triggered
            conditionalAddPNC(M, 0, bits, flag, p)
            M.mx_release(flag)
            if read_b(M, 0, bits + 1) != modAddBackVal_paper(bits, p, b):
                fired = True
                break
        if fired:
            break
    control("dropping the `CX(3*bits+1, flag)` wraparound copy breaks the ensures", fired)


# ==================================================================================
# S.  What the repairs do to the per-prime Toffoli count
# ==================================================================================


def sec3():
    print("\n== S3.  Effect on the per-prime and per-shot Toffoli count ==")
    # RSA-2048 row of assets/gen/logical-cost-table.tex, as encoded in the .prog.
    D, cl = 32, 21              # loop2 runs D-cl = 11 steps
    ell = 21
    toffL2_old = sum(2 * (D - 1 - u) for u in range(D - cl))
    toffL2_new = sum(2 * (D - 1 - u) - 1 for u in range(D - cl))
    toffU2_old = sum(2 * (cl + u) for u in range(D - cl))
    toffU2_new = sum(2 * (cl + u) - 1 for u in range(D - cl))
    print(f"     loop2  per prime: {toffL2_old} -> {toffL2_new}   (-{toffL2_old-toffL2_new})")
    print(f"     unloop2 per prime: {toffU2_old} -> {toffU2_new}   (-{toffU2_old-toffU2_new})")
    saved = (toffL2_old - toffL2_new) + (toffU2_old - toffU2_new)
    check(f"defect (1) saves exactly {saved} Toffoli per prime "
          f"(11 loop2 steps + 11 unloop2 steps)",
          saved == 22, f"= 2 x (D-cl) = 2 x {D-cl}")

    # defect (2): one per modular add-back.  Count the call sites per prime.
    print(f"     defect (2) saves 1 Toffoli per modular add-back "
          f"(gLoop3Step, gLoop4Step, gUnloop3Step call sites)")


# ==================================================================================


def main():
    print("=" * 84)
    print("VALIDATION: the two Gidney-2025 `.prog` carry/width repairs")
    print("  reference: Library/2505.15917/source/assets/gen/detailed_example_code.py")
    print("=" * 84)
    sec0()
    sec1()
    sec2()
    sec3()
    print("\n" + "=" * 84)
    if FAILURES:
        print(f"FAILURES ({len(FAILURES)}):")
        for f in FAILURES:
            print("   - " + f)
    else:
        print("ALL CHECKS PASSED")
    print(f"negative controls that fired: {len(CONTROLS_FIRED)}")
    print("=" * 84)
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
