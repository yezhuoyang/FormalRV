#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_gLoop2Step_spec.py
===========================

NUMERICAL VALIDATION OF `70_Gidney2025.prog`'s `gLoop2Step` BLOCK, BEFORE PROVING IT.

⚠ WHY THIS EXISTS.  This tree has repeatedly shipped specs that are FALSE as written
(eleven measuring blocks at once, on 2026-08-26), and a green row can hide one.  So the
row is enumerated classically first, and only then proved.

⚠⚠ AND WHY IT IS NOT `validate_gidney_carry_and_width_fix.py`.  That script hand-transcribes
the gadgets and its comments cite `.prog:1240` for `gidneyFirst`, which now lives at 1582 —
it was written against an older revision.  Everything below is transcribed from the CURRENT
file and the line numbers are re-checked in `SOURCE` beside each gadget.

WHAT IS MODELLED
----------------
Every gate in this closure is X / CX / CCX / CZ / (H ; measure ; classically-controlled fix).
On a computational-basis input:

  * X, CX, CCX permute the basis label — simulated literally.
  * CZ is DIAGONAL: it changes no basis label.  (It carries the phase that makes Gidney's
    AND-release correct; this simulator tracks VALUES only and says nothing about phases.)
  * the AND release `H(a); measure a -> c[s]; when c[s]: X(t); CZ(r,t); X(t); X(a)` leaves
    the ancilla at 0 deterministically (the two `X(t)` cancel as value ops), so its value
    effect is exactly `a := 0`.

That is exact for "does the gadget compute the function its `ensures` names", which is what
a basis `ensures` asserts.

LAYOUT.  Stride 3, cell k = (read 3k, target 3k+1, carry 3k+2).  `gLoop2Step`'s body sits
under `@ shift(dlogBase)`, so we simulate at dlogBase = 0 and the data band is the targets.
"""

import sys
import itertools

# ----------------------------------------------------------------------------------
# machine
# ----------------------------------------------------------------------------------

class M:
    def __init__(self, nwires):
        self.q = [0] * nwires
        self.released = []          # (ancilla, value_before_release)

    def X(self, a):
        self.q[a] ^= 1

    def CX(self, a, b):
        if self.q[a]:
            self.q[b] ^= 1

    def CCX(self, a, b, c):
        if self.q[a] and self.q[b]:
            self.q[c] ^= 1

    def CZ(self, a, b):
        pass                        # diagonal: no value change

    def release(self, a, r, t):
        """H(a); measure a; when m: X(t); CZ(r,t); X(t); X(a)   ==>   a := 0"""
        self.released.append((a, self.q[a]))
        self.q[a] = 0


# ----------------------------------------------------------------------------------
# the gadgets, transcribed from the CURRENT 70_Gidney2025.prog
# ----------------------------------------------------------------------------------

def gidneyFirst(m, o):                       # SOURCE :1582
    m.CCX(o + 0, o + 1, o + 2)
    m.CX(o + 2, o + 3)
    m.CX(o + 2, o + 4)


def gidneyInterior(m, o, i):                 # SOURCE :1587
    m.CCX(o + 3 * i, o + 3 * i + 1, o + 3 * i + 2)
    m.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)
    m.CX(o + 3 * i + 2, o + 3 * (i + 1))
    m.CX(o + 3 * i + 2, o + 3 * (i + 1) + 1)


def gidneyForwardProp(m, o, nSeg):           # SOURCE :1575
    for i in range(nSeg):
        if i != 0:
            gidneyInterior(m, o, i)
        else:
            gidneyFirst(m, o)


def finalCxCascade(m, o, n):                 # SOURCE :1598
    for i in range(n):
        m.CX(o + 3 * i, o + 3 * i + 1)


def gidneyMeasInteriorRev(m, o, i):          # SOURCE :1619
    m.CX(o + 3 * i + 2, o + 3 * (i + 1) + 1)
    m.CX(o + 3 * i + 2, o + 3 * (i + 1))
    m.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)
    m.release(o + 3 * i + 2, o + 3 * i, o + 3 * i + 1)


def gidneyMeasFirstRev(m, o):                # SOURCE :1631
    m.CX(o + 2, o + 4)
    m.CX(o + 2, o + 3)
    m.release(o + 2, o + 0, o + 1)


def gidneyAddNoCarry(m, o, n):               # SOURCE :1557
    gidneyForwardProp(m, o, n - 1)
    finalCxCascade(m, o, n)
    for k in range(n - 1):
        if n - 2 - k != 0:
            gidneyMeasInteriorRev(m, o, n - 2 - k)
        else:
            gidneyMeasFirstRev(m, o)


def prepConst(m, o, W, d):                   # SOURCE :1647
    for j in range(W):
        if (d >> j) & 1:
            m.X(o + 3 * j)


def prepMaskedP(m, o, W, p, flag):           # SOURCE :1642
    for j in range(W):
        if (p >> j) & 1:
            m.CX(o + flag, o + 3 * j)


def addConstNoCarry(m, o, W, d):             # SOURCE :1678
    prepConst(m, o, W, d)
    gidneyAddNoCarry(m, o, W)
    prepConst(m, o, W, d)


def conditionalAddPNC(m, o, W, flag, p):     # SOURCE :1653
    prepMaskedP(m, o, W, p, flag)
    gidneyAddNoCarry(m, o, W)
    prepMaskedP(m, o, W, p, flag)


def gLoop2Step(m, n, cl, modulus):           # SOURCE :1543   (dlogBase = 0)
    addConstNoCarry(m, 0, n + 1, 2 ** (n + 1) - modulus * 2 ** (n - cl))
    conditionalAddPNC(m, 0, n, 3 * n + 1, modulus * 2 ** (n - cl))



def gidneyForward(m, o, n):                  # SOURCE :1571
    gidneyForwardProp(m, o, n - 1)
    gidneyLast(m, o, n - 1)


def gidneyLast(m, o, i):                     # SOURCE :1593
    m.CCX(o + 3 * i, o + 3 * i + 1, o + 3 * i + 2)
    if i != 0:
        m.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)


def gidneyMeasLastRev(m, o, i):              # SOURCE :1608
    if i != 0:
        m.CX(o + 3 * (i - 1) + 2, o + 3 * i + 2)
    m.release(o + 3 * i + 2, o + 3 * i, o + 3 * i + 1)


def gidneyMeasReverse(m, o, n):              # SOURCE :1602
    gidneyMeasLastRev(m, o, n - 1)
    for k in range(max(0, n - 2)):
        gidneyMeasInteriorRev(m, o, n - 2 - k)
    gidneyMeasFirstRev(m, o)


def gidneyAddMeasured(m, o, n):              # SOURCE :1566
    gidneyForward(m, o, n)
    finalCxCascade(m, o, n)
    gidneyMeasReverse(m, o, n)


def gLoop2(m, D, cl, modulus):               # SOURCE :1569   (dlogBase = 0)
    for u in range(D - cl):
        gLoop2Step(m, D - 1 - u, cl, modulus)


def pyLoop2At(k, DW, clW, md, x0):
    if k == 0:
        return x0
    return loop2Step(clW, md, pyLoop2At(k - 1, DW, clW, md, x0), DW - 1 - (k - 1))


def pyLoop2(DW, clW, md, x0):
    return pyLoop2At(DW - clW, DW, clW, md, x0)


# ----------------------------------------------------------------------------------
# the SPEC side, transcribed from the CURRENT defines (.prog:65-68)
# ----------------------------------------------------------------------------------

def bit(e, k):
    return (e >> k) & 1


def l2thr(clW, md, n):
    return md * 2 ** (n - clW)


def l2sub(clW, md, x, n):
    return (x - x % 2 ** (n + 1)) + \
           (x % 2 ** (n + 1) + 2 ** (n + 1) - l2thr(clW, md, n) % 2 ** (n + 1)) % 2 ** (n + 1)


def l2fix(clW, md, y, n):
    if bit(y, n) == 1:
        return (y - y % 2 ** n) + (y % 2 ** n + l2thr(clW, md, n)) % 2 ** n
    return y


def loop2Step(clW, md, x, n):
    return l2fix(clW, md, l2sub(clW, md, x, n), n)



def gUnloop2Step(m, n, cl, modulus):         # SOURCE :1594  (dlogBase = 0)
    conditionalAddPNC(m, 0, n, 3 * n + 1, 2 ** n - modulus * 2 ** (n - cl))
    addConstNoCarry(m, 0, n + 1, modulus * 2 ** (n - cl))


def gUnloop2(m, D, cl, modulus):             # SOURCE :1616  (dlogBase = 0)
    for u in range(D - cl):
        gUnloop2Step(m, cl + u, cl, modulus)


def u2borrow(clW, md, x, n):
    if bit(x, n) == 1:
        return (x - x % 2 ** n) + (x % 2 ** n + 2 ** n - l2thr(clW, md, n) % 2 ** n) % 2 ** n
    return x


def u2add(clW, md, y, n):
    return (y - y % 2 ** (n + 1)) + (y % 2 ** (n + 1) + l2thr(clW, md, n)) % 2 ** (n + 1)


def unloop2Step(clW, md, x, n):
    return u2add(clW, md, u2borrow(clW, md, x, n), n)


# ----------------------------------------------------------------------------------
# harness
# ----------------------------------------------------------------------------------

def load_targets(m, W, val):
    for k in range(W):
        m.q[3 * k + 1] = (val >> k) & 1


def read_targets(m, W):
    return sum(m.q[3 * k + 1] << k for k in range(W))


def read_reads(m, W):
    return sum(m.q[3 * k] << k for k in range(W))


def carries_clear(m, W):
    return all(m.q[3 * k + 2] == 0 for k in range(W))


FAIL = []


def check(name, ok, detail=""):
    if not ok:
        FAIL.append((name, detail))
    return ok


def main():
    print("=" * 78)
    print("  gLoop2Step  --  circuit vs `ensures`, exhaustive over x < 2^(n+2)")
    print("=" * 78)

    settings = []
    for n in range(2, 7):
        for cl in range(1, n + 1):
            for md in range(1, 2 ** cl):
                # the block's own `requires`: 2<=n, cl<=n, md<2^cl, md*2^(n-cl)<2^n
                if md * 2 ** (n - cl) < 2 ** n:
                    settings.append((n, cl, md))

    print("  settings satisfying the block's `requires`: %d" % len(settings))

    tested = 0
    bad_value = []
    bad_carry = []
    bad_read = []
    for (n, cl, md) in settings:
        W = n + 2
        for x in range(2 ** W):
            m = M(3 * W)
            load_targets(m, W, x)
            gLoop2Step(m, n, cl, md)
            got = read_targets(m, W)
            want = loop2Step(cl, md, x, n)
            tested += 1
            if got != want:
                bad_value.append((n, cl, md, x, got, want))
            if not carries_clear(m, W):
                bad_carry.append((n, cl, md, x))
            if read_reads(m, W) != 0:
                bad_read.append((n, cl, md, x, read_reads(m, W)))

    print("  basis states enumerated: %d" % tested)
    check("ensures holds (value column)", not bad_value,
          "%d mismatches, first: %r" % (len(bad_value), bad_value[0] if bad_value else None))
    check("every carry ancilla returns to |0>", not bad_carry,
          "%d dirty, first: %r" % (len(bad_carry), bad_carry[0] if bad_carry else None))
    check("the read band returns to |0>", not bad_read,
          "%d dirty, first: %r" % (len(bad_read), bad_read[0] if bad_read else None))

    # ---- negative controls: the harness can FAIL -----------------------------------
    print("-" * 78)
    n, cl, md = 4, 2, 3
    W = n + 2
    ctl_ok = 0
    for x in range(2 ** W):
        if loop2Step(cl, md, x, n) != loop2Step(cl, md, x, n - 1):
            ctl_ok += 1
    check("control: the spec is n-SENSITIVE (so `n` is really used)", ctl_ok > 0,
          "loop2Step at n and n-1 agreed on every x")

    ctl2 = 0
    for x in range(2 ** W):
        m = M(3 * W)
        load_targets(m, W, x)
        addConstNoCarry(m, 0, n + 1, 2 ** (n + 1) - md * 2 ** (n - cl))
        if read_targets(m, W) != x:
            ctl2 += 1
    check("control: the first half alone MOVES the state", ctl2 > 0,
          "addConstNoCarry was the identity on every x")

    # ---- MY OWN LEAN CLAIM, TESTED: carry-free == carry-computing on the DATA band ----
    print("-" * 78)
    ncfull_bad, ncfull_tested = [], 0
    for n in range(2, 8):
        W = n
        for x in range(2 ** W):
            a = M(3 * (W + 1)); load_targets(a, W, x); gidneyAddNoCarry(a, 0, W)
            b = M(3 * (W + 1)); load_targets(b, W, x); gidneyAddMeasured(b, 0, W)
            ncfull_tested += 1
            if read_targets(a, W) != read_targets(b, W):
                ncfull_bad.append((n, x, read_targets(a, W), read_targets(b, W)))
    check("carry-free adder == carry-computing on the data band (measNoCarry_eq_measFull)",
          not ncfull_bad,
          "%d mismatches, first: %r" % (len(ncfull_bad), ncfull_bad[0] if ncfull_bad else None))
    print("     tested %d states across n = 2..7" % ncfull_tested)

    # ---- gLoop2's OWN row, the loop over the step -----------------------------------
    l2_bad, l2_carry, l2_tested = [], [], 0
    for D in range(3, 8):
        for cl in range(2, D + 1):
            for md in range(1, 2 ** cl):
                if not (md * 2 ** (D - cl) < 2 ** D):
                    continue
                for x0 in range(min(md * 2 ** (D - cl), 2 ** D)):
                    m = M(3 * (D + 2))
                    load_targets(m, D, x0)
                    gLoop2(m, D, cl, md)
                    l2_tested += 1
                    if read_targets(m, D + 2) != pyLoop2(D, cl, md, x0):
                        l2_bad.append((D, cl, md, x0, read_targets(m, D + 2),
                                       pyLoop2(D, cl, md, x0)))
                    if not carries_clear(m, D + 2):
                        l2_carry.append((D, cl, md, x0))
    check("gLoop2 `ensures` holds (pyLoop2)", not l2_bad,
          "%d mismatches, first: %r" % (len(l2_bad), l2_bad[0] if l2_bad else None))
    check("gLoop2 leaves every carry at |0>", not l2_carry,
          "%d dirty, first: %r" % (len(l2_carry), l2_carry[0] if l2_carry else None))
    print("     gLoop2: %d states enumerated" % l2_tested)

    # ---- THE MIRROR GADGET, where a bug is likelier ---------------------------------
    print("-" * 78)
    u_bad, u_carry, u_tested = [], [], 0
    for n in range(2, 7):
        for cl in range(1, n + 1):
            for md in range(1, 2 ** cl):
                # gUnloop2Step's requires: 2<=n, cl<=n, md<2^cl   (NO md*2^(n-cl)<2^n clause)
                W = n + 2
                for x in range(2 ** W):
                    m = M(3 * W)
                    load_targets(m, W, x)
                    gUnloop2Step(m, n, cl, md)
                    u_tested += 1
                    if read_targets(m, W) != unloop2Step(cl, md, x, n):
                        u_bad.append((n, cl, md, x, read_targets(m, W),
                                      unloop2Step(cl, md, x, n)))
                    if not carries_clear(m, W):
                        u_carry.append((n, cl, md, x))
    check("gUnloop2Step `ensures` holds (unloop2Step)", not u_bad,
          "%d mismatches, first (n,cl,md,x,got,want): %r"
          % (len(u_bad), u_bad[0] if u_bad else None))
    check("gUnloop2Step leaves every carry at |0>", not u_carry,
          "%d dirty, first: %r" % (len(u_carry), u_carry[0] if u_carry else None))
    print("     gUnloop2Step: %d states enumerated" % u_tested)

    # ---- and the round trip the two loops are FOR -----------------------------------
    rt_bad, rt_tested = [], 0
    for D in range(3, 7):
        for cl in range(2, D + 1):
            for md in range(1, 2 ** cl):
                if not (md * 2 ** (D - cl) < 2 ** D):
                    continue
                for x0 in range(min(md * 2 ** (D - cl), 2 ** D)):
                    m = M(3 * (D + 2))
                    load_targets(m, D, x0)
                    gLoop2(m, D, cl, md)
                    gUnloop2(m, D, cl, md)
                    rt_tested += 1
                    if read_targets(m, D + 2) != x0:
                        rt_bad.append((D, cl, md, x0, read_targets(m, D + 2)))
    check("gLoop2 then gUnloop2 is the IDENTITY (gUnloop2's own `ensures` shape)",
          not rt_bad,
          "%d mismatches, first: %r" % (len(rt_bad), rt_bad[0] if rt_bad else None))
    print("     round trip: %d states enumerated" % rt_tested)

    # ---- MUTATION TEST: the harness must REJECT a wrong spec ------------------------
    print("-" * 78)
    print("  mutation test -- the harness must REJECT each of these:")
    muts = {
        "threshold off by one (md+1)":
            lambda cl, md, x, n: loop2Step(cl, md + 1, x, n),
        "no fixup (l2sub only)":
            lambda cl, md, x, n: l2sub(cl, md, x, n),
        "fixup at the wrong bit (n-1)":
            lambda cl, md, y, n: l2fix(cl, md, l2sub(cl, md, y, n), n - 1),
        "identity":
            lambda cl, md, x, n: x,
    }
    for label, wrong in muts.items():
        caught = 0
        for (n, cl, md) in settings[:40]:
            W = n + 2
            for x in range(2 ** W):
                m = M(3 * W)
                load_targets(m, W, x)
                gLoop2Step(m, n, cl, md)
                if read_targets(m, W) != wrong(cl, md, x, n):
                    caught += 1
        check("mutation REJECTED: " + label, caught > 0, "the harness accepted it")
        print("     %-32s  rejected at %d states" % (label, caught))

    print("-" * 78)
    print("  controls: spec is n-sensitive at %d states; first half moves %d states"
          % (ctl_ok, ctl2))

    print("=" * 78)
    if FAIL:
        for nm, d in FAIL:
            print("  **FAIL**  %s   %s" % (nm, d))
        print("=" * 78)
        return 1
    print("  ALL CHECKS PASS")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
