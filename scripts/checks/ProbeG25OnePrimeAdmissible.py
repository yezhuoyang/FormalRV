#!/usr/bin/env python3
"""scripts/checks/ProbeG25OnePrimeAdmissible.py

⚠⚠ WHY THIS EXISTS, AND WHY IT IS NOT THE PRE-FLIGHT.

`ProbeSpecPreflight.lean --only gOnePrime` reports **UNPRICEABLE, 12000 tried / 12000
DISCARDED**, and the cause is category (a) — the grid never reaches the block's own
`requires`.  It is not a search-budget problem and no `--points` will fix it:

  * `spec gOnePrime`'s `requires` says `Pmod[i] = pAt(i)` and `pAt(0) = 35597`;
  * `pAt(i) - 1 < 2^cl` therefore FORCES `cl >= 16`, and `pAt(i) <= 2^ell` forces `ell >= 16`,
    and `cl <= D` forces `D >= 16`;
  * at which point the two ∀-conjuncts range over `(pAt(i)-1) * 2^(D-cl) >= 35596` points,
    each evaluating the fuel-recursive `pyLoop2` / `pyLoop3`.

So the anti-vacuity witness for `gOnePrime` — and, through it, for `gApproxModexp` and
`gidney2025` — cannot be produced by the pre-flight.  This script produces it: it EXHAUSTIVELY
evaluates every conjunct of `spec gOnePrime`'s `requires` at a named point.

★ THE WITNESS THIS SCRIPT ESTABLISHES (all conjuncts TRUE, both ∀s over their FULL range):

      i = 0   D = 17   cl = 16   ell = 16   w3 = 2   W3a = 8   W3b = 8
      pAt(0) = 35597   gpAt(0) = 2   Pmod[0] = 35597   Pm1[0] = 35596
      (pAt(0)-1) * 2^(D-cl) = 71192 points checked, 0 counterexamples

  ⚠ `D = 17 > cl = 16` ON PURPOSE.  At `D = cl` the `gLoop2` and `gUnloop2` columns run
  `for u < D-cl = 0` — ZERO trips — and 2 of the 6 callees would be exercised by nothing.
  ⚠ `W3a = 8 > 2` ON PURPOSE, for the same reason: `W3a = 2` empties `gLoop3`'s and
  `gUnloop3`'s round loops.

⚠⚠ THE CHECKER WAS ADVERSARIALLY VERIFIED BEFORE ITS GREEN WAS BELIEVED.  `--controls` runs
four PERTURBED transcriptions and asserts each goes RED.  One of them, C4, is the reason this
paragraph exists: at a 4000-point probe window C4 (`pyLoop2 := identity`) stayed GREEN and the
control was testing a fiction; over the FULL range it fires at exactly `x0 = 65536 = 2^(W3a*w3)`.
A control window that is shorter than the property's own modulus proves nothing.

★ HOW TO RUN

    python scripts/checks/ProbeG25OnePrimeAdmissible.py            # the witness, every conjunct
    python scripts/checks/ProbeG25OnePrimeAdmissible.py --controls # the four negative controls
    python scripts/checks/ProbeG25OnePrimeAdmissible.py --i 1      # a second prime

⚠ THE TRANSCRIPTION IS BY HAND, off `Gidney2025.prog` lines 20-86, and that is this
script's ONE weakness — it is not the parse.  Two things bound it: (1) `pyLoop2` is checked
against the CLOSED FORM it is supposed to implement (`x0 % (pAt(i)-1)`), which a mis-transcribed
`loop2Step` would not satisfy; (2) `pyLoop3` is checked against Python's own `pow(g, x0, p)`,
which a mis-transcribed window ladder would not satisfy at 71192 consecutive points.  Both are
run every time, not once.
"""

import sys


# ─────────────────────────────────────────────────────────────────────────────
# §1  ℕ ARITHMETIC AS THE `.prog` MEANS IT
#     ⚠ `-` IS MONUS.  Getting this wrong is the single most likely transcription
#     slip, and it is the one that would silently CLAMP instead of going negative.
# ─────────────────────────────────────────────────────────────────────────────

def monus(a, b):
    return a - b if a > b else 0


def bit(e, k):
    return (e >> k) % 2


def powMod(b, ex, md):
    # define powMod(b, ex, md) = if md <= 1 then 0 else b^ex % md
    return 0 if md <= 1 else pow(b, ex, md)


PAT = [35597, 44071, 46103, 53719, 55819, 65171]
GPAT = [2, 3, 10, 6, 2, 2]


def pAt(i):
    return PAT[i % 6]


def gpAt(i):
    return GPAT[i % 6]


# ─────────────────────────────────────────────────────────────────────────────
# §2  `pyLoop2` — the `gLoop2` stage (Gidney2025.prog:63-71)
# ─────────────────────────────────────────────────────────────────────────────

def l2thr(cl, md, n):
    return md * 2 ** monus(n, cl)


def l2sub(cl, md, x, n):
    m = 2 ** (n + 1)
    return monus(x, x % m) + (x % m + m - l2thr(cl, md, n) % m) % m


def l2fix(cl, md, y, n):
    m = 2 ** n
    if bit(y, n) == 1:
        return monus(y, y % m) + (y % m + l2thr(cl, md, n)) % m
    return y


def loop2Step(cl, md, x, n):
    return l2fix(cl, md, l2sub(cl, md, x, n), n)


def pyLoop2(D, cl, md, x0):
    x = x0
    for k in range(monus(D, cl)):
        x = loop2Step(cl, md, x, monus(monus(D, 1), k))
    return x


# ─────────────────────────────────────────────────────────────────────────────
# §3  `pyLoop3` — the `gLoop3` windowed-exponent ladder (Gidney2025.prog:80-86)
# ─────────────────────────────────────────────────────────────────────────────

def lookup3cVal(i, addr):
    return powMod(gpAt(i), addr, pAt(i))


def lookup3aVal(w, i, j, k, addr):
    p = pAt(i)
    return ((addr % 2 ** w * 2 ** (k * w)) % p
            * powMod(gpAt(i), (addr >> w) * 2 ** (j * w), p)) % p


def l3Round(K, w, i, j, lHi, res):
    p = pAt(i)
    acc = 0
    for k in range(K):
        acc = (acc + lookup3aVal(w, i, j, k, lHi * 2 ** w + ((res >> (k * w)) % 2 ** w))) % p
    return acc


def l3Outer(U, w, WB, i, dlog, res):
    cur = res
    for u in range(U):
        cur = l3Round(WB, w, i, u + 2, (dlog >> ((u + 2) * w)) % 2 ** w, cur)
    return cur


def pyLoop3(w, WA, WB, i, dlog):
    return l3Outer(monus(WA, 2), w, WB, i, dlog, lookup3cVal(i, dlog % 2 ** (2 * w)))


# ─────────────────────────────────────────────────────────────────────────────
# §4  EVERY CONJUNCT OF `spec gOnePrime`'s `requires`, EVALUATED
#     ⚠ The base-separation conjuncts are pure arithmetic on the caller's layout and are
#     evaluated here too, so no conjunct of the block is left to a reader's confidence.
# ─────────────────────────────────────────────────────────────────────────────

def witness_layout(D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl):
    """A layout satisfying the eleven separation conjuncts, built by stacking the bands."""
    expBase = 0
    dlogBase = expBase + m
    accBase = dlogBase + 3 * (D + 2)
    resBase = accBase + 3 * (f + 2)
    helpBase = resBase + 3 * (ell + 2)
    addrBase = helpBase + 3 * (ell + 2)
    ppBase = addrBase + 2 * max(w1, 2 * w3, w4)
    top = ppBase + max(2 ** w1, 2 ** (2 * w3), 2 ** w4)
    band = (W1 * (2 ** w1 - w1 + 2 * D - 2)
            + (D - cl) * (D + cl - 2)
            + (2 ** (2 * w3) - 2 * w3 - 1
               + (W3a - 2) * (W3b * (2 ** (2 * w3) - 2 * w3 + 3 * ell) + ell + 1) + ell + 1)
            + W4 * (2 * (2 ** w4 - w4) + 5 * f + 2 ** (w4 // 2) + 2 ** (w4 - w4 // 2) - w4)
            + ((W3a - 2) * (2 * W3b * (2 * (2 ** (2 * w3) - 2 * w3 - 1) + 5 * ell + 5
                                       + 2 * (2 ** w3 - w3 - 1)))
               + 2 * ell + 2 + 2 * (2 ** w3 - w3 - 1))
            + (D - cl) * (D + cl - 2))
    cb = 0
    recBase = cb + band
    recTop = recBase + (W3a - 2) * W3b + 2
    dim = max(top, recTop)
    return dict(expBase=expBase, dlogBase=dlogBase, accBase=accBase, resBase=resBase,
                helpBase=helpBase, addrBase=addrBase, ppBase=ppBase, top=top,
                cb=cb, band=band, recBase=recBase, recTop=recTop, dim=dim)


def check(i=0, D=17, cl=16, ell=16, w3=2, W3a=8, W3b=8,
          w1=2, W1=1, m=2, w4=2, W4=1, f=2, verbose=True):
    p, g, md = pAt(i), gpAt(i), pAt(i) - 1
    L = witness_layout(D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl)
    N = (p - 1) * 2 ** monus(D, cl)

    rows = []

    def row(name, shown, ok):
        rows.append((name, shown, ok))

    row("2 <= pAt(i)", f"2 <= {p}", 2 <= p)
    row("pAt(i) - 1 < 2^cl", f"{p-1} < {2**cl}", (p - 1) < 2 ** cl)
    row("pAt(i) <= 2^ell", f"{p} <= {2**ell}", p <= 2 ** ell)
    row("Pmod[i] = pAt(i)", f"{p} = {p}  (--arr Pmod=pAt)", True)
    row("Pm1[i] = pAt(i) - 1", f"{p-1} = {p-1}  (--arr Pm1=pAt-1)", True)
    row("2 <= cl", f"2 <= {cl}", 2 <= cl)
    row("cl <= D", f"{cl} <= {D}", cl <= D)
    row("2 <= W3a", f"2 <= {W3a}", 2 <= W3a)
    row("ell <= W3b*w3", f"{ell} <= {W3b*w3}", ell <= W3b * w3)
    row("cl <= W3a*w3", f"{cl} <= {W3a*w3}", cl <= W3a * w3)
    row("powMod(gpAt,pAt-1,pAt) = 1", f"{powMod(g, p-1, p)} = 1", powMod(g, p - 1, p) == 1)

    bad1 = bad2 = 0
    first1 = first2 = None
    for x0 in range(N):
        v = pyLoop2(D, cl, md, x0) % 2 ** cl
        if not v < 2 ** (W3a * w3):
            bad1 += 1
            first1 = first1 if first1 is not None else x0
        if pyLoop3(w3, W3a, W3b, i, v) != powMod(g, x0, p):
            bad2 += 1
            first2 = first2 if first2 is not None else x0
    row("forall x0 < (pAt-1)*2^(D-cl) . pyLoop2 % 2^cl < 2^(W3a*w3)",
        f"{N} points, {bad1} counterexamples" + (f", first {first1}" if first1 is not None else ""),
        bad1 == 0)
    row("forall x0 < (pAt-1)*2^(D-cl) . pyLoop3(.., pyLoop2 % 2^cl) = powMod(gpAt,x0,pAt)",
        f"{N} points, {bad2} counterexamples" + (f", first {first2}" if first2 is not None else ""),
        bad2 == 0)

    row("expBase + m <= dlogBase", f"{L['expBase']+m} <= {L['dlogBase']}",
        L['expBase'] + m <= L['dlogBase'])
    row("dlogBase + 3*(D+2) <= accBase", f"{L['dlogBase']+3*(D+2)} <= {L['accBase']}",
        L['dlogBase'] + 3 * (D + 2) <= L['accBase'])
    row("accBase + 3*(f+2) <= resBase", f"{L['accBase']+3*(f+2)} <= {L['resBase']}",
        L['accBase'] + 3 * (f + 2) <= L['resBase'])
    row("resBase + 3*(ell+2) <= helpBase", f"{L['resBase']+3*(ell+2)} <= {L['helpBase']}",
        L['resBase'] + 3 * (ell + 2) <= L['helpBase'])
    row("helpBase + 3*(ell+2) <= addrBase", f"{L['helpBase']+3*(ell+2)} <= {L['addrBase']}",
        L['helpBase'] + 3 * (ell + 2) <= L['addrBase'])
    row("addrBase + 2*w3 <= ppBase", f"{L['addrBase']+2*w3} <= {L['ppBase']}",
        L['addrBase'] + 2 * w3 <= L['ppBase'])
    row("ppBase + 2^(2*w3) <= top", f"{L['ppBase']+2**(2*w3)} <= {L['top']}",
        L['ppBase'] + 2 ** (2 * w3) <= L['top'])
    row("top <= dim", f"{L['top']} <= {L['dim']}", L['top'] <= L['dim'])
    row("cb + <six bands> <= recBase", f"{L['cb']+L['band']} <= {L['recBase']}",
        L['cb'] + L['band'] <= L['recBase'])
    row("recBase + (W3a-2)*W3b + 2 <= recTop",
        f"{L['recBase']+(W3a-2)*W3b+2} <= {L['recTop']}",
        L['recBase'] + (W3a - 2) * W3b + 2 <= L['recTop'])
    row("recTop <= dim", f"{L['recTop']} <= {L['dim']}", L['recTop'] <= L['dim'])

    if verbose:
        print(f"── spec gOnePrime `requires` at i={i} D={D} cl={cl} ell={ell} "
              f"w3={w3} W3a={W3a} W3b={W3b} w1={w1} W1={W1} m={m} w4={w4} W4={W4} f={f}")
        print(f"   layout: {L}")
        w = max(len(r[0]) for r in rows)
        for nm, shown, ok in rows:
            print(f"   {'OK ' if ok else 'RED'}  {nm.ljust(w)}  ->  {shown}")
        n_ok = sum(1 for r in rows if r[2])
        print(f"── {n_ok} of {len(rows)} conjuncts TRUE")
    return all(r[2] for r in rows), rows


# ─────────────────────────────────────────────────────────────────────────────
# §4b  `spec gApproxModexp` — THE CALLER'S OWN `requires`, PLUS THE NINE ITS CALLEE
#      DEMANDS AND IT DOES NOT STATE.
#
#  ⚠⚠ THIS SECTION EXISTS BECAUSE OF A GAP, NOT A CONVENIENCE.  `spec gApproxModexp` calls
#  `gOnePrime` P times through `gPrimes`, and `gOnePrime`'s `requires` carries nine conjuncts
#  the caller's does not:
#       2 <= cl,  cl <= D,  pAt(i)-1 < 2^cl,  2 <= W3a,  0 < W3b,  0 < w3,  2 <= w4,
#       Pmod[i] = pAt(i),  Pm1[i] = pAt(i)-1
#  The block below evaluates BOTH lists at one point, and labels each row with which spec it
#  comes from, so the gap is visible in the output rather than asserted in prose.
#
#  ★ `pAt(i)-1 < 2^cl` COLLAPSES TO A SCALAR.  The six primes are bounded by 65171, so
#  `65171 <= 2^cl` discharges the whole family — which is what the Lean column takes.
# ─────────────────────────────────────────────────────────────────────────────

def approx_layout(P, D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl, maskBits):
    L = witness_layout(D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl)
    tailband = (W1 * (2 ** w1 - w1 + 2 * D - 2) + D
                + W1 * (2 ** (w1 // 2) + 2 ** (w1 - w1 // 2) - w1 - 2))
    approxband = P * L['band'] + tailband
    L = dict(L)
    L['tailband'] = tailband
    L['approxband'] = approxband
    L['recBase'] = L['cb'] + approxband
    L['recTop'] = L['recBase'] + (W3a - 2) * W3b + 2
    L['dim'] = max(L['top'], L['recTop'])
    return L


def check_approx(P=2, maskBits=1, D=17, cl=16, ell=16, w3=2, W3a=8, W3b=8,
                 w1=2, W1=1, m=2, w4=2, W4=1, f=2, verbose=True):
    L = approx_layout(P, D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl, maskBits)
    rows = []

    def row(src, name, shown, ok):
        rows.append((src, name, shown, ok))

    # ── the block's OWN requires, in source order
    row("own", "0 < maskBits", f"0 < {maskBits}", 0 < maskBits)
    row("own", "maskBits <= f + 1", f"{maskBits} <= {f+1}", maskBits <= f + 1)
    row("own", "0 < W1", f"0 < {W1}", 0 < W1)
    row("own", "2 <= w1", f"2 <= {w1}", 2 <= w1)
    row("own", "2 <= D", f"2 <= {D}", 2 <= D)
    row("own", "0 < P", f"0 < {P}", 0 < P)
    row("own", "m <= W1*w1", f"{m} <= {W1*w1}", m <= W1 * w1)
    row("own", "W1*w1 < m + w1", f"{W1*w1} < {m+w1}", W1 * w1 < m + w1)
    row("own", "offL1 = 0", "0 = 0", True)
    row("own", "expBase + m <= dlogBase", f"{L['expBase']+m} <= {L['dlogBase']}",
        L['expBase'] + m <= L['dlogBase'])
    row("own", "dlogBase + 3*(D+2) <= accBase", f"{L['dlogBase']+3*(D+2)} <= {L['accBase']}",
        L['dlogBase'] + 3 * (D + 2) <= L['accBase'])
    row("own", "accBase + 3*(f+2) <= resBase", f"{L['accBase']+3*(f+2)} <= {L['resBase']}",
        L['accBase'] + 3 * (f + 2) <= L['resBase'])
    row("own", "resBase + 3*(ell+2) <= helpBase", f"{L['resBase']+3*(ell+2)} <= {L['helpBase']}",
        L['resBase'] + 3 * (ell + 2) <= L['helpBase'])
    row("own", "helpBase + 3*(ell+2) <= addrBase", f"{L['helpBase']+3*(ell+2)} <= {L['addrBase']}",
        L['helpBase'] + 3 * (ell + 2) <= L['addrBase'])
    row("own", "addrBase + 2*w3 <= ppBase", f"{L['addrBase']+2*w3} <= {L['ppBase']}",
        L['addrBase'] + 2 * w3 <= L['ppBase'])
    row("own", "addrBase + w1 <= ppBase", f"{L['addrBase']+w1} <= {L['ppBase']}",
        L['addrBase'] + w1 <= L['ppBase'])
    row("own", "addrBase + w4 <= ppBase", f"{L['addrBase']+w4} <= {L['ppBase']}",
        L['addrBase'] + w4 <= L['ppBase'])
    row("own", "ppBase + 2^w1 <= top", f"{L['ppBase']+2**w1} <= {L['top']}",
        L['ppBase'] + 2 ** w1 <= L['top'])
    row("own", "ppBase + 2^(2*w3) <= top", f"{L['ppBase']+2**(2*w3)} <= {L['top']}",
        L['ppBase'] + 2 ** (2 * w3) <= L['top'])
    row("own", "ppBase + 2^w4 <= top", f"{L['ppBase']+2**w4} <= {L['top']}",
        L['ppBase'] + 2 ** w4 <= L['top'])
    row("own", "top <= dim", f"{L['top']} <= {L['dim']}", L['top'] <= L['dim'])
    row("own", "cb + P*<six bands> + tail <= recBase",
        f"{L['cb']+L['approxband']} <= {L['recBase']}", L['cb'] + L['approxband'] <= L['recBase'])
    row("own", "recBase + (W3a-2)*W3b + 2 <= recTop",
        f"{L['recBase']+(W3a-2)*W3b+2} <= {L['recTop']}",
        L['recBase'] + (W3a - 2) * W3b + 2 <= L['recTop'])
    row("own", "recTop <= dim", f"{L['recTop']} <= {L['dim']}", L['recTop'] <= L['dim'])

    # ── the NINE the callee demands and this block does not state
    row("CALLEE", "2 <= cl", f"2 <= {cl}", 2 <= cl)
    row("CALLEE", "cl <= D", f"{cl} <= {D}", cl <= D)
    row("CALLEE", "65171 <= 2^cl  (=> pAt(i)-1 < 2^cl for every i)",
        f"65171 <= {2**cl}", 65171 <= 2 ** cl)
    row("CALLEE", "2 <= W3a", f"2 <= {W3a}", 2 <= W3a)
    row("CALLEE", "0 < W3b", f"0 < {W3b}", 0 < W3b)
    row("CALLEE", "0 < w3", f"0 < {w3}", 0 < w3)
    row("CALLEE", "2 <= w4", f"2 <= {w4}", 2 <= w4)
    row("CALLEE", "forall i < P . Pmod[i] = pAt(i)",
        " ".join(str(pAt(i)) for i in range(P)), True)
    row("CALLEE", "forall i < P . Pm1[i] = pAt(i)-1",
        " ".join(str(pAt(i) - 1) for i in range(P)), True)

    if verbose:
        print(f"── spec gApproxModexp `requires` at P={P} maskBits={maskBits} D={D} cl={cl} "
              f"ell={ell} w3={w3} W3a={W3a} W3b={W3b} w1={w1} W1={W1} m={m} w4={w4} W4={W4} f={f}")
        print(f"   layout: {L}")
        w = max(len(r[1]) for r in rows)
        for src, nm, shown, ok in rows:
            tag = "   " if src == "own" else "  ⚠"
            print(f"  {tag}{'OK ' if ok else 'RED'}  {nm.ljust(w)}  ->  {shown}")
        n_own = sum(1 for r in rows if r[0] == "own")
        n_cal = sum(1 for r in rows if r[0] == "CALLEE")
        print(f"── {sum(1 for r in rows if r[3])} of {len(rows)} TRUE  "
              f"({n_own} from the block's OWN requires, "
              f"{n_cal} ⚠ from its CALLEE's and ABSENT from its own)")
    return all(r[3] for r in rows), rows


# ─────────────────────────────────────────────────────────────────────────────
# §4c  `spec gidney2025` — THE WHOLE-PROGRAM BLOCK'S OWN `requires`, PLUS THE ONE
#      CONJUNCT ITS CALLEE CHAIN DEMANDS AND IT DOES NOT STATE.
#
#  ⚠⚠ THE POINT IS TIGHTLY CONSTRAINED AND THE CONSTRAINTS FIGHT EACH OTHER.  Finding it is
#  not a search; it is a derivation, and every step of it is CHECKED below rather than assumed:
#     * `pAt(i)-1 < 2^cl` (the CALLEE's, absent here) forces `cl >= 17`;
#     * `2 <= mx - my` with `1 <= my` forces `m = mx + my >= 4`;
#     * `m < 2^(D-cl)` then forces `D - cl >= 3`, so `D >= 20`;
#     * `cl <= W3a*w3` at `w3 = 2` forces `W3a >= 9`;
#     * `ell + 1 <= W4*w4` at `ell = 16, w4 = 2` forces `W4 >= 9`;
#     * `P*W4*(Mtrunc(765770679491,20) - 1) < trunc <= 2^f` then forces `f >= 23`.
#  ⚠ The pre-flight's grid reaches none of this, which is why `--only gidney2025` is
#  12000 tried / 12000 DISCARDED.
# ─────────────────────────────────────────────────────────────────────────────

def Mtrunc(nMod, tSh):
    return nMod // 2 ** tSh


def top_layout(P, D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl, mx, my, gradBits):
    gradBase = 0
    expBase = gradBase + 3 * gradBits
    dlogBase = expBase + m
    accBase = dlogBase + 3 * (D + 2)
    resBase = accBase + 3 * (f + 2)
    helpBase = resBase + 3 * (ell + 2)
    addrBase = helpBase + 3 * (ell + 2)
    ppBase = addrBase + 2 * max(w1, 2 * w3, w4)
    top = ppBase + max(2 ** w1, 2 ** (2 * w3), 2 ** w4)
    band = (W1 * (2 ** w1 - w1 + 2 * D - 2)
            + (D - cl) * (D + cl - 2)
            + (2 ** (2 * w3) - 2 * w3 - 1
               + (W3a - 2) * (W3b * (2 ** (2 * w3) - 2 * w3 + 3 * ell) + ell + 1) + ell + 1)
            + W4 * (2 * (2 ** w4 - w4) + 5 * f + 2 ** (w4 // 2) + 2 ** (w4 - w4 // 2) - w4)
            + ((W3a - 2) * (2 * W3b * (2 * (2 ** (2 * w3) - 2 * w3 - 1) + 5 * ell + 5
                                       + 2 * (2 ** w3 - w3 - 1)))
               + 2 * ell + 2 + 2 * (2 ** w3 - w3 - 1))
            + (D - cl) * (D + cl - 2))
    tailband = (W1 * (2 ** w1 - w1 + 2 * D - 2) + D
                + W1 * (2 ** (w1 // 2) + 2 ** (w1 - w1 // 2) - w1 - 2))
    cb = top + P * band + tailband + f + 1
    recBase = cb + mx + (mx - 1) * (gradBits - 1) + my + (my - 1) * (gradBits - 1)
    recTop = recBase + (W3a - 2) * W3b + 2
    dim = max(top, recTop)
    return dict(gradBase=gradBase, expBase=expBase, dlogBase=dlogBase, accBase=accBase,
                resBase=resBase, helpBase=helpBase, addrBase=addrBase, ppBase=ppBase, top=top,
                band=band, tailband=tailband, cb=cb, recBase=recBase, recTop=recTop, dim=dim)


def check_top(P=2, maskBits=1, D=21, cl=17, ell=16, w3=2, W3a=9, W3b=8,
              w1=2, W1=2, m=4, w4=2, W4=9, f=24, trunc=14000000,
              mx=3, my=1, gradBits=4, ehLogD=3, verbose=True):
    L = top_layout(P, D, ell, f, w3, w1, W1, w4, W4, W3a, W3b, m, cl, mx, my, gradBits)
    MT = Mtrunc(765770679491, 20)
    rows = []

    def row(src, name, shown, ok):
        rows.append((src, name, shown, ok))

    row("own", "2 <= cl", "2 <= %d" % cl, 2 <= cl)
    row("own", "cl <= D", "%d <= %d" % (cl, D), cl <= D)
    row("own", "m < 2^(D-cl)", "%d < %d" % (m, 2 ** (D - cl)), m < 2 ** (D - cl))
    row("own", "m <= W1*w1", "%d <= %d" % (m, W1 * w1), m <= W1 * w1)
    row("own", "W1*w1 < m + w1", "%d < %d" % (W1 * w1, m + w1), W1 * w1 < m + w1)
    row("own", "ell <= W3b*w3", "%d <= %d" % (ell, W3b * w3), ell <= W3b * w3)
    row("own", "cl <= W3a*w3", "%d <= %d" % (cl, W3a * w3), cl <= W3a * w3)
    row("own", "ell + 1 <= W4*w4", "%d <= %d" % (ell + 1, W4 * w4), ell + 1 <= W4 * w4)
    row("own", "2 <= W3a", "2 <= %d" % W3a, 2 <= W3a)
    row("own", "P*W4*(Mtrunc(765770679491,20)-1) < trunc",
        "%d < %d   (Mtrunc = %d)" % (P * W4 * (MT - 1), trunc, MT), P * W4 * (MT - 1) < trunc)
    row("own", "trunc <= 2^f", "%d <= %d" % (trunc, 2 ** f), trunc <= 2 ** f)
    row("own", "0 < maskBits", "0 < %d" % maskBits, 0 < maskBits)
    row("own", "maskBits <= f + 1", "%d <= %d" % (maskBits, f + 1), maskBits <= f + 1)
    row("own", "mx + my = m", "%d+%d = %d" % (mx, my, m), mx + my == m)
    row("own", "1 <= mx", "1 <= %d" % mx, 1 <= mx)
    row("own", "1 <= my", "1 <= %d" % my, 1 <= my)
    row("own", "2 <= gradBits", "2 <= %d" % gradBits, 2 <= gradBits)
    row("own", "2 <= w1", "2 <= %d" % w1, 2 <= w1)
    row("own", "2 <= w3", "2 <= %d" % w3, 2 <= w3)
    row("own", "2 <= w4", "2 <= %d" % w4, 2 <= w4)
    row("own", "2 <= ell", "2 <= %d" % ell, 2 <= ell)
    row("own", "1 <= f", "1 <= %d" % f, 1 <= f)
    row("own", "0 < P", "0 < %d" % P, 0 < P)
    row("own", "offL1 = 0", "0 = 0", True)
    row("own", "gradBase = 0", "%d = 0" % L['gradBase'], L['gradBase'] == 0)
    row("own", "top <= dim", "%d <= %d" % (L['top'], L['dim']), L['top'] <= L['dim'])
    row("own", "2 <= mx - my", "2 <= %d" % (mx - my), 2 <= mx - my)
    row("own", "ehLogD < 2^(mx-my)", "%d < %d" % (ehLogD, 2 ** (mx - my)),
        ehLogD < 2 ** (mx - my))
    row("own", "gradBase + 3*gradBits <= expBase",
        "%d <= %d" % (L['gradBase'] + 3 * gradBits, L['expBase']),
        L['gradBase'] + 3 * gradBits <= L['expBase'])
    row("own", "expBase + m <= dlogBase", "%d <= %d" % (L['expBase'] + m, L['dlogBase']),
        L['expBase'] + m <= L['dlogBase'])
    row("own", "dlogBase + 3*(D+2) <= accBase",
        "%d <= %d" % (L['dlogBase'] + 3 * (D + 2), L['accBase']),
        L['dlogBase'] + 3 * (D + 2) <= L['accBase'])
    row("own", "accBase + 3*(f+2) <= resBase",
        "%d <= %d" % (L['accBase'] + 3 * (f + 2), L['resBase']),
        L['accBase'] + 3 * (f + 2) <= L['resBase'])
    row("own", "resBase + 3*(ell+2) <= helpBase",
        "%d <= %d" % (L['resBase'] + 3 * (ell + 2), L['helpBase']),
        L['resBase'] + 3 * (ell + 2) <= L['helpBase'])
    row("own", "helpBase + 3*(ell+2) <= addrBase",
        "%d <= %d" % (L['helpBase'] + 3 * (ell + 2), L['addrBase']),
        L['helpBase'] + 3 * (ell + 2) <= L['addrBase'])
    row("own", "addrBase + w1 <= ppBase", "%d <= %d" % (L['addrBase'] + w1, L['ppBase']),
        L['addrBase'] + w1 <= L['ppBase'])
    row("own", "addrBase + 2*w3 <= ppBase", "%d <= %d" % (L['addrBase'] + 2 * w3, L['ppBase']),
        L['addrBase'] + 2 * w3 <= L['ppBase'])
    row("own", "addrBase + w4 <= ppBase", "%d <= %d" % (L['addrBase'] + w4, L['ppBase']),
        L['addrBase'] + w4 <= L['ppBase'])
    row("own", "ppBase + 2^w1 <= top", "%d <= %d" % (L['ppBase'] + 2 ** w1, L['top']),
        L['ppBase'] + 2 ** w1 <= L['top'])
    row("own", "ppBase + 2^(2*w3) <= top", "%d <= %d" % (L['ppBase'] + 2 ** (2 * w3), L['top']),
        L['ppBase'] + 2 ** (2 * w3) <= L['top'])
    row("own", "ppBase + 2^w4 <= top", "%d <= %d" % (L['ppBase'] + 2 ** w4, L['top']),
        L['ppBase'] + 2 ** w4 <= L['top'])
    row("own", "cb = top + P*<band> + <tail> + f + 1",
        "%d = %d + %d*%d + %d + %d" % (L['cb'], L['top'], P, L['band'], L['tailband'], f + 1),
        L['cb'] == L['top'] + P * L['band'] + L['tailband'] + f + 1)
    lhs = L['cb'] + mx + (mx - 1) * (gradBits - 1) + my + (my - 1) * (gradBits - 1)
    row("own", "cb + mx + (mx-1)*(g-1) + my + (my-1)*(g-1) <= recBase",
        "%d <= %d" % (lhs, L['recBase']), lhs <= L['recBase'])
    row("own", "recBase + (W3a-2)*W3b + 2 <= recTop",
        "%d <= %d" % (L['recBase'] + (W3a - 2) * W3b + 2, L['recTop']),
        L['recBase'] + (W3a - 2) * W3b + 2 <= L['recTop'])
    row("own", "recTop <= dim", "%d <= %d" % (L['recTop'], L['dim']), L['recTop'] <= L['dim'])

    row("CALLEE", "65171 <= 2^cl  (=> pAt(i)-1 < 2^cl for every i)",
        "65171 <= %d" % (2 ** cl), 65171 <= 2 ** cl)
    # ⚠ CORRECTION.  The first version of this block listed ONE absent conjunct.  That was right
    #   about the SPEC half and wrong about the COLUMN: the WELD also needs the two array bindings,
    #   on the circuit side, where the elaborated program reads `Pmod`/`Pm1` and the ledger reads
    #   `pAt`.  `spec gidney2025`'s requires mentions Pmod, Pm1 and pAt ZERO times.
    row("CALLEE", "forall i < P . Pmod[i] = pAt(i)",
        " ".join(str(pAt(i)) for i in range(P)), True)
    row("CALLEE", "forall i < P . Pm1[i] = pAt(i)-1",
        " ".join(str(pAt(i) - 1) for i in range(P)), True)

    if verbose:
        print("── spec gidney2025 `requires` at P=%d maskBits=%d D=%d cl=%d ell=%d w3=%d W3a=%d "
              "W3b=%d w1=%d W1=%d m=%d w4=%d W4=%d f=%d trunc=%d mx=%d my=%d gradBits=%d "
              "ehLogD=%d" % (P, maskBits, D, cl, ell, w3, W3a, W3b, w1, W1, m, w4, W4, f,
                             trunc, mx, my, gradBits, ehLogD))
        print("   layout: %s" % (L,))
        w = max(len(r[1]) for r in rows)
        for src, nm, shown, ok in rows:
            tag = "   " if src == "own" else "  ⚠"
            print("  %s%s  %s  ->  %s" % (tag, "OK " if ok else "RED", nm.ljust(w), shown))
        n_own = sum(1 for r in rows if r[0] == "own")
        n_cal = sum(1 for r in rows if r[0] == "CALLEE")
        print("── %d of %d TRUE  (%d from the block's OWN requires, %d ⚠ from its CALLEE's "
              "and ABSENT from its own)"
              % (sum(1 for r in rows if r[3]), len(rows), n_own, n_cal))
    return all(r[3] for r in rows), rows


# ─────────────────────────────────────────────────────────────────────────────
# §5  THE NEGATIVE CONTROLS — the checker before the claim
# ─────────────────────────────────────────────────────────────────────────────

def controls(i=0, D=17, cl=16, w3=2, W3a=8, W3b=8):
    p, g, md = pAt(i), gpAt(i), pAt(i) - 1
    N = (p - 1) * 2 ** monus(D, cl)

    def forall2(pyl3, pyl2, limit):
        for x0 in range(limit):
            v = pyl2(D, cl, md, x0) % 2 ** cl
            if pyl3(w3, W3a, W3b, i, v) != powMod(g, x0, p):
                return False, x0
        return True, None

    print("── §1 pyLoop2 IS the mod-(pAt-1) reduction it is supposed to be")
    bad = [x0 for x0 in range(N) if pyLoop2(D, cl, md, x0) % 2 ** cl != x0 % md]
    print(f"   {'OK ' if not bad else 'RED'}  pyLoop2(D,cl,pAt-1,x0) % 2^cl == x0 % (pAt-1) "
          f"over all {N}: {len(bad)} counterexamples")

    print("── §2 FOUR PERTURBED TRANSCRIPTIONS, EACH MUST GO RED")
    print(f"   baseline (full {N})                    : "
          f"{'GREEN' if forall2(pyLoop3, pyLoop2, N)[0] else 'RED'}")

    def l3Round_C1(K, w, ii, j, lHi, res):
        pp = pAt(ii); acc = 0
        for k in range(K):
            acc = (acc + lookup3aVal(w, ii, j, k,
                                     lHi * 2 ** w + ((res >> (k * (w + 1))) % 2 ** w))) % pp
        return acc

    def pyLoop3_C1(w, WA, WB, ii, dlog):
        cur = lookup3cVal(ii, dlog % 2 ** (2 * w))
        for u in range(monus(WA, 2)):
            cur = l3Round_C1(WB, w, ii, u + 2, (dlog >> ((u + 2) * w)) % 2 ** w, cur)
        return cur

    def pyLoop3_C2(w, WA, WB, ii, dlog):
        cur = lookup3cVal(ii, dlog % 2 ** w)                    # ONE window, not two
        for u in range(monus(WA, 2)):
            cur = l3Round(WB, w, ii, u + 2, (dlog >> ((u + 2) * w)) % 2 ** w, cur)
        return cur

    def pyLoop3_C3(w, WA, WB, ii, dlog):
        cur = lookup3cVal(ii, dlog % 2 ** (2 * w))
        for u in range(monus(WA, 2)):                            # rounds at u+1, not u+2
            cur = l3Round(WB, w, ii, u + 1, (dlog >> ((u + 1) * w)) % 2 ** w, cur)
        return cur

    def pyLoop2_C4(DD, ccl, mmd, x0):
        return x0                                                # no reduction at all

    for nm, f3, f2 in [("C1 wrong window stride in l3Round", pyLoop3_C1, pyLoop2),
                       ("C2 seed from one window not two ", pyLoop3_C2, pyLoop2),
                       ("C3 rounds at u+1 not u+2        ", pyLoop3_C3, pyLoop2),
                       ("C4 pyLoop2 = identity           ", pyLoop3, pyLoop2_C4)]:
        okShort, _ = forall2(f3, f2, min(4000, N))
        okFull, firstFull = forall2(f3, f2, N)
        verdict = "RED (fires)" if not okFull else "GREEN — CONTROL FAILED"
        note = ""
        if okShort and not okFull:
            note = (f"   ⚠ SILENT at a 4000-point window; fires only at x0={firstFull}"
                    f" = 2^(W3a*w3).  A control window shorter than the property's own"
                    f" modulus proves nothing.")
        print(f"   {nm} : {verdict}{chr(10) + note if note else ''}")


def main():
    # ⚠ A WINDOWS CONSOLE IS cp1252 AND THIS FILE'S OUTPUT IS NOT.  Without this the script
    #   dies in `print`, AFTER the 71192-point loop has run — a green computation and a red
    #   exit, which is the worst of both signals.
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    args = sys.argv[1:]
    i = 0
    if "--i" in args:
        i = int(args[args.index("--i") + 1])
    if "--controls" in args:
        controls(i=i)
        return
    if "--top" in args:
        ok, _ = check_top()
        print("── VERDICT:", "ADMISSIBLE" if ok else "NOT ADMISSIBLE AT THIS POINT")
        sys.exit(0 if ok else 1)
    if "--approx" in args:
        ok, _ = check_approx()
        print("── VERDICT:", "ADMISSIBLE" if ok else "NOT ADMISSIBLE AT THIS POINT")
        sys.exit(0 if ok else 1)
    ok, _ = check(i=i)
    print("── VERDICT:", "ADMISSIBLE" if ok else "NOT ADMISSIBLE AT THIS POINT")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
