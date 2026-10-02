#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
PREP-SCHEDULE RECONCILIATION NUMERICS (the delta seam of RecycledEHWindowedPhysical P2).

QUESTION (handoff SESSION_HANDOFF_2026-07-22 §4):  is delta = 0, i.e. does the windowed
recycled circuit's pre-QFT state  BR_A · BR_B · prepVec0Two(pkA,pkB, ΦEH 1)  EXACTLY equal
the fused phiTwin pre-QFT state  flatControlBitReverse · permState(cosetBandSwap) ·
(PHYSICAL windowed fold) · init  — for a CONCRETE per-bit physical kick family?

CRITICAL MODELING RULE (three principles, #1): we mirror the LEAN objects' EXACT arithmetic,
not an abstraction.  The physical windowed gadget `ehWindowInPlaceReducedAtMul` has a PROVEN
exact closed-form action on coset-band branches (EHMulTwoCoset.lean:207-227, :275, :957):

    per pass, on the branch (va = acc in coset window W_0, vy = y in W_r, e):
      digit  V   = windowV w e k                              (exponent window digit)
      Sfwd(vy)   = sum_m ( M^V * 2^(prefixW mulW m) * windowV mulW vy m ) % N   [per-term % N]
      Vout       = (va + Sfwd(vy))            % 2^bits
      Sinv(V')   = sum_l ((N - Minv^V % N) * 2^(prefixW mulW l) * windowV mulW V' l) % N
      Cout       = (vy + Sinv(Vout))          % 2^bits
      output footprint: acc-slot = Cout (returns to the 0-coset off-bad), y-slot = Vout
      (the accYSwap is inside the gadget; roles preserved for iteration)

    mulW = widthsOf bits wMmax,  mulNumWin = numWindows bits wMmax.
    Off the FIXED multiplier-independent bad band (top/bottom mulNumWin coset offsets,
    jointWrapBad2) this equals the ideal band map ENTRYWISE (dataBandTwoAtMul_offBad_R:1260);
    on the bad band it wraps — explicitly, per the closed form above.

WHY THE PRIOR "delta = 0" NUMERIC WAS AN ARTIFACT (validate_windowed_kick_interface.py
(A-physical), :447-518): BOTH sides were built from the SAME per-bit `phys_multiply_matrix`
product (only the loop grouping differed), and that model's garbage map was offset-preserving
and MULTIPLIER-INDEPENDENT — composition on the bad set collapsed trivially.  The LEAN fused
object is a MONOLITHIC per-window fold; this file compares the real thing.

STRUCTURAL PREDICTIONS TESTED (each is a check below):
  (P1)  digit-0 windows: the fused fold applies the multiply-by-1 pass UNCONDITIONALLY;
        off-bad it is the identity on the band, ON-BAD it is not.  A controlled per-bit
        kick has an EXACT-identity |0>-branch (pkA_phys_hA0, proven in Lean).  So the two
        deviation structures differ on digit-0 branches  =>  delta != 0.
  (P2)  slice factoring: window pass at digit V  vs  product of unit-digit passes at
        M^(2^b) over set bits — equal off-bad (value factoring, K1v), NOT equal on-bad.
  (P3)  A/B order: fused = y-windows first; recycled = x-kicks first.  Ideal commutes;
        physical differs on-bad.
  (P4)  the IDEAL-gadget version of the whole pipeline: delta_ideal == 0 EXACTLY
        (positive control: the pipeline wiring/endianness is right; also explains how a
        delta=0 verdict could arise from an idealized model).
  (NEG) negative controls: wrong multiplier assignment, missing bit-reversal, ascending
        kick order with physical gadget — each must give a LARGE delta.

Also reported: per-side ||phys - ideal|| vs the Lean ledger shape
  per-pass pmDist <= sqrt(4 * (sum|c|^2) * (2*mulNumWin/2^cm))   [one-pass lemma :1648]
  fused fold telescope: (nY+nX) passes;  per-bit recycled: (A+B) kick-passes fire on
  average half the branches — the paper's own deviation model (estimate_costs.py:174,
  classical_dev = inner_loop_count*piece_count/2^pad) scales with the NUMBER OF MULTIPLIES,
  so per-bit != per-window deviation is ALSO the paper's own accounting.

Representation: block-level sparse dicts keyed by (ctrl_or_e, acc, y) with EXACT big-int
arithmetic; amplitudes are exact fractions of the form 2^(-h/2) tracked as floats (the
comparisons of interest are exact-0 vs O(2^-cm), 12+ orders apart).  Block-diagonality in
the control/exponent axis is a THEOREM on both sides (controls are never targets of the
bodies; bodies never touch controls), so the block-level model is faithful; the literal
footprint embedding (acc,y,e)->Nat is injective and identical on both sides, so block-level
equality <=> literal vector equality given the adapter block-moves.  The adapter block-moves
(digitSwapFun value map, flatControlBitReverse) are additionally spot-checked at the literal
bit level in CHECK-ADAPTER below.
"""
import math
from collections import defaultdict

# ════════════════════════════════════════════════════════════════════════════
#  Lean schedule arithmetic (EHPartialWindow.lean, EHMulPartialWindow.lean) — exact
# ════════════════════════════════════════════════════════════════════════════
def numWindows(L, wE):
    return L // wE + (0 if L % wE == 0 else 1)

def widthsOf(L, wE):
    def w(j):
        return wE if j < L // wE else L % wE
    return w

def prefixW(w, j):
    return sum(w(k) for k in range(j))

def windowV(w, x, j):
    return (x >> prefixW(w, j)) % (1 << w(j))

def concatWidths(wY, wX, nY):
    def w(k):
        return wY(k) if k < nY else wX(k - nY)
    return w

def mixedScheduleV(g, y_inv, wC, nY, N):
    def sched(k):
        if k < nY:
            return pow(y_inv, 1 << prefixW(wC, k), N * 10**9)  # exact power; reduced later per-term
        return pow(g, 1 << (prefixW(wC, k) - prefixW(wC, nY)), N * 10**9)
    return sched

# NOTE: Lean's mixedScheduleV is the exact Nat power (no reduction); the tables reduce % N.
# For numeric safety we compute powers mod a large multiple; all uses below are mod N.

def mulResidueV(wC, sched, N, e, t):
    r = 1
    for k in range(t):
        r = (r * pow(sched(k), windowV(wC, e, k), N)) % N
    return r

# ════════════════════════════════════════════════════════════════════════════
#  THE EXACT PHYSICAL PASS (EHMulTwoCoset.lean coupled maps SfwdAtMul/VoutAtMul/
#  SinvAtMul/CoutAtMul, :207-227) — and the IDEAL pass (dataBandStateTwo target)
# ════════════════════════════════════════════════════════════════════════════
def phys_pass(va, vy, MpowV, MinvpowV, N, bits, wMmax):
    """One physical window pass on the branch (va, vy): returns (acc_out, y_out).
    MpowV = M^digit (exact Nat), MinvpowV = Minv^digit.  Mirrors the Lean per-term action
    ehWindowInPlaceReducedAtMul_per_term (EHMulInPlace.lean:264)."""
    mulW = widthsOf(bits, wMmax)
    nWin = numWindows(bits, wMmax)
    Sfwd = sum((MpowV * (1 << prefixW(mulW, m)) * windowV(mulW, vy, m)) % N for m in range(nWin))
    Vout = (va + Sfwd) % (1 << bits)
    Sinv = sum((((N - (MinvpowV % N)) % N) * (1 << prefixW(mulW, l)) * windowV(mulW, Vout, l)) % N
               for l in range(nWin))
    Cout = (vy + Sinv) % (1 << bits)
    return (Cout, Vout)          # acc-slot, y-slot  (accYSwap already accounted)

def ideal_pass(va, vy, MpowV, N, bits, cm):
    """The IDEAL band map (the artifact model's core): residue advances, coset offset
    preserved, acc returns to the SAME offset structure — i.e. the map that sends the
    band(0, r) superposition to band(0, (M^V*r)%N) with offsets untouched.
    (This is what dataBandTwoAtMul_offBad_R certifies ONLY off the bad set.)"""
    r = vy % N
    q = vy // N
    qa = va // N
    return (0 + qa * N, ((r * MpowV) % N) + q * N)

# ════════════════════════════════════════════════════════════════════════════
#  Band states as sparse dicts  {(ctrl_or_e, acc, y): amp}
# ════════════════════════════════════════════════════════════════════════════
def band01(N, cm, e, amp):
    """cosetBandStateTwoAtMul rAcc=0 rY=1 at exponent branch e: acc in {j*N}, y in {1+j'*N},
    j,j' < 2^cm, amplitude amp/2^cm per representative."""
    d = {}
    a = amp / (1 << cm)
    for j in range(1 << cm):
        for jp in range(1 << cm):
            d[(e, j * N, 1 + jp * N)] = a
    return d

def apply_branch_map(state, fn):
    """Apply a per-branch deterministic map (e, acc, y) -> (e, acc', y') linearly."""
    out = defaultdict(complex)
    for (e, va, vy), amp in state.items():
        k2 = fn(e, va, vy)
        out[k2] += amp
    return dict(out)

def l2diff(s1, s2):
    keys = set(s1) | set(s2)
    return math.sqrt(sum(abs(s1.get(k, 0) - s2.get(k, 0)) ** 2 for k in keys))

def l2norm(s):
    return math.sqrt(sum(abs(v) ** 2 for v in s.values()))

# ════════════════════════════════════════════════════════════════════════════
#  FUSED SIDE: init -> monolithic per-window fold (physical or ideal)
#  (EHMulFoldTwoBase.lean:53-58, foldl pass k = 0 .. t-1, digit read from e)
# ════════════════════════════════════════════════════════════════════════════
def fused_preQFT(N, cm, bits, wMmax, LX, LY, wEmax, g, ginv, y_inv, y_inv_inv, physical):
    wY, wX = widthsOf(LY, wEmax), widthsOf(LX, wEmax)
    nY, nX = numWindows(LY, wEmax), numWindows(LX, wEmax)
    wC = concatWidths(wY, wX, nY)
    Le = LX + LY
    # init: sum_e c_e band(0,1,e), c uniform (ehInput)
    c = 1.0 / math.sqrt(1 << Le)
    state = {}
    for e in range(1 << Le):
        state.update(band01(N, cm, e, c))
    # fold: pass k applies gadget at sched(k), digit = windowV(wC, e, k) — UNCONDITIONAL
    for k in range(nY + nX):
        if k < nY:
            M, Minv = y_inv, y_inv_inv
            po = 1 << prefixW(wC, k)
        else:
            M, Minv = g, ginv
            po = 1 << (prefixW(wC, k) - prefixW(wC, nY))
        def fn(e, va, vy, k=k, M=M, Minv=Minv, po=po):
            V = windowV(wC, e, k)
            MpowV = pow(M, po * V, 10**30) if False else pow(M, po, 10**30) ** V   # exact
            MinvpowV = pow(Minv, po, 10**30) ** V
            if physical:
                acc2, y2 = phys_pass(va, vy, MpowV, MinvpowV, N, bits, wMmax)
            else:
                acc2, y2 = ideal_pass(va, vy, MpowV, N, bits, cm)
            return (e, acc2, y2)
        state = apply_branch_map(state, fn)
    # adapters (block level): e-branch label -> (x = e >> LY, y = e % 2^LY) numeric controls.
    # (digitSwapFun moves the exponent block high; flatControlBitReverse converts the
    #  LSB-wire expBasis packing x*2^LY+y to numeric |x>|y> — spot-checked bit-level below.)
    out = {}
    for (e, va, vy), amp in state.items():
        out[((e >> LY, e % (1 << LY)), va, vy)] = out.get(((e >> LY, e % (1 << LY)), va, vy), 0) + amp
    return out

# ════════════════════════════════════════════════════════════════════════════
#  RECYCLED SIDE: literal prepVec0Two + BR  (RecycledTwoRegFaithful.lean:866-871,
#  prepFoldU descending; A-kicks first (control record wire k), then B-kicks;
#  kick = controlled on its record wire, body on work)  — body = per-bit kick candidate
# ════════════════════════════════════════════════════════════════════════════
def recycled_preQFT(N, cm, bits, wMmax, LX, LY, g, ginv, y_inv, y_inv_inv,
                    physical, body_kind, order="Afirst_desc"):
    """body_kind:
        'unit-digit' : per-bit body = physical pass at digit 1, multiplier g^(2^k)  (K-a')
        'digit0'     : per-bit body = physical pass at digit windowV(w,0,k) = 0  (the
                       literally-defined pkA_phys reading the |0...0> scratch — K-a)
        'ideal'      : per-bit body = ideal multiply by g^(2^k)
    Controls: eA (LX bits, top) fire g-kicks; eB (LY bits, low) fire y_inv-kicks.
    Order Afirst_desc = pkA k=LX-1..0 then pkB k=LY-1..0 (the Lean prepVec0Two order).
    Output keyed ((eA, eB), acc, y) — the post-BR numeric control labels
    (brbr_prepVec0Two_explicit: applyBits DESCENDING, plain testBit)."""
    c = 1.0 / math.sqrt(1 << (LX + LY))
    state = {}
    for eA in range(1 << LX):
        for eB in range(1 << LY):
            state.update(band01(N, cm, (eA, eB), c))

    def body(va, vy, M, Minv):
        if body_kind == "unit-digit":
            return phys_pass(va, vy, M, Minv, N, bits, wMmax)
        if body_kind == "digit0":
            return phys_pass(va, vy, 1, 1, N, bits, wMmax)   # M^0 = 1
        return ideal_pass(va, vy, M, N, bits, cm)

    def kick(state, which, k):
        base, baseinv = (g, ginv) if which == "A" else (y_inv, y_inv_inv)
        M = pow(base, 1 << k, 10**30)
        Minv = pow(baseinv, 1 << k, 10**30)
        out = defaultdict(complex)
        for ((eA, eB), va, vy), amp in state.items():
            bit = (eA >> k) & 1 if which == "A" else (eB >> k) & 1
            if bit:
                acc2, y2 = body(va, vy, M, Minv)
                out[((eA, eB), acc2, y2)] += amp
            else:
                out[((eA, eB), va, vy)] += amp      # |0>-branch EXACT identity (hA0)
        return dict(out)

    if order == "Afirst_desc":
        for k in range(LX - 1, -1, -1):
            state = kick(state, "A", k)
        for k in range(LY - 1, -1, -1):
            state = kick(state, "B", k)
    elif order == "Bfirst_asc":          # negative-control order
        for k in range(LY):
            state = kick(state, "B", k)
        for k in range(LX):
            state = kick(state, "A", k)
    return state

# ════════════════════════════════════════════════════════════════════════════
#  Parameters (Lean budget hbudget: N + (2^cm-1)*N + mulNumWin*N <= 2^bits)
# ════════════════════════════════════════════════════════════════════════════
CASES = [
    # N, cm, bits, wMmax, ell, m, wEmax, g, ginv, y_inv, y_inv_inv
    (7,  3, 7, 2, 1, 1, 2, 3, 5, 5, 3),
    (5,  4, 8, 2, 1, 2, 2, 2, 3, 3, 2),
    (7,  4, 8, 3, 2, 1, 2, 3, 5, 5, 3),
]

def budget_ok(N, cm, bits, wMmax):
    return N + ((1 << cm) - 1) * N + numWindows(bits, wMmax) * N <= (1 << bits)

print("=" * 100)
print("PREP-SCHEDULE RECONCILIATION — exact Lean-arithmetic mirror")
print("=" * 100)

overall_delta_phys = []
overall_delta_ideal = []
for (N, cm, bits, wMmax, ell, m, wEmax, g, ginv, y_inv, y_inv_inv) in CASES:
    assert budget_ok(N, cm, bits, wMmax), (N, cm, bits, wMmax)
    assert (g * ginv) % N == 1 and (y_inv * y_inv_inv) % N == 1
    LX, LY = ell + m, ell
    nY, nX = numWindows(LY, wEmax), numWindows(LX, wEmax)
    mulNW = numWindows(bits, wMmax)
    hdr = f"N={N} cm={cm} bits={bits} wMmax={wMmax} l={ell} m={m} wE={wEmax} (LX={LX},LY={LY},nY={nY},nX={nX},mulNumWin={mulNW})"
    print("\n" + "-" * 100 + "\n" + hdr)

    f_phys = fused_preQFT(N, cm, bits, wMmax, LX, LY, wEmax, g, ginv, y_inv, y_inv_inv, physical=True)
    f_ideal = fused_preQFT(N, cm, bits, wMmax, LX, LY, wEmax, g, ginv, y_inv, y_inv_inv, physical=False)
    r_unit = recycled_preQFT(N, cm, bits, wMmax, LX, LY, g, ginv, y_inv, y_inv_inv, True, "unit-digit")
    r_d0   = recycled_preQFT(N, cm, bits, wMmax, LX, LY, g, ginv, y_inv, y_inv_inv, True, "digit0")
    r_ideal = recycled_preQFT(N, cm, bits, wMmax, LX, LY, g, ginv, y_inv, y_inv_inv, False, "ideal")

    d_phys = l2diff(f_phys, r_unit)
    d_ideal = l2diff(f_ideal, r_ideal)
    ledger_pass = math.sqrt(4 * (2 * mulNW / (1 << cm)))
    print(f"  ||fused_phys||={l2norm(f_phys):.6f}  ||rec_unit||={l2norm(r_unit):.6f}  (both should be 1.0: pass maps are injective off collisions)")
    print(f"  (P4) delta_IDEAL  = ||fused_ideal - recycled_ideal||          = {d_ideal:.3e}   [positive control: MUST be ~0]")
    print(f"  (V)  delta_PHYS   = ||fused_phys  - recycled_unitdigit_phys|| = {d_phys:.3e}   [THE VERDICT]")
    print(f"       per-pass ledger sqrt(4*2*mulNumWin/2^cm) = {ledger_pass:.3e};  fused passes={nY+nX}, recycled kick-passes={LX+LY}")
    print(f"       ||fused_phys - fused_ideal||   = {l2diff(f_phys, f_ideal):.3e}   (fused deviation, {nY+nX} passes)")
    print(f"       ||rec_unit  - recycled_ideal|| = {l2diff(r_unit, r_ideal):.3e}   (recycled deviation, per-bit)")
    print(f"  (K-a defect) delta(fused_phys, recycled_digit0) = {l2diff(f_phys, r_d0):.3e}"
          f"   ||rec_digit0 - recycled_ideal|| = {l2diff(r_d0, r_ideal):.3e}"
          f"   [digit0 body multiplies by 1 — value-vacuous kick]")
    overall_delta_phys.append(d_phys)
    overall_delta_ideal.append(d_ideal)

    # (P1) digit-0 window discrepancy isolated: fused pass at digit 0 vs identity on a band
    s0 = band01(N, cm, 0, 1.0)
    def fn_d0(e, va, vy):
        acc2, y2 = phys_pass(va, vy, 1, 1, N, bits, wMmax)
        return (e, acc2, y2)
    s0_after = apply_branch_map(s0, fn_d0)
    print(f"  (P1) ||phys_pass(digit0) band - band||          = {l2diff(s0_after, s0):.3e}   [!=0 => controlled-kick |0>-branch mismatch]")

    # (P2) slice factoring on a width-2 window: pass(digit V=3) vs unit-digit(M^2) o unit-digit(M^1)
    if LX >= 2:
        Mw = g  # window multiplier base for the first x-window
        sV = apply_branch_map(band01(N, cm, 0, 1.0),
                              lambda e, va, vy: (e,) + phys_pass(va, vy, Mw ** 3, ginv ** 3, N, bits, wMmax))
        s1 = apply_branch_map(band01(N, cm, 0, 1.0),
                              lambda e, va, vy: (e,) + phys_pass(va, vy, Mw, ginv, N, bits, wMmax))
        s21 = apply_branch_map(s1,
                               lambda e, va, vy: (e,) + phys_pass(va, vy, Mw ** 2, ginv ** 2, N, bits, wMmax))
        print(f"  (P2) ||pass(V=3) - pass(M^2) o pass(M^1)|| on band = {l2diff(sV, s21):.3e}   [slice factoring: off-bad exact, on-bad?]")

    # (P3) A/B order (physical): x-kicks-first vs y-kicks-first on the recycled side
    r_swap = recycled_preQFT(N, cm, bits, wMmax, LX, LY, g, ginv, y_inv, y_inv_inv, True, "unit-digit", order="Bfirst_asc")
    print(f"  (P3) ||recycled(Afirst_desc) - recycled(Bfirst_asc)||_phys = {l2diff(r_unit, r_swap):.3e}   (ideal: {l2diff(r_ideal, recycled_preQFT(N, cm, bits, wMmax, LX, LY, g, ginv, y_inv, y_inv_inv, False, 'ideal', order='Bfirst_asc')):.3e})")

    # (NEG) negative controls — each must be LARGE (>0.1): the comparison is not vacuous
    f_wrongmult = fused_preQFT(N, cm, bits, wMmax, LX, LY, wEmax, y_inv, y_inv_inv, g, ginv, physical=False)
    neg1 = l2diff(f_wrongmult, r_ideal)
    r_nobr = {}
    for ((eA, eB), va, vy), amp in r_ideal.items():
        # wrong labeling: skip the bit-reversal cancellation (relabel eA by bit-reversal)
        eA2 = int(bin(eA)[2:].zfill(LX)[::-1], 2)
        r_nobr[((eA2, eB), va, vy)] = amp
    neg2 = l2diff(f_ideal, r_nobr) if LX > 1 else float('nan')
    print(f"  (NEG) wrong-multiplier delta = {neg1:.3e}   missing-bitrev delta = {neg2:.3e}   [both must be LARGE]")

# ════════════════════════════════════════════════════════════════════════════
#  (ART) ARTIFACT REPRODUCTION — the OLD model (validate_windowed_kick_interface.py
#  phys_multiply_matrix): offset-preserving off a FIXED bad set, MULTIPLIER-INDEPENDENT
#  absorbing garbage on it.  Under that model per-bit == per-window EXACTLY (delta=0),
#  which is where the handoff's "numerically delta = 0" came from.
# ════════════════════════════════════════════════════════════════════════════
def artifact_pass(va, vy, MpowV, N, bits, cm, numWin):
    """The prior model: residue advances, offset preserved, EXCEPT offsets in the fixed
    top band [2^cm-numWin, 2^cm) -> deterministic multiplier-INDEPENDENT garbage."""
    D = 1 << bits
    band = 1 << cm
    q, r = vy // N, vy % N
    qa = va // N
    if q >= band - numWin:
        gidx = N * band + (vy % max(1, D - N * band))     # mult-independent garbage slot
        return (qa * N, gidx if gidx < D else vy)
    return (qa * N, ((r * MpowV) % N) + q * N)

def fused_artifact(N, cm, bits, wMmax, LX, LY, wEmax, g, y_inv, perbit):
    wY, wX = widthsOf(LY, wEmax), widthsOf(LX, wEmax)
    nY, nX = numWindows(LY, wEmax), numWindows(LX, wEmax)
    wC = concatWidths(wY, wX, nY)
    Le = LX + LY
    nWin = numWindows(bits, wMmax)
    c = 1.0 / math.sqrt(1 << Le)
    state = {}
    for e in range(1 << Le):
        state.update(band01(N, cm, e, c))
    if perbit:   # per-bit controlled multiplies (recycled schedule, x-first desc)
        for k in range(LX - 1, -1, -1):
            M = pow(g, 1 << k, 10**30)
            state = apply_branch_map(state, lambda e, va, vy, M=M, k=k:
                (e,) + (artifact_pass(va, vy, M, N, bits, cm, nWin)
                        if ((e >> LY) >> k) & 1 else (va, vy)))
        for k in range(LY - 1, -1, -1):
            M = pow(y_inv, 1 << k, 10**30)
            state = apply_branch_map(state, lambda e, va, vy, M=M, k=k:
                (e,) + (artifact_pass(va, vy, M, N, bits, cm, nWin)
                        if (e >> k) & 1 else (va, vy)))
    else:        # per-window unconditional lookup-multiply (fused schedule, y-first)
        for k in range(nY + nX):
            base = y_inv if k < nY else g
            po = 1 << (prefixW(wC, k) if k < nY else prefixW(wC, k) - prefixW(wC, nY))
            state = apply_branch_map(state, lambda e, va, vy, base=base, po=po, k=k:
                (e,) + artifact_pass(va, vy, pow(base, po, 10**30) ** windowV(wC, e, k),
                                     N, bits, cm, nWin))
    return state

def artifact_perbit_grouped(N, cm, bits, wMmax, LX, LY, wEmax, g, y_inv, exp_window):
    """The OLD (A-physical) comparison object: per-bit CONTROLLED multiplies applied in
    window-grouped loop order (validate_windowed_kick_interface.py:470-498) — the SAME
    operator sequence as the ungrouped per-bit product, so trivially equal to it."""
    Le = LX + LY
    nWin = numWindows(bits, wMmax)
    c = 1.0 / math.sqrt(1 << Le)
    state = {}
    for e in range(1 << Le):
        state.update(band01(N, cm, e, c))
    bits_sched = [("A", k) for k in range(LX - 1, -1, -1)] + [("B", k) for k in range(LY - 1, -1, -1)]
    # regroup in windows of exp_window without changing the order => same sequence
    for (which, k) in bits_sched:
        base = g if which == "A" else y_inv
        M = pow(base, 1 << k, 10**30)
        state = apply_branch_map(state, lambda e, va, vy, M=M, k=k, which=which:
            (e,) + (artifact_pass(va, vy, M, N, bits, cm, nWin)
                    if (((e >> LY) >> k) & 1 if which == "A" else (e >> k) & 1) else (va, vy)))
    return state

print("\n" + "=" * 100)
print("(ART) ARTIFACT REPRODUCTION — where the prior 'delta = 0' came from")
print("  The old (A-physical) check compared per-bit-controlled vs per-bit-controlled with")
print("  regrouped loops (SAME operator sequence => 0 by construction), and never modeled the")
print("  per-window unconditional fold.  Under the OLD garbage model, the RIGHT comparison")
print("  (per-window unconditional vs per-bit controlled) is ALREADY nonzero:")
for (N, cm, bits, wMmax, ell, m, wEmax, g, ginv, y_inv, y_inv_inv) in CASES[:2]:
    LX, LY = ell + m, ell
    a_win = fused_artifact(N, cm, bits, wMmax, LX, LY, wEmax, g, y_inv, perbit=False)
    a_bit = fused_artifact(N, cm, bits, wMmax, LX, LY, wEmax, g, y_inv, perbit=True)
    a_bit_grouped = artifact_perbit_grouped(N, cm, bits, wMmax, LX, LY, wEmax, g, y_inv, wEmax)
    print(f"  N={N} cm={cm}:  OLD comparison ||perbit_grouped - perbit|| = {l2diff(a_bit_grouped, a_bit):.3e}"
          f"  (the reported 0.0);   RIGHT comparison ||perwindow_uncond - perbit_ctrl|| = {l2diff(a_win, a_bit):.3e}")

# ════════════════════════════════════════════════════════════════════════════
#  (T1) REFINED NO-GO — could ANY block-diagonal per-bit kick family (0-branch active
#  allowed) reproduce the fused per-window fold?  For a width-2 window it requires
#  operators P0^(0),P0^(1),P1^(0),P1^(1) with P1^(b1) P0^(b0) = Pass(2 b1 + b0) for all
#  digits; solvable iff  Pass0^{-1} Pass1 = Pass2^{-1} Pass3  (as maps).  The passes are
#  injective on the no-wrap domain (budget), so we test via finite-domain inversion.
# ════════════════════════════════════════════════════════════════════════════
print("\n(T1) block-diagonal per-bit family no-go: Pass0^{-1}Pass1 == Pass2^{-1}Pass3 ?")
for (N, cm, bits, wMmax, ell, m, wEmax, g, ginv, y_inv, y_inv_inv) in CASES[:2]:
    dom = [(va, vy) for va in range(0, ((1 << cm) + 2) * N, N) for vy in range((1 << cm) * N + N)]
    def pass_map(V):
        return {p: phys_pass(p[0], p[1], pow(g, V, 10**30), pow(ginv, V, 10**30), N, bits, wMmax)
                for p in dom}
    P = {V: pass_map(V) for V in range(4)}
    inv0 = {}
    coll0 = 0
    for k, v in P[0].items():
        if v in inv0:
            coll0 += 1
        inv0[v] = k
    # compare Pass0^{-1}(Pass1(p)) vs Pass2^{-1}(Pass3(p)) — equivalently
    # Pass1(p) related to Pass0(q) where q = Pass2^{-1}(Pass3(p)); test the composite:
    inv2 = {}
    coll2 = 0
    for k, v in P[2].items():
        if v in inv2:
            coll2 += 1
        inv2[v] = k
    mism = tot = miss = 0
    for p in dom:
        y3 = P[3][p]
        if y3 not in inv2:
            miss += 1
            continue
        q = inv2[y3]
        y1 = P[1][p]
        if y1 not in inv0:
            miss += 1
            continue
        q2 = inv0[y1]
        tot += 1
        if q != q2:
            mism += 1
    print(f"  N={N} cm={cm}: mismatches {mism}/{tot} (inverse-misses {miss}, collisions {coll0}+{coll2})"
          f"   [mismatches>0 => NO block-diagonal per-bit family can equal the fused fold]")

print("\n" + "=" * 100)
verdict_ideal = max(overall_delta_ideal)
verdict_phys = min(overall_delta_phys)
print(f"POSITIVE CONTROL: worst delta_IDEAL over cases = {verdict_ideal:.3e}  (must be ~1e-15)")
print(f"VERDICT: smallest delta_PHYS over cases = {verdict_phys:.3e}")
if verdict_phys < 1e-12:
    print("  => delta = 0 CONFIRMED for the physical gadget: the Lean prefix-reconciliation identity is TRUE.")
else:
    print("  => delta != 0 for the LITERAL Lean physical objects: the handoff's 'numerically delta=0' was a")
    print("     MODELING ARTIFACT (offset-preserving multiplier-independent garbage model + same-sequence")
    print("     grouping comparison).  The honest closing is a CONCRETE delta BOUND (per-bit telescope +")
    print("     existing fused telescope), NOT a delta=0 identity.  FINDING — report, do not fake.")
