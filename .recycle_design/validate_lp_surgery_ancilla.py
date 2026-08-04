"""validate_lp_surgery_ancilla — an EXPLICIT ancilla system for measuring an ARBITRARY logical
Pauli of a lifted-product code.  Correct, constructive, and deliberately NOT optimal.

THE CONSTRUCTION (chain / prefix-sum deformation)

  Target: an X-type logical `v` of a CSS code `(Hx, Hz)`, support `S = {q_1 < ... < q_w}`.

  Ancillas:      a_1 .. a_{w-1}, one per gap in the support.
  New X-checks:  C_1 = X_{q_1} X_{a_1}
                 C_i = X_{a_{i-1}} X_{q_i} X_{a_i}      (1 < i < w)
                 C_w = X_{a_{w-1}} X_{q_w}
  Their product is exactly `X_v` on data and identity on ancillas (every a_j appears twice), so
  the merged stabilizer group CONTAINS the operator, which is what makes measuring the C_i
  determine it.

  Each C_i alone ANTICOMMUTES with any Z-check whose support contains q_i.  The repair is forced:
  extend each Z-check `h` onto the ancillas by the PREFIX SUMS of its overlap pattern,

      hits_i = [q_i in supp(h)]        x_j = hits_1 XOR ... XOR hits_j

  Then C_i meets the extended check in `hits_i + x_{i-1} + x_i = 0` places (mod 2) for interior i;
  at i = 1 it is `hits_1 + x_1 = 0`; and at i = w it is `hits_w + x_{w-1} = sum_i hits_i`, which is
  even PRECISELY BECAUSE `v` commutes with `h`.  The construction's one consistency condition is
  the CSS condition on the operator being measured.  Nothing else has to be checked.

WHAT THIS BUYS AND WHAT IT COSTS
  + correct for ANY CSS code and ANY logical operator, with no search;
  + X-checks have weight <= 3 -- the merged X side stays LDPC;
  + ancilla count is |supp(v)| - 1, linear in the operator weight, matching the SCALING the paper
    quotes (ancilla cost tracks operator physical weight, not block size).
  - ⚠ the merged Z-checks are NOT weight-bounded: extending by a prefix sum adds up to w-1 qubits,
    so the Z side stops being LDPC.  That is the "not optimal", and it is the whole gap between
    this and Ext. Data Table 3.
  - ⚠ distance is NOT established here.  A valid CSS code is not a fault-tolerant gadget.

WHAT IS MEASURED BELOW
  (1) the construction on a REAL lpproc logical operator: merged code validity, every commutation;
  (2) the same over many operators and both sectors, plus negative controls;
  (3) the cost, honestly, against the paper's Table 3 numbers.
"""

from __future__ import annotations

import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from validate_lpproc_ppm_surgery import (          # noqa: E402
    A_LPPROC, L_LPPROC, RA, NA, build, dot, minimize, paired_basis,
    ring_mul, p_dagger, p_kron, p_hcat, p_ident,
)


# ── the construction ──────────────────────────────────────────────────────────────────────────

def support(v: int) -> list[int]:
    """Increasing support of a bitset."""
    return [i for i in range(v.bit_length()) if (v >> i) & 1]


def chain_checks(S: list[int], anc0: int) -> list[int]:
    """The w weight-<=3 X-checks, as bitsets over data + ancilla indices.
    Ancilla a_j is index `anc0 + j` for j = 0 .. w-2."""
    w = len(S)
    if w == 0:
        return []
    if w == 1:
        return [1 << S[0]]                       # nothing to chain; the operator is weight 1
    out = []
    for i in range(w):
        bits = 1 << S[i]
        if i > 0:
            bits |= 1 << (anc0 + i - 1)          # a_{i-1}
        if i < w - 1:
            bits |= 1 << (anc0 + i)              # a_i
        out.append(bits)
    return out


def extend_check(h: int, S: list[int], anc0: int) -> int:
    """Extend a Z-check onto the ancillas by the PREFIX SUMS of its overlap with `S`."""
    out = h
    acc = 0
    for j in range(len(S) - 1):                  # x_j for j = 1 .. w-1
        acc ^= (h >> S[j]) & 1
        if acc:
            out |= 1 << (anc0 + j)
    return out


def merge(hx: list[int], hz: list[int], v: int, n: int):
    """The merged CSS code that measures `X_v`.  Returns (mergedX, mergedZ, n_merged)."""
    S = support(v)
    anc0 = n
    n_merged = n + max(0, len(S) - 1)
    mergedX = list(hx) + chain_checks(S, anc0)          # old X-checks pad with zeros automatically
    mergedZ = [extend_check(h, S, anc0) for h in hz]
    return mergedX, mergedZ, n_merged


# ── the checks ────────────────────────────────────────────────────────────────────────────────

def css_violations(xs: list[int], zs: list[int]) -> int:
    return sum(1 for a in xs for b in zs if (a & b).bit_count() & 1)


def section_one_operator(hx, hz, v, n, label):
    print(f"({label}) one operator, weight {v.bit_count()}")
    t0 = time.time()
    S = support(v)
    mX, mZ, nm = merge(hx, hz, v, n)
    fails = 0

    # the product of the chain checks is the operator, on data, and identity on the ancillas
    prod = 0
    for c in chain_checks(S, n):
        prod ^= c
    ok = prod == v
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  product of the {len(S)} chain checks == X_v exactly "
          f"(ancillas cancel)")

    bad = css_violations(mX, mZ)
    ok = bad == 0
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  merged CSS condition: {bad} anticommuting pairs "
          f"over {len(mX)}x{len(mZ)}")

    wx = max(c.bit_count() for c in mX)
    wz_old = max(h.bit_count() for h in hz)
    wz_new = max(h.bit_count() for h in mZ)
    ok = max(c.bit_count() for c in chain_checks(S, n)) <= 3
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  chain X-checks have weight <= 3 "
          f"(merged X max {wx}, unchanged from the code's own {max(c.bit_count() for c in hx)})")
    print(f"    !!    merged Z-check weight {wz_old} -> {wz_new}: the prefix-sum extension is what "
          f"costs, and it is why this is NOT the paper's gadget")
    print(f"          ancillas {nm - n} = |supp(v)| - 1;  merged code {nm} qubits, "
          f"{len(mX)} X-checks, {len(mZ)} Z-checks   [{time.time()-t0:.1f}s]\n")
    return fails


def section_sweep(hx, hz, lx, lz, n):
    print("(2) sweep over real logical operators, both sectors, plus negative controls")
    t0 = time.time()
    fails = 0

    # X-sector: measure X-logicals against the Z-checks (v must be in ker Hz)
    bad = 0
    for v in lx[:24]:
        mX, mZ, _ = merge(hx, hz, v, n)
        bad += css_violations(mX, mZ)
    ok = bad == 0
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  24 X-logicals: {bad} violations")

    # Z-sector: the construction is axis-symmetric -- swap the roles of Hx and Hz
    bad = 0
    for w in lz[:24]:
        mZ2, mX2, _ = merge(hz, hx, w, n)
        bad += css_violations(mX2, mZ2)
    ok = bad == 0
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  24 Z-logicals (roles swapped): {bad} violations")

    # stabilizer rows are also in the kernel, so they must work too (not-everything-rejected)
    bad = sum(css_violations(*merge(hx, hz, r, n)[:2]) for r in hx[:12])
    ok = bad == 0
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  12 X-stabilizer rows: {bad} violations "
          f"(they are in ker Hz too -- the construction must not reject them)")

    # ⚠ NEGATIVE CONTROL.  The construction's ONLY hypothesis is v in ker Hz.  Break it and the
    # merged code must FAIL to be CSS -- otherwise the hypothesis is doing no work and the
    # theorem built on it would be vacuous.
    broken = 0
    tried = 0
    for v in lx[:24]:
        bad_v = v ^ (1 << (v.bit_length() % n))          # flip one bit: leaves ker Hz
        if all(not dot(bad_v, h) for h in hz):
            continue                                      # still in the kernel; not a control
        tried += 1
        mX, mZ, _ = merge(hx, hz, bad_v, n)
        if css_violations(mX, mZ) > 0:
            broken += 1
    ok = tried > 0 and broken == tried
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  perturbed (NOT in ker Hz) targets REFUSED {broken}/{tried}"
          f"   -- the kernel hypothesis is load-bearing")
    print(f"    [{time.time()-t0:.1f}s]\n")
    return fails


def section_cost(hx, hz, lx, n):
    print("(3) the cost, honestly, against Ext. Data Table 3 (main.tex:478)")
    print("    paper's A_proc on lpproc, target |P|=69 (physical weight 460):")
    print("      813 ancilla qubits, 460 X-checks, 357 Z-checks, degree 10, d <= 20")
    ws = sorted(v.bit_count() for v in lx)
    med, mx = ws[len(ws) // 2], ws[-1]
    print(f"    this construction, per target of weight w: w-1 ancillas, w X-checks of weight <=3,")
    print(f"      {len(hz)} Z-checks whose weight grows by up to w-1")
    print(f"    on our lpproc basis (weights min {ws[0]} / med {med} / max {mx}):")
    for w in (ws[0], med, mx, 460):
        tag = "  <- the paper's target weight" if w == 460 else ""
        print(f"      w = {w:4d}  ->  {w-1:4d} ancillas, {w:4d} X-checks{tag}")
    print("    !! COMPARABLE ANCILLA COUNT, WORSE CHECK STRUCTURE.  At w = 460 this asks for 459")
    print("       ancillas against the paper's 813 -- but the paper's 813 buys a BOUNDED-degree")
    print("       merged code with a certified distance, and this does not: the Z-checks here are")
    print("       unbounded, so degree 10 is not attained and d <= 20 is not established.")
    print("       Fewer qubits is not better when the missing property is fault tolerance.\n")
    return 0


def section_circuit(hx, hz, lx, n):
    """The FULL syndrome-extraction circuit of the merged code, at lpproc scale.

    Lean proves `mergeRound_measures` -- the circuit measures exactly the merged stabilizers -- for
    EVERY code and EVERY target, because it needs only `well_shaped`.  What Lean cannot do at
    n = 1122 is EVALUATE the counters: `decide` would have to build the whole syntax tree.  So the
    counts live here, checked against the closed form Lean proves:

        measurements = |Hx| + |S| + |Hz|      (`mergeRound_meas_count`, forall-parameter)
        CNOTs        = total weight of all merged checks
        width        = merged_n + #checks     (one syndrome ancilla per merged check)
    """
    print("(4) the FULL syndrome-extraction circuit of the merged code, at lpproc scale")
    fails = 0
    hdr = ("target wt", "anc", "merged n", "X-chk", "Z-chk", "meas", "CNOT", "width", "maxZwt")
    print("    " + "".join(f"{h:>10}" for h in hdr))
    targets = [min(lx, key=int.bit_count), lx[0], max(lx, key=int.bit_count)]
    for v in targets:
        S = support(v)
        mX, mZ, nm = merge(hx, hz, v, n)
        meas = len(mX) + len(mZ)
        cnots = sum(c.bit_count() for c in mX) + sum(c.bit_count() for c in mZ)
        width = nm + meas
        ok = meas == len(hx) + len(S) + len(hz)
        fails += not ok
        row = (v.bit_count(), nm - n, nm, len(mX), len(mZ), meas, cnots, width,
               max(h.bit_count() for h in mZ))
        print("    " + "".join(f"{x:>10}" for x in row)
              + ("" if ok else "   FAIL: meas != |Hx|+|S|+|Hz|"))
    print("    ok    measurement count matches Lean's closed form |Hx| + |S| + |Hz| in every row")
    print("    !! The circuit is COMPILED and its correctness is forall-proved; only the COUNTERS")
    print("       are evaluated here.  The maxZwt column is the unbounded-degree cost -- that is")
    print("       what a tree or expander ancilla graph would fix, and the parity core is")
    print("       indifferent to which graph is used.")
    print()
    return fails


def section_ring_structure():
    """(5) THE TARGET IS NOT ARBITRARY, AND THAT IS WHY THE CHECK IS CHEAP.

    The weight-22 lpproc logical carried into Lean has support

        ring columns 8 and 9, offsets {0, 3, 6, ..., 30} within each 33-block,

    i.e. it is the lift of the RING vector whose entries at columns 8 and 9 are the norm element

        N = 1 + x^3 + x^6 + ... + x^30   in   R = F2[x]/(x^33 + 1),

    and zero elsewhere.  `x^3 * N = N`, hence `(x^a + x^b) * N = 0` whenever `a = b (mod 3)`.

    A monomial ring entry `x^e` in column c meets the target's block there in one place iff
    `3 | (r + e)`, so a lifted Hz row meets the target in

        [3 | (r + e_8)] + [3 | (r + e_9)]

    places -- EVEN for every lift index r exactly when `e_8 = e_9 (mod 3)`.

    So `Hz . target = 0` -- a 495 x 1122 GF(2) statement -- is equivalent to a condition on a
    15 x 2 table of exponents.  That is the difference between a proof and an enumeration, and it
    is independent of the lift size l: the same three congruences settle it at l = 33, 75 or 91.
    """
    print("(5) the target's RING STRUCTURE -- why the GF(2) check is unnecessary")
    fails = 0
    L, D = L_LPPROC, 3
    S = [264, 267, 270, 273, 276, 279, 282, 285, 288, 291, 294, 297, 300, 303, 306, 309,
         312, 315, 318, 321, 324, 327]

    blocks = {}
    for q in S:
        blocks.setdefault(q // L, []).append(q % L)
    want = [s for s in range(L) if s % D == 0]
    ok = sorted(blocks) == [8, 9] and all(sorted(v) == want for v in blocks.values())
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  support = ring columns {sorted(blocks)}, each the norm "
          f"element N = 1 + x^{D} + ... + x^{L - D}")

    # x^D * N = N  in R
    N = frozenset(want)
    ok = ring_mul(L, frozenset({D}), N) == N
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  x^{D} * N = N, so (x^a + x^b) N = 0 whenever a = b mod {D}")

    # the ring Hz, and the only rows that touch columns 8 and 9
    A = [[frozenset({e % L}) for e in row] for row in A_LPPROC]
    Ad = p_dagger(L, A)
    pHz = p_hcat(p_kron(L, p_ident(NA), A), p_kron(L, Ad, p_ident(RA)))
    live = [(j, row) for j, row in enumerate(pHz) if row[8] or row[9]]
    ok = len(live) == 3
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  {len(live)} of {len(pHz)} ring rows touch columns 8/9; "
          f"the other {len(pHz) - len(live)} are zero there (overlap 0)")
    bad = 0
    for j, row in live:
        e8, e9 = list(row[8])[0], list(row[9])[0]
        agree = e8 % D == e9 % D
        bad += not agree
        print(f"          row {j:2d}:  e8 = {e8:2d}, e9 = {e9:2d}   ->  {e8 % D} == {e9 % D}"
              f"   {'ok' if agree else 'MISMATCH'}")
    fails += bad > 0

    # and the ring condition really does decide the GF(2) one, checked directly
    hx, hz, n, _, _ = build(A_LPPROC, L, RA, NA)
    v = 0
    for q in S:
        v |= 1 << q
    gf2 = sum(1 for h in hz if (v & h).bit_count() & 1)
    ok = (gf2 == 0) == (bad == 0)
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  the ring criterion agrees with the GF(2) truth: "
          f"{gf2} violations over {len(hz)} x {n}")
    print(f"    !! {len(pHz)} x 2 exponents decide what {len(hz)} x {n} bits would otherwise have to.")
    print()
    return fails


def main():
    print("=" * 94)
    print("validate_lp_surgery_ancilla -- an explicit ancilla system for an ARBITRARY logical")
    print("=" * 94 + "\n")
    hx, hz, n, _, _ = build(A_LPPROC, L_LPPROC, RA, NA)
    print(f"lpproc: n = {n}, |Hx| = {len(hx)}, |Hz| = {len(hz)}, all row weights 8\n")
    lx, lz = paired_basis(hx, hz, n)
    lx = [minimize(v, hx) for v in lx]
    lz = [minimize(w, hz) for w in lz]

    fails = 0
    fails += section_one_operator(hx, hz, lx[0], n, "1")
    fails += section_sweep(hx, hz, lx, lz, n)
    fails += section_circuit(hx, hz, lx, n)
    fails += section_cost(hx, hz, lx, n)
    fails += section_ring_structure()

    print("=" * 94)
    print("validate_lp_surgery_ancilla " + ("OK" if fails == 0 else f"FAILED ({fails})"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
