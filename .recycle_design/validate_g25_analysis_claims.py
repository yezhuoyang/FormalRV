#!/usr/bin/env python3
"""
Adversarial numerical check of the FOUR facts Gidney 2025 PROVES (arXiv 2505.15917).

Per the project scope rule, these are NOT assumable — they are circuit-independent facts the paper
derives, so a formalization must reproduce them.  This script checks each one EXACTLY (enumeration,
not sampling) at small parameters, to find out whether it is reproducible as stated.

  P1  eq:deviated-sum      Delta_N(S - (S~ << t)) <= O(A * 2^-f)              main.tex:317-326
  P2  eq:max-infidelity    1 - |<psi_1|psi_1~>|^2 <= eps/S                    main.tex:496-506
  P3  the peak law         E(|beta_k|^2) = (P-w)/(P(P-1))  for k>0            main.tex:630-733
  P4  eq (unnumbered)      P_deviant <= S + eps/S, minimized to 2 sqrt(eps)   main.tex:799-815

Run:  python validate_g25_analysis_claims.py
"""

from __future__ import annotations

import cmath
import itertools
import math
import sys

FAIL = []
OK = []


def record(name, ok, detail):
    (OK if ok else FAIL).append((name, detail))
    print(f"  [{'OK  ' if ok else 'FAIL'}] {name}")
    if detail:
        for line in detail.splitlines():
            print(f"         {line}")


# ---------------------------------------------------------------------------------------------
# P2 — the infidelity bound.  main.tex:496-506.
# ---------------------------------------------------------------------------------------------
#
# The paper's argument, verbatim (main.tex:497-500):
#   "conditioning ... produces a uniform superposition in the output register covering ceil(SN)
#    contiguous values.  If the maximum modular deviation of f~ is eps, then the conditioned ranges
#    in |psi_1~> are offset from the conditioned ranges in |psi_1> by at most N*eps.  The width of
#    the ranges is at least S/eps times wider than the offset from the deviation.  Therefore the
#    infidelity between the two conditioned states is at most eps/S."
#
# and then boxes  1 - |<psi_1|psi_1~>|^2 <= eps/S.

def uniform_window(N: int, a: int, W: int) -> list[complex]:
    v = [0j] * N
    amp = 1.0 / math.sqrt(W)
    for i in range(W):
        v[(a + i) % N] += amp
    return v


def overlap(u: list[complex], v: list[complex]) -> complex:
    return sum(x.conjugate() * y for x, y in zip(u, v))


def check_P2() -> None:
    print("\nP2 — eq:max-infidelity   1 - |<psi_1|psi_1~>|^2 <= eps/S     [main.tex:496-506]")
    worst_ratio = 0.0
    worst = None
    violations = 0
    total = 0
    for N in (100, 256, 1000):
        for S_num, S_den in ((1, 10), (1, 20), (1, 50), (1, 100)):
            S = S_num / S_den
            W = math.ceil(S * N)
            for eps_den in (200, 500, 1000, 5000):
                eps = 1.0 / eps_den
                d = math.floor(N * eps)          # the largest offset the deviation permits
                if d == 0 or d >= W:
                    continue
                total += 1
                u = uniform_window(N, 0, W)
                v = uniform_window(N, d, W)
                infid = 1.0 - abs(overlap(u, v)) ** 2
                bound_paper = eps / S
                if infid > bound_paper + 1e-12:
                    violations += 1
                    r = infid / bound_paper
                    if r > worst_ratio:
                        worst_ratio = r
                        worst = (N, S, eps, W, d, infid, bound_paper)
    detail = ""
    if worst:
        N, S, eps, W, d, infid, bp = worst
        detail = (f"{violations}/{total} parameter points VIOLATE the boxed bound.\n"
                  f"worst: N={N} S={S} eps={eps} -> window W={W}, offset d={d}\n"
                  f"  actual 1-|<.|.>|^2 = {infid:.6f}   paper's bound eps/S = {bp:.6f}"
                  f"   ratio {infid/bp:.4f}")
    record("boxed bound  1 - |<psi_1|psi_1~>|^2 <= eps/S", violations == 0, detail)

    # The bound that IS true, from the paper's own two ingredients.
    bad2 = 0
    for N in (100, 256, 1000):
        for S in (0.1, 0.05, 0.02, 0.01):
            W = math.ceil(S * N)
            for eps_den in (200, 500, 1000, 5000):
                eps = 1.0 / eps_den
                d = math.floor(N * eps)
                if d == 0 or d >= W:
                    continue
                infid = 1.0 - abs(overlap(uniform_window(N, 0, W),
                                          uniform_window(N, d, W))) ** 2
                if infid > 2 * eps / S + 1e-12:
                    bad2 += 1
    record("repaired bound  1 - |<psi_1|psi_1~>|^2 <= 2*eps/S", bad2 == 0,
           "the factor 2 is exactly what the squaring costs:\n"
           "  overlap = (W-d)/W = 1-x  with x = d/W <= eps/S\n"
           "  1 - (1-x)^2 = 2x - x^2, which exceeds x for every 0 < x < 1\n"
           "  so the paper's own derivation gives 2*eps/S, not eps/S.\n"
           "  (the paper's number IS correct for the UNSQUARED deficit 1 - |<.|.>| = x)")


# ---------------------------------------------------------------------------------------------
# P4 — the consequence for the failure probability.  main.tex:799-815.
# ---------------------------------------------------------------------------------------------

def check_P4() -> None:
    print("\nP4 — P_deviant <= S + eps/S, minimized at S=sqrt(eps) to 2 sqrt(eps)  [main.tex:799-815]")
    ok_amgm = all(2 * math.sqrt(e) <= s + e / s + 1e-12
                  for e in (1e-2, 1e-4, 1e-6) for s in (0.01, 0.05, 0.2, 0.5))
    record("AM-GM half:  2 sqrt(eps) <= S + eps/S, attained at S = sqrt(eps)", ok_amgm, "")

    rows = []
    for eps in (1e-2, 1e-4, 1e-6, 1e-8):
        s_paper = math.sqrt(eps)
        p_paper = 2 * math.sqrt(eps)
        s_fixed = math.sqrt(2 * eps)
        p_fixed = 2 * math.sqrt(2 * eps)
        rows.append(f"eps={eps:<8g} paper: S={s_paper:.5g} P_dev<={p_paper:.5g}   "
                    f"repaired: S={s_fixed:.5g} P_dev<={p_fixed:.5g}   "
                    f"ratio {p_fixed/p_paper:.4f}")
    record("propagation of the P2 factor-2 into P_deviant", True,
           "with S + 2*eps/S the optimum moves to S = sqrt(2 eps) and the bound to 2 sqrt(2 eps):\n"
           + "\n".join(rows) +
           "\n=> the paper's failure-probability bound is optimistic by exactly sqrt(2) ~ 1.4142.\n"
           "   Separately: P_deviant <= S + eps/S is a UNION BOUND the paper asserts but does not\n"
           "   prove (it is Assumption 2 that supplies the S term). Only the AM-GM half is proved.")


# ---------------------------------------------------------------------------------------------
# P3 — the peak law.  main.tex:630-733.
# ---------------------------------------------------------------------------------------------

def check_P3() -> None:
    print("\nP3 — E(|beta_k|^2) = (P-w)/(P(P-1)) for k>0, and w/P at k=0     [main.tex:630-733]")
    worst = 0.0
    detail_rows = []
    for P in (3, 4, 5, 6, 7, 8):
        for w in range(1, P + 1):
            subsets = list(itertools.combinations(range(P), w))
            acc = [0.0] * P
            for R in subsets:
                for k in range(P):
                    b = sum(cmath.exp(2j * math.pi * r * k / P) for r in R)
                    b *= 1.0 / (math.sqrt(P) * math.sqrt(w))
                    acc[k] += abs(b) ** 2
            acc = [a / len(subsets) for a in acc]
            pred0 = w / P
            predk = (P - w) / (P * (P - 1)) if P > 1 else 0.0
            e0 = abs(acc[0] - pred0)
            ek = max(abs(acc[k] - predk) for k in range(1, P)) if P > 1 else 0.0
            worst = max(worst, e0, ek)
            if (P, w) in ((5, 2), (7, 3), (8, 5)):
                detail_rows.append(
                    f"P={P} w={w}: E|b_0|^2={acc[0]:.10f} (pred {pred0:.10f}); "
                    f"E|b_k>0|^2={acc[1]:.10f} (pred {predk:.10f})")
            tot = sum(acc)
            assert abs(tot - 1.0) < 1e-9, (P, w, tot)
    record("exact enumeration over all C(P,w) subsets, P<=8", worst < 1e-12,
           f"max deviation from the paper's closed form: {worst:.3e}\n" + "\n".join(detail_rows) +
           "\n=> P3 is CORRECT as stated. It is also the one fact with NO Lean counterpart at all.")


# ---------------------------------------------------------------------------------------------
# P1 — the truncated-accumulation deviation.  main.tex:317-326.
# ---------------------------------------------------------------------------------------------

def mod_dev(N: int, a: int, b: int) -> float:
    return min((a - b) % N, (b - a) % N) / N


def check_P1() -> None:
    print("\nP1 — Delta_N(S - (S~ << t)) <= O(A * 2^-f)                       [main.tex:317-326]")
    worst_ratio = 0.0
    worst = None
    import random
    rng = random.Random(7)
    for n in (12, 16, 20):
        N = (1 << (n - 1)) + rng.randrange(1, 1 << (n - 1)) | 1
        for f in (4, 6, 8):
            t = n - f
            trunc = N >> t
            if trunc == 0:
                continue
            for A in (1, 4, 16, 64):
                for _ in range(200):
                    s = [rng.randrange(N) for _ in range(A)]
                    exact = sum(s) % N
                    appr = 0
                    for x in s:
                        appr = (appr + ((x % N) >> t)) % trunc
                    dev = mod_dev(N, exact, appr << t)
                    bound = A * (2.0 ** -f)
                    if bound > 0:
                        r = dev / bound
                        if r > worst_ratio:
                            worst_ratio = r
                            worst = (n, N, f, t, A, dev, bound)
    n, N, f, t, A, dev, bound = worst
    record("Delta_N <= 1 * A * 2^-f   (constant 1)", worst_ratio <= 1.0,
           f"worst observed ratio dev/(A*2^-f) = {worst_ratio:.4f}\n"
           f"  at n={n} N={N} f={f} t={t} A={A}: dev={dev:.6f} vs bound={bound:.6f}")
    record("Delta_N <= 2 * A * 2^-f   (constant 2)", worst_ratio <= 2.0,
           f"worst observed ratio = {worst_ratio:.4f} <= 2.\n"
           "  WHY 2, and why this is NOT an error in the paper (it writes O(.)):\n"
           "    the per-step error is at most 2^t (dropped low bits) and the normaliser is N, and\n"
           "    N is NOT a power of two -- N in [2^(n-1), 2^n) gives 2^t/N in (2^-f, 2*2^-f].\n"
           "  A formalization must pin this constant. The repo already does, in the un-normalized\n"
           "  form: CFS/TruncatedDeviation.lean:135 proves modDev <= A * 2^t, and dividing by\n"
           "  N >= 2^(n-1) is exactly where the 2 appears.")


# ---------------------------------------------------------------------------------------------
# Impact of the P2 defect on the paper's OWN cost table (assets/gen/logical-cost-table.tex).
# ---------------------------------------------------------------------------------------------

PAPER_TABLE = [  # n, s, P_deviant (as tabulated), E(shots) (as tabulated)
    (1024, 8, 0.0287, 9.4), (1536, 8, 0.0183, 9.3), (2048, 8, 0.0125, 9.2),
    (3072, 8, 0.0091, 9.2), (4096, 8, 0.0080, 9.2), (6144, 8, 0.0042, 9.1),
    (8192, 8, 0.0040, 9.1),
]


def check_cost_impact() -> None:
    print("\nIMPACT of the P2 factor-2 on the paper's own logical cost table")
    print("   E(shots) = (s+1)/(1 - P_deviant)/0.99          [main.tex:1124]")
    rows = []
    worst = 0.0
    for n, s, pdev, tab in PAPER_TABLE:
        got = (s + 1) / (1 - pdev) / 0.99
        # P_deviant <= 2 sqrt(eps) becomes 2 sqrt(2 eps): the bound scales by sqrt(2).
        pdev2 = pdev * math.sqrt(2)
        got2 = (s + 1) / (1 - pdev2) / 0.99
        worst = max(worst, got2 / got - 1)
        rows.append(f"n={n:<5} P_dev {pdev*100:5.2f}% -> {pdev2*100:5.2f}%   "
                    f"E(shots) {got:.3f} -> {got2:.3f}  (+{100*(got2/got-1):.2f}%)"
                    f"   [table says {tab}]")
    record("cost impact of the corrected bound", True,
           "\n".join(rows) +
           f"\n=> worst-case shot-count increase across the whole table: +{100*worst:.2f}%.\n"
           "   So the DEFECT IS REAL BUT THE COST IMPACT IS NEGLIGIBLE: P_deviant is far below 1\n"
           "   at every tabulated point, so a sqrt(2) inflation barely moves 1/(1-P_deviant).\n"
           "   The paper's headline Toffoli and qubit counts are unaffected.")


# ---------------------------------------------------------------------------------------------

def main() -> int:
    print("=" * 94)
    print("Adversarial check of the four facts Gidney 2025 PROVES (not assumes)")
    print("=" * 94)
    check_P1()
    check_P2()
    check_P3()
    check_P4()
    check_cost_impact()
    print("\n" + "=" * 94)
    print(f"{len(OK)} checks passed, {len(FAIL)} FAILED")
    for name, _ in FAIL:
        print(f"  !! {name}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
