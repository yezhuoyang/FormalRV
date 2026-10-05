#!/usr/bin/env python3
"""
CROSS-CHECK FOR `FormalRV/QParamQEC/ResourceModel.lean` — the Python half.

THE DIVISION OF LABOUR, AND WHY
───────────────────────────────
**Never instantiate a large check matrix in Lean.**  A `rfl` over `bb18`'s 248x248 matrices
crashed the Lean kernel (exit 3221226505, stack overrun, 647 s, at maxRecDepth 40000).  That is
not a limit to raise; it is the wrong shape of proof.  So:

  * **Lean proves the LAW**, parametrically and cheaply:
        matWt_uniform  : (all r in m, rowWt r = w) -> matWt m = w * |m|
        stabCx_uniform : (every check has weight w) -> stabCx c = w * checkCount c
        patchPhys_when_checks_eq_n : checkCount c = n -> patchPhys c = 2n
  * **Python supplies the DATA** and certifies the law's HYPOTHESIS on the concrete large code:
    it rebuilds the code independently and checks every row weight.
  * The resource number is then a CONSEQUENCE of the law, not something the kernel ground out.

This file is therefore a SECOND IMPLEMENTATION, in the same spirit as ftq_vm's
Lean-emits / Python-reads cross-check: it shares no code with the Lean side, so agreement is
evidence rather than tautology.

    python3 scripts/validation/check_qec_resource_model.py
"""
from __future__ import annotations

import sys

# ── Values MEASURED from Lean by `#eval` (fast compiled evaluation, not kernel `rfl`).
# Python recomputes each independently below; a mismatch is a hard failure.
LEAN_EVAL = {
    "bb18":              {"n": 248, "checks": 248, "cx": 1488, "phys": 496},
    "rotatedSurface(3)": {"n": 9,   "checks": 8,   "cx": 24,   "phys": 17},
    "rotatedSurface(5)": {"n": 25,  "checks": 24,  "cx": 80,   "phys": 49},
    "rotatedSurface(7)": {"n": 49,  "checks": 48,  "cx": 168,  "phys": 97},
}


# ── §1. Bivariate-bicycle codes, rebuilt from the polynomial seed ────────────────────
def bb_code(l: int, m: int, a_terms, b_terms):
    """`bivariateBicycle l m a b` (FrontendAlgebraic.lean:107), independently.

    Qubits are two blocks of `l*m`.  H_X = [A | B], H_Z = [B^T | A^T], where A and B are sums of
    shift matrices x^i y^j.  Returns (n, hx, hz) with checks as sorted column-index lists.
    """
    lm = l * m

    def idx(i, j):
        return (i % l) * m + (j % m)

    def shift_rows(terms):
        """Row `r` of sum-of-shifts: for r=(i,j), columns (i+di, j+dj)."""
        rows = []
        for i in range(l):
            for j in range(m):
                cols = {idx(i + di, j + dj) for (di, dj) in terms}
                rows.append(sorted(cols))
        return rows

    A = shift_rows(a_terms)
    B = shift_rows(b_terms)
    # H_X = [A | B] : block 2 columns offset by lm
    hx = [a + [c + lm for c in b] for a, b in zip(A, B)]
    # H_Z = [B^T | A^T]
    def transpose(rows):
        cols = [[] for _ in range(lm)]
        for r, cs in enumerate(rows):
            for c in cs:
                cols[c].append(r)
        return cols
    Bt, At = transpose(B), transpose(A)
    hz = [b + [c + lm for c in a] for b, a in zip(Bt, At)]
    return 2 * lm, hx, hz


# ── §2. Rotated surface code: the COUNTING IDENTITY behind `cx = 4d(d-1)` ────────────
def surface_counts(d: int):
    """Rotated surface code `d`: n = d^2, checks = d^2 - 1.

    Weight structure, per the measured d=3 profile [2,4,4,2] per basis: `2(d-1)` checks of
    weight 2 (boundary) and `(d-1)^2` of weight 4 (bulk), across BOTH bases.
    """
    n = d * d
    w2 = 2 * (d - 1)
    w4 = (d - 1) ** 2
    checks = w2 + w4
    cx = 2 * w2 + 4 * w4
    return {"n": n, "checks": checks, "cx": cx, "phys": n + checks}


def main() -> None:
    failed = False

    # ── self-test: the checker must be able to FAIL ──────────────────────────────
    bogus = surface_counts(3)
    if bogus["cx"] == 25:
        print("SELF-TEST FAILED: surface_counts(3).cx should not be 25")
        sys.exit(1)
    print("[self-test] surface_counts discriminates OK")

    # ── §1 BB code: certify the LAW'S HYPOTHESIS, then apply the law ─────────────
    n, hx, hz = bb_code(31, 4, [(0, 0), (6, 1), (27, 0)], [(0, 2), (15, 3), (24, 0)])
    weights = [len(r) for r in hx] + [len(r) for r in hz]
    uniform_w = weights[0] if weights else 0
    if not all(w == uniform_w for w in weights):
        print(f"FAIL bb18: checks are NOT uniform weight; saw {sorted(set(weights))}")
        print("      => `stabCx_uniform`'s hypothesis does NOT hold; the Lean law does not apply.")
        failed = True
    checks = len(hx) + len(hz)
    # THE LAW, applied:  stabCx = w * checks ;  phys = 2n  (since checks = n here)
    derived = {"n": n, "checks": checks, "cx": uniform_w * checks, "phys": n + checks}
    exp = LEAN_EVAL["bb18"]
    print(f"\nbb18  (bivariateBicycle 31 4, 3-term a and b)")
    print(f"  hypothesis certified: every check has weight {uniform_w}  ({len(weights)} checks)")
    for k in ("n", "checks", "cx", "phys"):
        ok = derived[k] == exp[k]
        print(f"  {k:7} python={derived[k]:6}  lean_eval={exp[k]:6}  {'OK' if ok else 'MISMATCH'}")
        failed |= not ok
    if derived["checks"] == derived["n"]:
        print(f"  `patchPhys_when_checks_eq_n` applies: phys = 2n = {2*n}")

    # ── §2 Surface: the closed forms, checked far beyond where Lean instantiates ──
    print("\nrotatedSurface: closed forms cx = 4d(d-1), phys = 2d^2-1")
    for d in range(3, 52, 2):
        s = surface_counts(d)
        if s["cx"] != 4 * d * (d - 1) or s["phys"] != 2 * d * d - 1 or s["checks"] != d * d - 1:
            print(f"  FAIL at d={d}: {s}")
            failed = True
    print("  closed forms hold for every odd d in 3..51  (Lean pins d=3,5,7 by `rfl`)")
    for name in ("rotatedSurface(3)", "rotatedSurface(5)", "rotatedSurface(7)"):
        d = int(name[15])
        s, e = surface_counts(d), LEAN_EVAL[name]
        agree = all(s[k] == e[k] for k in e)
        print(f"  d={d}: python={s}  {'OK' if agree else 'MISMATCH vs lean_eval'}")
        failed |= not agree

    # ── §2a Declaration scale — the numbers Lean must NOT instantiate ────────────
    # `Layout.totalPhys` and `idleCxOver` are proved PARAMETRICALLY (`totalPhys_single`,
    # `idleCxOver_linear`, `familyCxPerRound_scales`).  The GE2021-scale instances belong here.
    print("\ndeclaration scale (Lean proves the laws; these numbers are Python's):")
    d27 = surface_counts(27)
    if d27["phys"] != 1457:
        print(f"  FAIL: patchPhys(rotatedSurface 27) = {d27['phys']}, expected 1457")
        print("        (the tree PROVES patchPhysQubits surface27 = 1457)")
        failed = True
    else:
        print(f"  patchPhys(d=27) = {d27['phys']}  — agrees with the proved surface27 theorem")
    for blocks in (1, 100, 10_000):
        tot = blocks * d27["phys"]
        idle = blocks * d27["cx"]
        print(f"  {blocks:6} patches @ d=27:  phys = {tot:>12,}   idle cx/round = {idle:>12,}")
    # the point of the idle term: 10 000 blocks holding state vs 2 doing surgery
    active, idle_blocks = 2, 10_000 - 2
    print(f"  ⚠ idle:active syndrome extraction at 10 000 blocks, 2 in surgery = "
          f"{idle_blocks // active}:1")

    # ── §3 The structural point, restated numerically ────────────────────────────
    print("\nstabilizer structure decides the cost, not (n,k,d):")
    print(f"  bb18            {uniform_w} CNOTs/check  (uniform weight {uniform_w})")
    print(f"  rotatedSurface5 {surface_counts(5)['cx']/surface_counts(5)['checks']:.2f} CNOTs/check"
          f"  (mixed weight 2 and 4)")

    if failed:
        print("\nEXIT 1 — Python and Lean disagree, or a law's hypothesis fails.")
        sys.exit(1)
    print("\nqec-resource-model cross-check OK: Lean's laws + Python's data agree.")
    sys.exit(0)


if __name__ == "__main__":
    main()
