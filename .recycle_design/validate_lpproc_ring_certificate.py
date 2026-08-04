#!/usr/bin/env python3
"""validate_lpproc_ring_certificate.py — MEASURE the ring-level reformulation of
`LogicalBasis.x_in_ker_hz` / `z_in_ker_hx` for lpproc = [[1122,148,<=20]], and price it against the
GF(2) form that `decide` would have to chew.

THE CLAIM UNDER TEST (this is the Lean design; here it is only measured, not proved)

  A GF(2) vector w of length 34*l is a list of 34 blocks of l bits.  Write W_c in R = F2[x]/(x^l+1)
  for block c.  A lifted row of the ring row `prow` at lift index r has, in block c, exactly the
  bits { (r+e) mod l : e in prow[c] }.  Hence

      dot(liftRow(prow, r), w)  =  coeff_r ( SUM_c  circDagger(prow[c]) * W_c )      ... (*)

  and therefore ALL l lifted rows of one ring row are orthogonal to w  IFF that ring element is 0.

  Consequence: `x_in_ker_hz` for ONE logical is 15 RING equations over a 15x34 ring matrix, not 495
  GF(2) dot products over 1122 columns.  The ring matrix is 15x34 whatever l is -- the same
  l-independence that LPStabilizerWeight.lean already exploits (its lpproc `decide` costs ~8 s).

WHAT IS MEASURED
  (1) (*) holds coefficient-by-coefficient, for every ring row and every lift index.
  (2) The ring criterion accepts exactly the 148 verified logicals and REJECTS perturbations
      (negative control -- otherwise the criterion is vacuous).
  (3) The op count of both forms.
"""

from __future__ import annotations

import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from validate_lpproc_ppm_surgery import (          # noqa: E402
    A_LPPROC, L_LPPROC, RA, NA, build, dot, minimize, paired_basis,
    ring_mul, dagger, p_dagger, p_kron, p_hcat, p_ident, ZERO,
)


L = L_LPPROC          # 33
BLOCKS = RA * RA + NA * NA   # 34 ring columns


def ring_matrices():
    """The 15x34 ring matrices — the exact objects LPStabilizerWeight.lean:60-65 calls
    `procHx` / `procHz`."""
    A = [[frozenset({e % L}) for e in row] for row in A_LPPROC]
    Ad = p_dagger(L, A)
    pHx = p_hcat(p_kron(L, A, p_ident(NA)), p_kron(L, p_ident(RA), Ad))
    pHz = p_hcat(p_kron(L, p_ident(NA), A), p_kron(L, Ad, p_ident(RA)))
    return pHx, pHz


def blocks_of(v):
    """The 34 ring blocks of a GF(2) vector, each as a frozenset of exponents (an R element)."""
    m = (1 << L) - 1
    return [frozenset(j for j in range(L) if (v >> (c * L + j)) & 1) for c in range(BLOCKS)]


def ring_dot(prow, W):
    """SUM_c  circDagger(prow[c]) * W_c   in R = F2[x]/(x^L+1).  This is the whole certificate."""
    acc = ZERO
    for c in range(BLOCKS):
        if not prow[c]:
            continue
        acc = acc ^ ring_mul(L, dagger(L, prow[c]), W[c])
    return acc


def main():
    fails = 0
    print("=" * 94)
    print("validate_lpproc_ring_certificate -- the ring form of x_in_ker_hz / z_in_ker_hx")
    print("=" * 94 + "\n")

    hx, hz, n, _, _ = build(A_LPPROC, L, RA, NA)
    pHx, pHz = ring_matrices()
    print(f"n = {n}   |Hx| = {len(hx)}  |Hz| = {len(hz)}   ring matrices {len(pHx)}x{len(pHx[0])}")
    print(f"nonzero ring entries per row: pHx {sorted({sum(1 for e in r if e) for r in pHx})}, "
          f"pHz {sorted({sum(1 for e in r if e) for r in pHz})}   (= stabilizer weight)\n")

    t0 = time.time()
    lx, lz = paired_basis(hx, hz, n)
    lx = [minimize(v, hx) for v in lx]
    lz = [minimize(w, hz) for w in lz]
    k = len(lx)
    print(f"(0) paired + weight-reduced basis, k = {k}   [{time.time()-t0:.1f}s]\n")

    # ── (1) the coefficient identity (*) ──────────────────────────────────────────────────────
    print("(1) coefficient identity  dot(liftRow(prow,r), w) = coeff_r(SUM_c prow[c]^dag * W_c)")
    rng = random.Random(20260803)
    bad = 0
    tested = 0
    probes = [lx[0], lz[0], lx[k // 2], lz[k // 2],
              rng.getrandbits(n), rng.getrandbits(n), 0, 1 << (n - 1)]
    for w in probes:
        W = blocks_of(w)
        for ring_idx, (prow, rows) in enumerate(
                [(pHx[i], hx[i * L:(i + 1) * L]) for i in range(len(pHx))]
                + [(pHz[i], hz[i * L:(i + 1) * L]) for i in range(len(pHz))]):
            rd = ring_dot(prow, W)
            for r in range(L):
                tested += 1
                lhs = dot(rows[r], w)
                rhs = 1 if r in rd else 0
                if lhs != rhs:
                    bad += 1
    ok = bad == 0
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  {tested} (row, lift-index) coefficients checked over "
          f"{len(probes)} probe vectors incl. random and degenerate: {bad} mismatches\n")

    # ── (2) the criterion on the real basis, and the negative control ─────────────────────────
    print("(2) the ring criterion on all 148 logicals, and a negative control")
    badx = sum(1 for v in lx for prow in pHz if ring_dot(prow, blocks_of(v)))
    badz = sum(1 for w in lz for prow in pHx if ring_dot(prow, blocks_of(w)))
    for label, got in (("X-logicals failing the RING form of x_in_ker_hz", badx),
                       ("Z-logicals failing the RING form of z_in_ker_hx", badz)):
        okk = got == 0
        fails += not okk
        print(f"    {'ok  ' if okk else 'FAIL'}  {label:<48} {got}")

    # negative control: flip ONE bit of each logical; the criterion must reject nearly all
    rejected = 0
    for i, v in enumerate(lx):
        bit = rng.randrange(n)
        vv = v ^ (1 << bit)
        if any(ring_dot(prow, blocks_of(vv)) for prow in pHz):
            rejected += 1
    okk = rejected == len(lx)
    fails += not okk
    print(f"    {'ok  ' if okk else 'FAIL'}  single-bit perturbations REJECTED "
          f"{rejected}/{len(lx)}   (a criterion that accepts them proves nothing)")
    # and a stabilizer row must be ACCEPTED (it is in the kernel) -- attribution the other way
    acc = sum(1 for r in hx[:20] if not any(ring_dot(prow, blocks_of(r)) for prow in pHz))
    okk = acc == 20
    fails += not okk
    print(f"    {'ok  ' if okk else 'FAIL'}  20 sampled X-stabilizer rows ACCEPTED {acc}/20 "
          f"(they ARE in ker Hz -- the criterion must not reject everything)\n")

    # ── (3) the price ─────────────────────────────────────────────────────────────────────────
    print("(3) op count, per logical, for `x_in_ker_hz`")
    gf2 = len(hz) * n
    nz = sum(1 for r in pHz for e in r if e)
    ring_ops = nz * L                       # each circMul: monomial x (<=L-term poly)
    print(f"    GF(2)  form : {len(hz)} rows x {n} columns          = {gf2:>10,} Bool-pair steps")
    print(f"    RING   form : {nz} nonzero ring entries x {L} exps  = {ring_ops:>10,} exponent ops")
    print(f"    ratio       : {gf2/ring_ops:.0f}x")
    print(f"    for all k = {k} logicals: {k*gf2*2:,} vs {k*ring_ops*2:,}")
    print(f"    the GF(2) form ALSO has to materialise lpproc.hx/.hz from `liftMat`: "
          f"{(len(hx)+len(hz))*n:,} Bool cells.  The ring form NEVER builds them "
          f"(LPStabilizerWeight.lean:76 `lpproc_hx_is_procHx : lpproc.hx = liftMat 33 procHx` "
          f"is `rfl`, so the ring matrix is reachable without evaluating the lift).\n")

    print("=" * 94)
    print("validate_lpproc_ring_certificate " + ("OK" if fails == 0 else f"FAILED ({fails})"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
