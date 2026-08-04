"""validate_lp_ring_basis — a FULL ring-certified X-logical basis for lpproc = [[1122,148]].

WHY THE SUBGROUP FAMILY IS NOT ENOUGH, AND WHAT REPLACES IT

  `validate_lp_ring_logical_search.py` searches targets whose ring entries are subgroup sums
  `x^a N_d`.  Those are cheap to ENUMERATE and give the lightest operators (weight 22), but they
  span only 27 of the 148 logical dimensions: subgroup sums are fixed by the subgroup action and
  most of the logical space is not.

  The restriction was only ever needed for the SEARCH.  The ring CERTIFICATE needs no structure at
  all.  For a check row whose ring entries are MONOMIALS x^{e_jc} -- which is every row of an LP
  code built from a monomial seed -- the lifted row at shift r meets an arbitrary ring target u in

      sum_c  [ (e_jc + r) mod l  in  u_c ]        (mod 2)

  one membership test per ring column.  So certifying ANY target costs

      |ring rows| x l x |ring cols|      =  15 x 33 x 34  =  16,830 membership tests

  against 495 x 1122 = 555,390 Bool-pair steps for the GF(2) form, and -- more importantly -- it
  never materialises `lpproc.hx` / `.hz` from `liftMat` at all.

WHAT THIS SCRIPT DOES
  (1) takes the full 148-element X-logical basis (GF(2) nullspace + symplectic Gram-Schmidt);
  (2) re-expresses each basis vector as a RING vector (34 blocks of 33 exponents);
  (3) certifies every one with the ring criterion, and CROSS-CHECKS each against GF(2) truth;
  (4) prices both, and emits the ring data an addressable Lean layer would carry.
"""

from __future__ import annotations

import os
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from validate_lpproc_ppm_surgery import (          # noqa: E402
    A_LPPROC, L_LPPROC, RA, NA, build, dot, minimize, paired_basis, echelon, in_span,
)
from validate_lp_ring_logical_search import ring_matrices, exps   # noqa: E402


def to_ring(v: int, l: int, ncols: int) -> list[frozenset[int]]:
    """A GF(2) vector as its `ncols` ring blocks of `l` exponents."""
    return [frozenset(e for e in range(l) if (v >> (c * l + e)) & 1) for c in range(ncols)]


def ring_certifies(rows_e: list[list], u: list[frozenset[int]], l: int) -> bool:
    """THE CERTIFICATE.  For every ring row and every lift shift r, the number of ring columns
    where the (monomial) check entry lands inside the target block is even."""
    ncols = len(u)
    for e in rows_e:
        for r in range(l):
            hits = 0
            for c in range(ncols):
                ec = e[c]
                if ec is not None and ((ec + r) % l) in u[c]:
                    hits ^= 1
            if hits:
                return False
    return True


def main():
    print("=" * 94)
    print("validate_lp_ring_basis -- a full ring-certified X-logical basis for lpproc")
    print("=" * 94 + "\n")
    l = L_LPPROC
    hx, hz, n, _, _ = build(A_LPPROC, l, RA, NA)
    pHx, pHz = ring_matrices(A_LPPROC, l, RA, NA)
    ncols = len(pHz[0])
    ez = [exps(r) for r in pHz]
    fails = 0

    print(f"lpproc: n = {n}; ring Hz is {len(pHz)} x {ncols}; lift size l = {l}")
    ok = all(e is None or True for row in ez for e in row)
    mono = all(len(x) <= 1 for row in pHz for x in row)
    fails += not mono
    print(f"    {'ok  ' if mono else 'FAIL'}  every ring entry of Hz is a monomial or zero "
          f"(this is what makes the certificate one membership test)\n")

    print("(1) the full X-logical basis")
    t0 = time.time()
    lx, lz = paired_basis(hx, hz, n)
    lx = [minimize(v, hx) for v in lx]
    k = len(lx)
    okk = k == 148
    fails += not okk
    print(f"    {'ok  ' if okk else 'FAIL'}  {k} X-logicals   [{time.time()-t0:.1f}s]\n")

    print("(2)+(3) RING CERTIFICATION of every basis vector, cross-checked against GF(2)")
    t0 = time.time()
    bad_ring = bad_gf2 = disagree = 0
    pivx = echelon(hx)
    nongenuine = 0
    blocks_used = []
    for v in lx:
        u = to_ring(v, l, ncols)
        blocks_used.append(sum(1 for b in u if b))
        rc = ring_certifies(ez, u, l)
        gc = all(not dot(v, h) for h in hz)
        bad_ring += not rc
        bad_gf2 += not gc
        disagree += (rc != gc)
        nongenuine += in_span(pivx, v)
    tcert = time.time() - t0
    for lbl, got in (("basis vectors REJECTED by the ring certificate", bad_ring),
                     ("basis vectors failing the GF(2) truth", bad_gf2),
                     ("DISAGREEMENTS between the two", disagree),
                     ("basis vectors that are stabilizer products (should be 0)", nongenuine)):
        okk = got == 0
        fails += not okk
        print(f"    {'ok  ' if okk else 'FAIL'}  {lbl:<56} {got}")
    print(f"    all {k} certified in {tcert:.1f}s   "
          f"(ring blocks per vector: min {min(blocks_used)}, max {max(blocks_used)} of {ncols})")

    # NEGATIVE CONTROL: the certificate must REJECT a perturbed target
    t0 = time.time()
    rejected = tried = 0
    for v in lx[:32]:
        bad_v = v ^ (1 << ((v.bit_length() + 7) % n))
        if all(not dot(bad_v, h) for h in hz):
            continue
        tried += 1
        rejected += not ring_certifies(ez, to_ring(bad_v, l, ncols), l)
    okk = tried > 0 and rejected == tried
    fails += not okk
    print(f"    {'ok  ' if okk else 'FAIL'}  perturbed targets REJECTED {rejected}/{tried} "
          f"-- the certificate is not constant-true\n")

    print("(4) the price")
    ring_ops = len(pHz) * l * ncols
    gf2_ops = len(hz) * n
    print(f"    ring form : {len(pHz)} rows x {l} shifts x {ncols} cols = {ring_ops:,} membership tests")
    print(f"    GF(2) form: {len(hz)} rows x {n} cols            = {gf2_ops:,} Bool-pair steps")
    print(f"    ratio     : {gf2_ops/ring_ops:.0f}x, and the ring form never builds lpproc.hz "
          f"from liftMat at all")
    print(f"    !! An ADDRESSABLE Lean layer carries, per logical index: the ring blocks of the")
    print(f"       target ({ncols} exponent sets) and nothing else.  The certificate is a `decide`")
    print(f"       over {ring_ops:,} steps -- the same order as the ring CSS check that already runs.\n")

    print("=" * 94)
    print("validate_lp_ring_basis " + ("OK" if fails == 0 else f"FAILED ({fails})"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
