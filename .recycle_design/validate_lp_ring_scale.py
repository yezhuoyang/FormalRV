"""validate_lp_ring_scale — does the ring-certified compilation route SCALE to the paper's codes?

The Cain-Xu codes carry k = 148 / 744 / 1224 / 1480 logical qubits.  This script asks, for each:

  (1) can we produce a FULL independent X-logical family numerically, and how long does it take?
  (2) can every member be ring-certified, and how long does THAT take?
  (3) what does an ARBITRARY multi-qubit logical Pauli `Pbar` cost -- the paper's dominant
      processor instruction (main.tex:445) -- as opposed to a single-qubit one?

The point of (3) is the one that decides whether "arbitrary PPM" is reachable: the ring certificate
costs |ring rows| x l x |ring cols| REGARDLESS of the target's physical weight, because the target
enters only as a per-column membership test.  A weight-554 random Pbar certifies for the same price
as a weight-22 one.  If that holds, target weight stops being a scaling variable.
"""

from __future__ import annotations

import os
import random
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from validate_lpproc_ppm_surgery import (          # noqa: E402
    build, dot, echelon, in_span, nullspace, p_dagger, p_kron, p_hcat, p_ident,
)
from validate_lp_ring_logical_search import exps   # noqa: E402
from validate_lp_ring_basis import to_ring, ring_certifies   # noqa: E402

A_LPPROC = [[0, 0, 0, 0, 0], [0, 14, 19, 11, 26], [0, 13, 2, 15, 21]]
A_LP16 = [[29, 21, 31, 15, 37, 25, 27], [13, 25, 19, 26, 11, 18, 29], [31, 2, 27, 32, 41, 41, 18]]
A_LP20 = [[0, 71, 73, 68, 33, 50, 47], [38, 39, 60, 26, 18, 1, 23], [73, 6, 5, 42, 20, 22, 73]]
A_LP24 = [[57, 75, 42, 80, 7, 67, 27], [57, 73, 34, 12, 27, 50, 87], [21, 53, 70, 18, 1, 3, 18]]

CODES = [("lp^{3,5}_20 (proc)", A_LPPROC, 33, 3, 5, 1122, 148),
         ("lp^{3,7}_16 (small)", A_LP16, 45, 3, 7, 2610, 744),
         ("lp^{3,7}_20 (med)", A_LP20, 75, 3, 7, 4350, 1224),
         ("lp^{3,7}_24 (large)", A_LP24, 91, 3, 7, 5278, 1480)]


def ring_hz(seed, l, rA, nA):
    A = [[frozenset({e % l}) for e in row] for row in seed]
    Ad = p_dagger(l, A)
    return p_hcat(p_kron(l, p_ident(nA), A), p_kron(l, Ad, p_ident(rA)))


def x_logical_family(hx, hz, n, want):
    """An INDEPENDENT family of X-logicals: ker(Hz) reduced modulo rowspace(Hx).

    No symplectic pairing -- compilation never needs it, only independence.  The pivot table is
    maintained INCREMENTALLY (leading-bit reduction, insert on failure); re-echelonising per vector
    would be O(k^2 . n) and is what makes a naive version of this unusable at k = 1480."""
    kz = nullspace(hz, n)
    piv: dict[int, int] = {}
    for row in hx:                       # seed the span with the stabilizer rowspace
        cur = row
        while cur:
            top = cur.bit_length() - 1
            if top in piv:
                cur ^= piv[top]
            else:
                piv[top] = cur
                break
    out = []
    for v in kz:
        if len(out) >= want:
            break
        cur = v
        while cur:
            top = cur.bit_length() - 1
            if top in piv:
                cur ^= piv[top]
            else:
                piv[top] = cur
                out.append(v)
                break
    return out


def main():
    print("=" * 100)
    print("validate_lp_ring_scale -- does ring-certified compilation reach the paper's codes?")
    print("=" * 100 + "\n")
    fails = 0
    rng = random.Random(20260804)

    hdr = ("code", "n", "k", "family", "t_family", "t_certify", "ring tests", "bad")
    print(f"    {hdr[0]:<20}{hdr[1]:>6}{hdr[2]:>6}{hdr[3]:>8}{hdr[4]:>10}{hdr[5]:>11}"
          f"{hdr[6]:>12}{hdr[7]:>5}")
    keep = {}
    for name, seed, l, rA, nA, pn, pk in CODES:
        hx, hz, n, _, _ = build(seed, l, rA, nA)
        pHz = ring_hz(seed, l, rA, nA)
        ez = [exps(r) for r in pHz]
        ncols = len(pHz[0])

        t0 = time.time()
        fam = x_logical_family(hx, hz, n, pk)
        t_fam = time.time() - t0

        t0 = time.time()
        bad = 0
        for v in fam:
            if not ring_certifies(ez, to_ring(v, l, ncols), l):
                bad += 1
        t_cert = time.time() - t0
        fails += bad
        okc = len(fam) == pk
        fails += not okc
        tests = len(pHz) * l * ncols
        print(f"    {name:<20}{n:>6}{pk:>6}{len(fam):>8}{t_fam:>9.1f}s{t_cert:>10.1f}s"
              f"{tests:>12,}{bad:>5}")
        keep[name] = (hx, hz, ez, l, ncols, fam, n)

    print(f"\n    (family = independent X-logicals found; `bad` = ring-certificate rejections)")

    # (3) an ARBITRARY multi-qubit logical Pauli, as the paper's processor instruction uses
    print("\n    ARBITRARY multi-qubit Pbar (the paper's processor instruction, main.tex:445):")
    print(f"    {'code':<20}{'|Pbar| logical':>15}{'physical wt':>13}{'certify':>10}{'ok':>5}")
    for name, (hx, hz, ez, l, ncols, fam, n) in keep.items():
        if not fam:
            continue
        for nlog in (1, 8, 64):
            if nlog > len(fam):
                continue
            v = 0
            for w in rng.sample(fam, nlog):
                v ^= w
            t0 = time.time()
            ok = ring_certifies(ez, to_ring(v, l, ncols), l)
            t = time.time() - t0
            gf2 = all(not dot(v, h) for h in hz)
            good = ok and gf2
            fails += not good
            print(f"    {name:<20}{nlog:>15}{v.bit_count():>13}{t:>9.3f}s{'ok' if good else 'FAIL':>5}")

    print("\n    !! The certificate time does NOT grow with the target's physical weight: the target")
    print("       enters only as one membership test per RING column, and the column count is 34")
    print("       (3x5 seed) or 58 (3x7), independent of l and of |Pbar|.\n")
    print("=" * 100)
    print("validate_lp_ring_scale " + ("OK" if fails == 0 else f"FAILED ({fails})"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
