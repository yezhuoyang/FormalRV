#!/usr/bin/env python3
"""
validate_semiclassical_fibre_marginal.py
========================================
NUMERICS BEFORE PROOF (repo rule `validate-core-objects-before-building`).

QUESTION: does the REAL measured / SEMICLASSICAL two-register inverse-QFT read reproduce the
Ekera-Hastad FIBRE MASS  sum_I |fiberCtrl_I(j,k)|^2 ?  That is the open Route-B obligation.

RESULT: YES, to ~2e-16, on every instance tried.

+-------------------------------------------------------------------------------------+
| TWO BUGS IN THE FIRST VERSION OF THIS SCRIPT PRINTED "MISMATCH 5e-1".  BOTH WERE     |
| MINE, NOT THE MATHEMATICS:                                                          |
|   1. it read all a+b bits as ONE register with cross-register phase corrections;     |
|      the real object is IQFT_a (x) IQFT_b -- corrections stay WITHIN each register;  |
|   2. it omitted the BIT-REVERSAL of the semiclassical outcome label.                 |
| The SANITY block is what caught them: it checks the SIMULATOR against the coherent   |
| IQFT on a random single-register state, and empirically pins the convention to       |
| (msb_first=True, sign=-1, revout=True).  Validate the validator first.               |
+-------------------------------------------------------------------------------------+

CONSEQUENCE FOR THE LEAN PROOF -- the conventions are now pinned:
  * the read is PER REGISTER, not joint;
  * outcomes are labelled MSB-first and then BIT-REVERSED.
The bit-reversal is item R2(b) (stage order): this shows it is a pure RELABELLING of the
outcome, which is what `ReadMatchesPrototype`'s sigma parameter absorbs.  Bookkeeping, not physics.

numpy only.
"""

import numpy as np


def iqft_matrix(n):
    d = 1 << n
    j = np.arange(d).reshape(-1, 1)
    x = np.arange(d).reshape(1, -1)
    return np.exp(-2j * np.pi * j * x / d) / np.sqrt(d)


def bitrev(j, n):
    r = 0
    for _ in range(n):
        r = (r << 1) | (j & 1)
        j >>= 1
    return r


def sc_one_register(state, n, msb_first=True, sign=-1.0, revout=True):
    """Semiclassical inverse QFT on an n-bit register; `state` has shape [2^n, rest].

    Measures bit by bit; each bit gets phase corrections from the already-measured bits,
    then H, then measurement.  Returns the outcome distribution over 2^n labels.
    """
    d = 1 << n
    out = np.zeros(d)

    def rec(st, m, bits, pref):
        if m == n:
            lbl = 0
            for b in bits:
                lbl = (lbl << 1) | b
            out[bitrev(lbl, n) if revout else lbl] += pref
            return
        shift = (n - 1 - m) if msb_first else m
        cur = st.copy()
        for l, bl in enumerate(bits):
            if bl == 0:
                continue
            ang = sign * 2.0 * np.pi / (1 << (m - l + 1))
            mask = ((np.arange(d) >> shift) & 1) == 1
            cur[mask, :] *= np.exp(1j * ang)
        i0 = np.where(((np.arange(d) >> shift) & 1) == 0)[0]
        i1 = i0 | (1 << shift)
        A = cur[i0, :].copy()
        B = cur[i1, :].copy()
        cur[i0, :] = (A + B) / np.sqrt(2.0)
        cur[i1, :] = (A - B) / np.sqrt(2.0)
        for bv in (0, 1):
            sel = i1 if bv == 1 else i0
            sub = np.zeros_like(cur)
            sub[sel, :] = cur[sel, :]
            p = float(np.real(np.vdot(sub, sub)))
            if p <= 1e-18:
                continue
            rec(sub / np.sqrt(p), m + 1, bits + [bv], pref * p)

    rec(state, 0, [], 1.0)
    return out


def sanity():
    rng = np.random.default_rng(7)
    print("SANITY (validate the validator): single register, semiclassical vs coherent IQFT")
    ok = True
    for n in (2, 3, 4):
        v = rng.normal(size=(1 << n, 3)) + 1j * rng.normal(size=(1 << n, 3))
        v /= np.linalg.norm(v)
        coh = np.sum(np.abs(iqft_matrix(n) @ v) ** 2, axis=1)
        sc = sc_one_register(v, n)
        e = float(np.max(np.abs(coh - sc)))
        ok &= e < 1e-12
        print(f"  n={n}: max|diff| = {e:.3e}")
    return ok


def eh_target(g, y_inv, N, x, y):
    return (pow(g, x, N) * pow(y_inv, y, N)) % N


def post_oracle(a, b, g, y_inv, N):
    da, db = 1 << a, 1 << b
    amp = 1.0 / np.sqrt(da * db)
    psi = np.zeros((da, db, N), dtype=complex)
    for x in range(da):
        for y in range(db):
            psi[x, y, eh_target(g, y_inv, N, x, y)] += amp
    return psi


def fibre_mass(a, b, g, y_inv, N):
    """sum_I |fiberCtrl_I(j,k)|^2 — the Lean `fibreControlMass`."""
    Fa, Fb = iqft_matrix(a), iqft_matrix(b)
    psi = post_oracle(a, b, g, y_inv, N)
    out = np.zeros((1 << a, 1 << b))
    for t in range(N):
        out += np.abs(Fa @ psi[:, :, t] @ Fb.T) ** 2
    return out


def sc_two_register(a, b, g, y_inv, N):
    """Semiclassical read of register x (a bits), then of register y (b bits)."""
    da, db = 1 << a, 1 << b
    psi = post_oracle(a, b, g, y_inv, N)
    out = np.zeros((da, db))
    leaves = []

    def rec(st, m, bits, pref):
        if m == a:
            lbl = 0
            for bb in bits:
                lbl = (lbl << 1) | bb
            leaves.append((bitrev(lbl, a), pref, st))
            return
        shift = a - 1 - m
        cur = st.copy()
        for l, bl in enumerate(bits):
            if bl == 0:
                continue
            ang = -2.0 * np.pi / (1 << (m - l + 1))
            mask = ((np.arange(da) >> shift) & 1) == 1
            cur[mask, :] *= np.exp(1j * ang)
        i0 = np.where(((np.arange(da) >> shift) & 1) == 0)[0]
        i1 = i0 | (1 << shift)
        A = cur[i0, :].copy()
        B = cur[i1, :].copy()
        cur[i0, :] = (A + B) / np.sqrt(2.0)
        cur[i1, :] = (A - B) / np.sqrt(2.0)
        for bv in (0, 1):
            sel = i1 if bv == 1 else i0
            sub = np.zeros_like(cur)
            sub[sel, :] = cur[sel, :]
            p = float(np.real(np.vdot(sub, sub)))
            if p <= 1e-18:
                continue
            rec(sub / np.sqrt(p), m + 1, bits + [bv], pref * p)

    rec(psi.reshape(da, db * N), 0, [], 1.0)
    for (j, px, st) in leaves:
        sty = st.reshape(da, db, N).sum(axis=0)      # x collapsed
        nrm = float(np.real(np.vdot(sty, sty)))
        if nrm <= 1e-18:
            continue
        out[j, :] += px * sc_one_register(sty / np.sqrt(nrm), b)
    return out


def main():
    print("=" * 78)
    ok = sanity()
    print("  simulator OK\n" if ok else "  SIMULATOR BROKEN — fix before reading anything below\n")
    print("SEMICLASSICAL two-register read  vs  EH FIBRE MASS  sum_I |fiberCtrl_I|^2")
    worst = 0.0
    cases = ((2, 1, 2, 1, 3), (2, 2, 2, 3, 5), (3, 2, 7, 13, 15), (2, 2, 3, 5, 7),
             (3, 2, 2, 4, 7), (2, 2, 5, 4, 7), (3, 3, 7, 4, 15), (3, 3, 2, 8, 15))
    for (a, b, g, y_inv, N) in cases:
        coh = fibre_mass(a, b, g, y_inv, N)
        sc = sc_two_register(a, b, g, y_inv, N)
        e = float(np.max(np.abs(coh - sc)))
        worst = max(worst, e)
        print(f"  a={a} b={b} N={N:2d} g={g:2d} y_inv={y_inv:2d} | "
              f"sums {coh.sum():.9f}/{sc.sum():.9f} | max|diff| = {e:.3e}")
    print()
    print(f"WORST = {worst:.3e}")
    print("VERDICT:", "MATCH — the open Route-B obligation is TRUE on these instances"
          if worst < 1e-9 else "MISMATCH — check the simulator before blaming the statement")
    print("=" * 78)


if __name__ == "__main__":
    main()
