#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CORRESPONDENCE CHECK: my whole-word X-measure model  ==  the repo's EXACT
per-bit sequential channel  measWordUncompute  (FormalRV/Shor/MeasuredLookupUncompute.lean).

The repo does NOT measure the whole word at once. It runs, for each word qubit
q = pos j (j = 0..W-1, increasing):

    measBitUncompute dim q (P j)  =  H q ; meas q (P j ; X q) skip

i.e.:  Hadamard-rotate qubit q; measure q in Z (== X-basis measure of the pre-H
qubit); on OUTCOME 1 apply the DIAGONAL phase fixup  P j  (phase (-1)^(phi j f),
phi j f = (T (decAddr f)).testBit j, keyed on the ADDRESS only, word-independent)
then X q (release |1> -> |0>); on OUTCOME 0 do nothing.

The repo proves measWordUncompute_perfect: the density-matrix channel output is
EXACTLY  psi' psi'^H  with psi' = (word cleared), coefficients intact.

Here we IMPLEMENT that per-bit sequential channel as a density-matrix superoperator
(summing over the 2^W measurement branches with their Kraus operators) and confirm:
  (A) it equals the deterministic target density  rho_target  (perfect uncompute), and
  (B) it equals my whole-word X-measure + single global phase-fixup model
      -- i.e. the two are the SAME channel (so the Lean composition may reuse
      measWordUncompute_phaseup faithfully for the whole-word paper description).
"""
import numpy as np, math, itertools

import sys
sys.path.insert(0, ".recycle_design")
from validate_measured_lookup_add import (
    build_instance, initial_state, step_read, step_add, target_state,
    idx, unpack, density)


# ---- Per-qubit Kraus operators for ONE repo step  measBitUncompute q (P j) ----
# On the FULL Hilbert space (dim), the step is a CPTP channel with two Kraus ops:
#   K0 = P0(after H)              (outcome 0, no fixup, no X)
#   K1 = X_q . Pfix_j . P1(after H)   (outcome 1: project, apply P j, then X q)
# where P0/P1 are Z-projectors after Hadamard on qubit q, and Pfix_j is diagonal.
# We build them as functions acting on a state vector, then assemble the density map.

def H_on_qubit(psi, q, g, bits, W):
    """Apply H to word qubit q (0-indexed within word, LOW bits)."""
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    inv = 1.0/math.sqrt(2.0)
    bit = 1 << q            # q is position within the word (low bits)
    for k in range(dim):
        if psi[k] == 0: continue
        # |0>_q -> (|0>+|1>)/sqrt2 ; |1>_q -> (|0>-|1>)/sqrt2
        b = (k >> q) & 1
        k0 = k & ~bit
        k1 = k | bit
        if b == 0:
            out[k0] += psi[k]*inv
            out[k1] += psi[k]*inv
        else:
            out[k0] += psi[k]*inv
            out[k1] += -psi[k]*inv
    return out

def proj_qubit(psi, q, val):
    """Project word qubit q (low-bit index) onto Z-value val (0 or 1). Unnormalized."""
    out = psi.copy()
    for k in range(len(psi)):
        if ((k >> q) & 1) != val:
            out[k] = 0.0
    return out

def X_qubit(psi, q):
    dim = len(psi); out = np.zeros(dim, dtype=complex)
    bit = 1 << q
    for k in range(dim):
        if psi[k] == 0: continue
        out[k ^ bit] += psi[k]
    return out

def phasefix_bit(psi, j, T, g, bits, W):
    """Repo's P j: diagonal phase (-1)^((T[addr]).bit j), keyed on ADDRESS only."""
    out = psi.copy()
    for k in range(len(psi)):
        if psi[k]==0: continue
        a,_,_ = unpack(k, g, bits, W)
        if (T[a] >> j) & 1:
            out[k] = -out[k]
    return out


def repo_step_density(rho, j, q, T, g, bits, W):
    """One repo step measBitUncompute q (P j) as a density-matrix channel:
       rho -> K0 rho K0^H + K1 rho K1^H, with the Kraus ops above."""
    dim = rho.shape[0]
    # Build K0, K1 as matrices by applying to each basis vector (dim is small).
    K0 = np.zeros((dim,dim), dtype=complex)
    K1 = np.zeros((dim,dim), dtype=complex)
    for k in range(dim):
        e = np.zeros(dim, dtype=complex); e[k]=1.0
        # outcome 0:  proj0 . H
        v = proj_qubit(H_on_qubit(e, q, g, bits, W), q, 0)
        K0[:,k] = v
        # outcome 1:  X . Pfix . proj1 . H
        v = proj_qubit(H_on_qubit(e, q, g, bits, W), q, 1)
        v = phasefix_bit(v, j, T, g, bits, W)
        v = X_qubit(v, q)
        K1[:,k] = v
    return K0 @ rho @ K0.conj().T + K1 @ rho @ K1.conj().T


def repo_measWordUncompute_density(rho, T, g, bits, W):
    """Full repo channel: sequential per-bit steps j=0..W-1 (word bits are low, pos j = j)."""
    for j in range(W):
        rho = repo_step_density(rho, j, j, T, g, bits, W)   # pos j = j (word at low bits)
    return rho


def run(g, bits, seed=0):
    W = bits
    T = build_instance(g, bits, seed=seed)
    rng = np.random.default_rng(3000+seed)
    raw = rng.normal(size=2**g)+1j*rng.normal(size=2**g); alpha = raw/np.linalg.norm(raw)

    psi0 = initial_state(alpha, g, bits, W)
    psi_add = step_add(step_read(psi0, T, g, bits, W), g, bits, W)
    rho_in = density(psi_add)

    # (A) repo per-bit sequential channel
    rho_repo = repo_measWordUncompute_density(rho_in, T, g, bits, W)
    tgt = target_state(alpha, T, g, bits, W)
    rho_target = density(tgt)
    errA = np.max(np.abs(rho_repo - rho_target))

    # (B) my whole-word X-measure + single global fixup model (from the main script)
    from validate_measured_lookup_add import (xmeasure_word_project, phase_fixup,
                                              release_word_to_zero)
    rho_whole = np.zeros_like(rho_in)
    for m in range(2**W):
        post, prob = xmeasure_word_project(psi_add, m, g, bits, W)
        if prob < 1e-14: continue
        fixed = phase_fixup(post, m, T, g, bits, W)
        rel = release_word_to_zero(fixed, g, bits, W)
        rho_whole += density(rel)
    errB = np.max(np.abs(rho_repo - rho_whole))

    print(f"  [g={g} bits={bits} W={W} seed={seed}]  T={T}")
    print(f"    (A) ||repo per-bit channel  - rho_target||_inf = {errA:.3e}  "
          f"{'PASS' if errA<1e-12 else 'FAIL'}  (repo = deterministic perfect uncompute)")
    print(f"    (B) ||repo per-bit channel  - whole-word model||_inf = {errB:.3e}  "
          f"{'PASS' if errB<1e-12 else 'FAIL'}  (same channel)")
    # trace preservation sanity
    tp = abs(np.trace(rho_repo).real - np.trace(rho_in).real)
    print(f"    trace preserved: |tr(out)-tr(in)| = {tp:.3e}")
    return errA<1e-12 and errB<1e-12


if __name__ == "__main__":
    print("="*72)
    print("CORRESPONDENCE:  repo measWordUncompute (per-bit)  ==  whole-word X-measure model")
    print("  (confirms the Lean composition may reuse measWordUncompute_phaseup for the")
    print("   paper's whole-word measurement-based unlookup description)")
    print("="*72)
    ok = True
    for g in [2,3]:
        for bits in [2,3]:
            ok = run(g,bits,seed=0) and ok
    print(f"\n  ==> {'ALL PASS -- the two models are the SAME CPTP channel.' if ok else 'MISMATCH'}")
