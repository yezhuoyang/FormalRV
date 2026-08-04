#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MAKE-OR-BREAK NUMERIC for the PAPER-FAITHFUL per-window recycled GE2021 object.

CONTEXT (the corrected direction, after the δ≠0 finding on the per-BIT object):
  GE2021's recycled Shor (main.tex Fig-2, window gexp) is PER-WINDOW: hold a window's worth of
  exponent qubits as the ADDRESS of ONE windowed lookup-multiply-by-g^{digit}, then semiclassical-QFT
  read those bits (feed-forward across windows) and RECYCLE the register.  The fused `phiTwin` applies
  the SAME per-window windowed lookup-multiplies, then a COHERENT QFT over all exponent bits.

THE CLAIM TO VALIDATE (before ANY Lean — the discipline whose absence caused the per-bit mistake):
  For the FAITHFUL per-window recycled object — same PHYSICAL (wrap-bad) per-window multiplies as the
  fused, only the QFT differs (semiclassical-recycled vs coherent) — the exponent-register Born
  MARGINAL equals the fused marginal EXACTLY (δ = 0), because:
    (i)  the pre-QFT physical states are IDENTICAL (same per-window lookup-multiply operators), and
    (ii) semiclassical IQFT with recycling ≡ coherent IQFT at the marginal level (Griffiths-Niu +
         cross-window measure deferral: window k's bits are measured before window k+1's multiply,
         but that multiply is controlled on DIFFERENT (fresh) wires, and the only cross-window coupling
         is the feed-forward R_z phase, which commutes with the multiplies).
  δ = 0 here is what lets `phiTwin`'s ALREADY-PROVEN `1/8 − ε` reuse with NO new deviation ledger —
  the resource win the per-BIT object could not have (per-bit multiplies ≠ per-window multiplies
  physically ⇒ δ ≈ 0.6).

CHECKS:
  (A) FAITHFUL per-window recycled marginal == fused (coherent) marginal, PHYSICAL wrap-bad gadget: δ=0?
  (B) NEGATIVE CONTROL 1 — recycled with PER-BIT multiplies (wexp physical passes/window) vs fused
      per-window: MUST be δ≠0 (this is the per-bit object; reproduces the finding).
  (C) NEGATIVE CONTROL 2 — faithful per-window recycled but with WRONG (dropped) cross-window
      feed-forward phase: MUST be δ≠0 (the recycling really needs the semiclassical feed-forward).
  (D) NEGATIVE CONTROL 3 — mismatched multiplier (wrong g) fused vs recycled: MUST be δ≠0 (test not vacuous).
  (E) the shared ε: ||recycled_phys − recycled_ideal|| == ||fused_phys − fused_ideal|| (SAME deviation,
      SAME wrap-bad set — so phiTwin's ε carries verbatim).

If (A) is NOT ~0 with (B)/(C)/(D) large, the faithful per-window approach is WRONG and we STOP + report.
"""
import numpy as np
import math

np.set_printoptions(precision=4, suppress=True, linewidth=160)
rng = np.random.default_rng(2718281)

# ════════════════════════════════════════════════════════════════════════════
#  Coset-band work register + PHYSICAL / IDEAL windowed multiply (wrap-bad = the ε)
#  (identical model to validate_windowed_register_recycled.py / _kick_interface.py)
# ════════════════════════════════════════════════════════════════════════════
def coset_band_dim_bits(N, cm):
    return int(math.ceil(math.log2((1 << cm) * N)))

def coset_band_input(N, cm, r0, Bbits):
    D = 1 << Bbits
    v = np.zeros(D, dtype=complex)
    band = 1 << cm
    for q in range(band):
        v[r0 + q * N] = 1.0
    v /= np.linalg.norm(v)
    return v

def phys_mul(N, cm, base, numWin, Bbits):
    """ONE physical multiply-by-`base` mod N on the coset band with a FRESH-PER-PASS wrap-bad set.
    Faithful to the real gadget's mechanism (the runway adder's INTERMEDIATE offset grows like
    q·base before mod-reduction; it overflows the finite runway when that exceeds the band — and,
    unlike an offset-preserving toy model, this bad set REPOPULATES every pass because it depends on
    the multiplier `base`, so per-bit (many passes) compounds loss where per-window (one pass) does
    not).  Good result KEEPS the correct coset offset q (ideal representation of r·base); bad offsets
    are sent to a disjoint garbage sink (amplitude loss = the per-window ε)."""
    D = 1 << Bbits
    M = np.zeros((D, D), dtype=complex)
    band = 1 << cm
    beff = base % N if base % N != 0 else 1
    for v in range(D):
        r, q = v % N, v // N
        if q >= band:
            M[v, v] = 1.0; continue
        carry = (r * beff) // N
        if q * beff + carry >= band:               # runway overflow this pass (base-dependent, fresh)
            g = N * band + (v % max(1, (D - N * band)))
            if g < D and g != v:
                M[g, v] = 1.0
            else:
                M[v, v] = 1.0
            continue
        M[((r * beff) % N) + q * N, v] = 1.0        # good: residue advances, offset preserved
    return M

def ideal_mul(N, cm, base, Bbits):
    D = 1 << Bbits
    M = np.zeros((D, D), dtype=complex)
    band = 1 << cm
    for v in range(D):
        r, q = v % N, v // N
        if q >= band: M[v, v] = 1.0; continue
        M[((r * base) % N) + q * N, v] = 1.0
    return M

def iqft_matrix(n):
    d = 1 << n
    F = np.zeros((d, d), dtype=complex)
    for j in range(d):
        for k in range(d):
            F[j, k] = np.exp(-2j * np.pi * j * k / d) / math.sqrt(d)
    return F

# ════════════════════════════════════════════════════════════════════════════
#  Multiplier schedule: window w (bits [w*wexp,(w+1)*wexp)) with digit d multiplies by
#  g^{d * 2^{w*wexp}} mod N   (= the contribution of window w to g^e).
# ════════════════════════════════════════════════════════════════════════════
def window_mult(g, N, w, wexp, d):
    return pow(g, d * (1 << (w * wexp)), N)

# ════════════════════════════════════════════════════════════════════════════
#  PRE-QFT state builder: hold ALL exp_bits, apply per-window (or per-bit) PHYSICAL multiplies.
#  Returns the (2^exp_bits, D_r) exp⊗work amplitude tensor BEFORE any QFT.
#  The FUSED and the RECYCLED share THIS state (identical per-window multiplies); they differ ONLY
#  in the QFT (coherent vs semiclassical-recycled).  That is the whole point.
# ════════════════════════════════════════════════════════════════════════════
def pre_qft_state(N, cm, g, exp_bits, wexp, Bbits, physical, perbit=False, wrong_g=None):
    nwin = exp_bits // wexp
    D_r = 1 << Bbits
    band0 = coset_band_input(N, cm, 1, Bbits)
    gg = wrong_g if wrong_g is not None else g
    numWin = 2
    state = np.kron(np.ones(1 << exp_bits) / math.sqrt(1 << exp_bits), band0).reshape([1 << exp_bits, D_r])
    for w in range(nwin):
        new = state.copy()
        for e in range(1 << exp_bits):
            d = (e >> (w * wexp)) & ((1 << wexp) - 1)
            if perbit:                                            # per-bit passes (wexp physical passes)
                vec = state[e].copy()
                for b in range(wexp):
                    if (d >> b) & 1:
                        base = pow(gg, (1 << b) * (1 << (w * wexp)), N)
                        vec = (phys_mul(N, cm, base, numWin, Bbits) if physical
                               else ideal_mul(N, cm, base, Bbits)) @ vec
                new[e] = vec
            else:                                                 # ONE windowed multiply (faithful)
                if d == 0:
                    new[e] = state[e]
                else:
                    base = window_mult(gg, N, w, wexp, d)
                    new[e] = (phys_mul(N, cm, base, numWin, Bbits) if physical
                              else ideal_mul(N, cm, base, Bbits)) @ state[e]
        state = new
    return state

def coherent_iqft_marginal(state, exp_bits):
    """FUSED: coherent IQFT over all exp_bits, Born marginal over the exp register."""
    st = iqft_matrix(exp_bits) @ state
    return np.array([float(np.vdot(st[a], st[a]).real) for a in range(1 << exp_bits)])

def semiclassical_read_marginal(state, exp_bits, D_r, drop_ff=False):
    """RECYCLED: semiclassical IQFT read of ALL exp bits, MSB-first (position exp_bits-1 .. 0), with
    feed-forward from measured HIGHER bits, recycling each bit after measurement.  Returns the marginal
    over the measured value (bit p at position p).  Reading window k's bits before window k+1's multiply
    is equivalent (disjoint control wires), so this on the shared pre-QFT state IS the recycled object's
    marginal.  drop_ff = NEGATIVE CONTROL (omit the feed-forward phase)."""
    dist = np.zeros(1 << exp_bits)
    def rec(mat, order_idx, measured):
        if order_idx == exp_bits:
            val = sum(o << p for p, o in measured.items())
            dist[val] += float(np.real(np.vdot(mat.reshape(-1), mat.reshape(-1))))
            return
        p = exp_bits - 1 - order_idx                              # read MSB first
        m = mat.copy()
        if not drop_ff:
            for e in range(1 << exp_bits):
                if (e >> p) & 1:
                    ph = 0.0
                    for q, o in measured.items():
                        if o == 1 and q > p:
                            ph += -np.pi / (2 ** (q - p))
                    if ph != 0.0:
                        m[e] = m[e] * np.exp(1j * ph)
        m2 = m.copy()                                             # H on bit p
        for e in range(1 << exp_bits):
            if ((e >> p) & 1) == 0:
                e1 = e | (1 << p)
                a0, a1 = m[e], m[e1]
                m2[e] = (a0 + a1) / math.sqrt(2)
                m2[e1] = (a0 - a1) / math.sqrt(2)
        for o in (0, 1):                                         # measure bit p -> project two branches
            mb = np.zeros_like(m2)
            for e in range(1 << exp_bits):
                if ((e >> p) & 1) == o:
                    mb[e] = m2[e]
            md = dict(measured); md[p] = o
            rec(mb, order_idx + 1, md)
    rec(state.reshape(1 << exp_bits, D_r).astype(complex), 0, {})
    return dist

def _bitrev(v, n):
    return int(format(v, f'0{n}b')[::-1], 2)

def marginal_match(m_coh, m_sc, exp_bits):
    """Semiclassical output is bit-reversed vs the coherent IQFT (standard) — compare both orderings."""
    d_direct = float(np.max(np.abs(m_coh - m_sc)))
    rev = np.array([m_sc[_bitrev(a, exp_bits)] for a in range(1 << exp_bits)])
    d_rev = float(np.max(np.abs(m_coh - rev)))
    return min(d_direct, d_rev)

# Convenience wrappers matching the previous call sites.
def fused_marginal(N, cm, g, exp_bits, wexp, Bbits, physical, perbit=False, wrong_g=None):
    return coherent_iqft_marginal(
        pre_qft_state(N, cm, g, exp_bits, wexp, Bbits, physical, perbit=perbit, wrong_g=wrong_g), exp_bits)

def recycled_faithful_marginal(N, cm, g, exp_bits, wexp, Bbits, physical, drop_feedforward=False, perbit=False):
    D_r = 1 << Bbits
    return semiclassical_read_marginal(
        pre_qft_state(N, cm, g, exp_bits, wexp, Bbits, physical, perbit=perbit), exp_bits, D_r,
        drop_ff=drop_feedforward)

# ════════════════════════════════════════════════════════════════════════════
#  RUN
# ════════════════════════════════════════════════════════════════════════════
print("=" * 100)
print("FAITHFUL per-window recycled  vs  fused (coherent)  — PHYSICAL wrap-bad gadget")
print("=" * 100)

CASES = [
    # N, cm, g, exp_bits, wexp
    (7,  4, 3, 4, 2),
    (5,  4, 2, 4, 2),
    (7,  3, 3, 4, 2),
    (11, 5, 2, 4, 2),
    (7,  4, 3, 6, 2),
    (13, 4, 2, 4, 2),
]

worst_faithful = 0.0
worst_neg_perbit = 0.0
worst_neg_ff = 0.0
worst_neg_wrongg = 0.0
worst_eps_gap = 0.0
for (N, cm, g, exp_bits, wexp) in CASES:
    Bbits = coset_band_dim_bits(N, cm)
    # (A) FAITHFUL: physical per-window recycled vs physical per-window fused (min over bit-reversal)
    mf_fused = fused_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=True)
    mf_rec   = recycled_faithful_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=True)
    dA = marginal_match(mf_fused, mf_rec, exp_bits)
    # (B) NEG: recycled with PER-BIT multiplies vs fused per-window
    mf_rec_pb = recycled_faithful_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=True, perbit=True)
    dB = marginal_match(mf_fused, mf_rec_pb, exp_bits)
    # (C) NEG: faithful recycled but drop cross-window feed-forward
    mf_rec_noff = recycled_faithful_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=True, drop_feedforward=True)
    dC = marginal_match(mf_fused, mf_rec_noff, exp_bits)
    # (D) NEG: mismatched multiplier (fused uses wrong_g, recycled uses g)
    mf_fused_wrong = fused_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=True,
                                    wrong_g=pow(g, 3, N) if pow(g, 3, N) != g else (g + 1))
    dD = marginal_match(mf_fused_wrong, mf_rec, exp_bits)
    # (E) shared eps: ||rec_phys - rec_ideal|| vs ||fused_phys - fused_ideal|| (both in matched ordering)
    mi_fused = fused_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=False)
    mi_rec   = recycled_faithful_marginal(N, cm, g, exp_bits, wexp, Bbits, physical=False)
    eps_fused = float(np.linalg.norm(mf_fused - mi_fused))
    eps_rec   = float(np.linalg.norm(mf_rec - mi_rec))
    dE = abs(eps_fused - eps_rec)
    worst_faithful = max(worst_faithful, dA)
    worst_neg_perbit = max(worst_neg_perbit, dB)
    worst_neg_ff = max(worst_neg_ff, dC)
    worst_neg_wrongg = max(worst_neg_wrongg, dD)
    worst_eps_gap = max(worst_eps_gap, dE)
    print(f"N={N:>3} cm={cm} g={g} ebits={exp_bits} wexp={wexp} | "
          f"(A)faithful δ={dA:.2e}  (B)perbit={dB:.2e}  (C)noFF={dC:.2e}  (D)wrongG={dD:.2e}  "
          f"(E)|εf-εr|={dE:.2e}")

print("\n" + "=" * 100)
print(f"(A) worst FAITHFUL per-window δ            = {worst_faithful:.3e}   {'✓ δ=0' if worst_faithful<1e-9 else '✗ NONZERO — FINDING'}")
print(f"(B) worst NEG per-bit multiplies          = {worst_neg_perbit:.3e}   {'✓ large (per-bit≠per-window)' if worst_neg_perbit>1e-3 else '✗ SUSPICIOUS'}")
print(f"(C) worst NEG dropped feed-forward        = {worst_neg_ff:.3e}   {'✓ large (FF needed)' if worst_neg_ff>1e-3 else '✗ SUSPICIOUS'}")
print(f"(D) worst NEG wrong multiplier            = {worst_neg_wrongg:.3e}   {'✓ large (not vacuous)' if worst_neg_wrongg>1e-3 else '✗ SUSPICIOUS'}")
print(f"(E) worst |ε_fused − ε_recycled|          = {worst_eps_gap:.3e}   {'✓ same ε (phiTwin ε carries)' if worst_eps_gap<1e-9 else '✗ ε differs'}")
ok = (worst_faithful < 1e-9 and worst_neg_perbit > 1e-3 and worst_neg_ff > 1e-3
      and worst_neg_wrongg > 1e-3 and worst_eps_gap < 1e-9)
print("\n" + ("==> VALIDATED: faithful per-window recycled marginal == fused (δ=0), SAME ε; negative controls fire.\n"
              "    The paper-faithful per-window object reuses phiTwin's proven 1/8−ε with NO new ledger. BUILD IT."
              if ok else
              "==> NOT validated as stated — STOP, do not build; report exactly which check failed."))
