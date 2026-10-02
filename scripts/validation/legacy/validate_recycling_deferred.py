#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
DEFINITIVE make-or-break: does INTERLEAVED recycling (read exponent bits mid-circuit, reusing wires,
with the FULL semiclassical feed-forward) reproduce the FUSED marginal (all multiplies, then ONE
coherent QFT over all exponent bits)?  This settles the INC-2 obstruction claim.

Two prior numerics were each testing the WRONG thing:
  • validate_perwindow_faithful.py  did ALL multiplies THEN a semiclassical read (no interleaving) —
    tested full-width-semiclassical ≡ coherent (Griffiths-Niu), δ=0, but NOT the interleaved recycling.
  • validate_inc2_literal_recycled.py interleaved reads with WITHIN-window feed-forward ONLY and
    compared vs a per-window BLOCK-DIAGONAL "coherent" (also reading between windows) — neither is the
    true fused full-QFT object.  Its δ≠0 is a block-diagonal artifact, NOT the recycled-vs-fused gap.

THE CORRECT TEST (this file), with the standard Shor phase-estimation structure on the coset band
(exponent bit p controls U^{2^p}, U = multiply-by-g mod N):
  (A) VALIDATE THE MODEL — single-qubit-style recycling (read each bit right after its controlled-U^{2^p},
      MSB-first, FULL feed-forward from every earlier-read bit) MUST equal the fused (all controlled
      multiplies, then ONE coherent inverse-QFT over all exponent bits, then measure).  This is the
      textbook Kitaev/Griffiths-Niu semiclassical-QFT recycling — a KNOWN theorem; if my model gives
      δ=0 here it is faithful.
  (B) INTERLEAVE-INVARIANCE — (all multiplies then full semiclassical read)  vs  (interleaved: read
      bit p right after its multiply).  Deferred-measurement ⇒ δ=0.
  (C) WINDOWED interleaving with CROSS-window feed-forward vs fused — the actual ~3n object.  Predict δ=0.
  (NEG) drop the cross-window feed-forward (read each window as an independent block) ⇒ δ≠0 (reproduces
        the agent's block-diagonal failure — confirming cross-window FF is the fix, not an obstruction).

If (A),(B),(C) are ~0 and (NEG) is large, the interleaved ~3n recycling IS marginal-correct and the
INC-2 "obstruction" was a modeling artifact (missing cross-window feed-forward).  If (A) already fails,
my model is wrong.  Report exactly.
"""
import numpy as np
import math

np.set_printoptions(precision=4, suppress=True, linewidth=160)

# ── coset-band gadget (same model as the other validators) ─────────────────────────────
def coset_band_dim_bits(N, cm):
    return int(math.ceil(math.log2((1 << cm) * N)))

def coset_band_input(N, cm, r0, Bbits):
    D = 1 << Bbits
    v = np.zeros(D, dtype=complex)
    for q in range(1 << cm):
        v[r0 + q * N] = 1.0
    return v / np.linalg.norm(v)

def ideal_mul(N, cm, base, Bbits):
    D = 1 << Bbits
    M = np.zeros((D, D), dtype=complex)
    band = 1 << cm
    for v in range(D):
        r, q = v % N, v // N
        if q >= band:
            M[v, v] = 1.0
        else:
            M[((r * base) % N) + q * N, v] = 1.0
    return M

def iqft_matrix(n):
    d = 1 << n
    return np.array([[np.exp(-2j*np.pi*j*k/d)/math.sqrt(d) for k in range(d)] for j in range(d)])

# ── U^{2^p} multiplier for exponent bit p (U = multiply-by-g) ───────────────────────────
def cmul(N, cm, g, p, Bbits):
    return ideal_mul(N, cm, pow(g, 1 << p, N), Bbits)

# ── build the pre-QFT state: |+>^eb ⊗ band(1), then controlled-U^{2^p} for each exp bit p ──
#    exponent bit p at position p (value index e has bit p = (e>>p)&1).
def pre_qft(N, cm, g, eb, Bbits):
    D_r = 1 << Bbits
    state = np.kron(np.ones(1 << eb)/math.sqrt(1 << eb), coset_band_input(N, cm, 1, Bbits)).reshape(1 << eb, D_r)
    for p in range(eb):
        for e in range(1 << eb):
            if (e >> p) & 1:
                state[e] = cmul(N, cm, g, p, Bbits) @ state[e]
    return state                                    # (2^eb, D_r)

def fused_marginal(N, cm, g, eb, Bbits):
    st = iqft_matrix(eb) @ pre_qft(N, cm, g, eb, Bbits)
    return np.array([float(np.real(np.vdot(st[a], st[a]))) for a in range(1 << eb)])

# ── semiclassical read of the FULL register on a given pre-QFT state, MSB-first, full FF ──
def semiclassical_read(state, eb, D_r, read_order, ff_mask=None):
    """state: (2^eb, D_r). read_order: list of bit positions in the order to read. ff_mask(p,q):
    True if feed-forward from measured bit q into bit p is applied (q read before p)."""
    dist = np.zeros(1 << eb)
    def rec(mat, idx, measured):
        if idx == len(read_order):
            val = sum(o << p for p, o in measured.items())
            dist[val] += float(np.real(np.vdot(mat.reshape(-1), mat.reshape(-1))))
            return
        p = read_order[idx]
        m = mat.copy()
        for e in range(1 << eb):                    # feed-forward onto |bit p = 1>
            if (e >> p) & 1:
                ph = 0.0
                for q, o in measured.items():
                    if o == 1 and (ff_mask is None or ff_mask(p, q)):
                        ph += -math.pi / (2 ** abs(p - q))
                if ph:
                    m[e] = m[e] * np.exp(1j * ph)
        m2 = m.copy()                               # H on bit p
        for e in range(1 << eb):
            if ((e >> p) & 1) == 0:
                e1 = e | (1 << p)
                a0, a1 = m[e], m[e1]
                m2[e] = (a0 + a1)/math.sqrt(2); m2[e1] = (a0 - a1)/math.sqrt(2)
        for o in (0, 1):
            mb = np.zeros_like(m2)
            for e in range(1 << eb):
                if ((e >> p) & 1) == o:
                    mb[e] = m2[e]
            md = dict(measured); md[p] = o
            rec(mb, idx + 1, md)
    rec(state.astype(complex), 0, {})
    return dist

# ── INTERLEAVED recycled: for each exp bit p (MSB→LSB): controlled-U^{2^p}, then read bit p (FF) ──
def interleaved_marginal(N, cm, g, eb, Bbits, windowed=False, wexp=2, cross_window_ff=True):
    """Read bit p right after its controlled-U^{2^p}.  MSB-first.  If windowed: process wexp bits per
    window (all wexp multiplies, then read the wexp bits) and recycle; cross_window_ff toggles feed-forward
    from EARLIER-window measured bits (the load-bearing coupling)."""
    D_r = 1 << Bbits
    state = np.kron(np.ones(1 << eb)/math.sqrt(1 << eb), coset_band_input(N, cm, 1, Bbits)).reshape(1 << eb, D_r)
    dist = np.zeros(1 << eb)
    order = list(range(eb - 1, -1, -1))             # MSB first
    # group into windows of wexp consecutive bits (MSB-first windows)
    if windowed:
        windows = [order[i:i+wexp] for i in range(0, eb, wexp)]
    else:
        windows = [[p] for p in order]

    def apply_mul(mat, p):
        out = mat.copy()
        for e in range(1 << eb):
            if (e >> p) & 1:
                out[e] = cmul(N, cm, g, p, Bbits) @ mat[e]
        return out

    def rec(mat, wi, measured):
        if wi == len(windows):
            val = sum(o << p for p, o in measured.items())
            dist[val] += float(np.real(np.vdot(mat.reshape(-1), mat.reshape(-1))))
            return
        win = windows[wi]
        m = mat
        for p in win:                               # apply this window's multiplies
            m = apply_mul(m, p)
        # read this window's bits (MSB-first within window), feed-forward
        def rd(mm, j, meas):
            if j == len(win):
                rec(mm, wi + 1, meas)
                return
            p = win[j]
            mc = mm.copy()
            for e in range(1 << eb):
                if (e >> p) & 1:
                    ph = 0.0
                    for q, o in meas.items():
                        if o == 1:
                            same_window = q in win
                            if same_window or cross_window_ff:
                                ph += -math.pi / (2 ** abs(p - q))
                    if ph:
                        mc[e] = mc[e]*np.exp(1j*ph)
            m2 = mc.copy()
            for e in range(1 << eb):
                if ((e >> p) & 1) == 0:
                    e1 = e | (1 << p); a0, a1 = mc[e], mc[e1]
                    m2[e] = (a0+a1)/math.sqrt(2); m2[e1] = (a0-a1)/math.sqrt(2)
            for o in (0, 1):
                mb = np.zeros_like(m2)
                for e in range(1 << eb):
                    if ((e >> p) & 1) == o:
                        mb[e] = m2[e]
                md = dict(meas); md[p] = o
                rd(mb, j + 1, md)
        rd(m, 0, measured)
    rec(state, 0, {})
    return dist

def bitrev(v, n): return int(format(v, f'0{n}b')[::-1], 2)
def match(a, b, n):
    d = float(np.max(np.abs(a - b)))
    r = np.array([b[bitrev(x, n)] for x in range(1 << n)])
    return min(d, float(np.max(np.abs(a - r))))

CASES = [(7,4,3,4,2),(5,4,2,4,2),(7,3,3,4,2),(11,5,2,4,2),(7,4,3,6,2),(13,4,2,4,2)]
print("="*100); print("DEFINITIVE: interleaved recycling (full feed-forward) vs fused coherent QFT"); print("="*100)

wA=wB=wC=wNEG=0.0
for (N,cm,g,eb,we) in CASES:
    Bb = coset_band_dim_bits(N, cm)
    fused = fused_marginal(N, cm, g, eb, Bb)
    # (A) full semiclassical read (all multiplies then read) vs fused
    dA = match(fused, semiclassical_read(pre_qft(N,cm,g,eb,Bb), eb, 1<<Bb, list(range(eb-1,-1,-1))), eb)
    # (B) interleaved single-bit (read each bit after its multiply) vs fused
    dB = match(fused, interleaved_marginal(N,cm,g,eb,Bb, windowed=False), eb)
    # (C) WINDOWED interleaved with cross-window FF vs fused  (THE ~3n OBJECT)
    dC = match(fused, interleaved_marginal(N,cm,g,eb,Bb, windowed=True, wexp=we, cross_window_ff=True), eb)
    # (NEG) windowed interleaved WITHOUT cross-window FF (block-diagonal) vs fused
    dN = match(fused, interleaved_marginal(N,cm,g,eb,Bb, windowed=True, wexp=we, cross_window_ff=False), eb)
    wA=max(wA,dA); wB=max(wB,dB); wC=max(wC,dC); wNEG=max(wNEG,dN)
    print(f"  N={N:>3} eb={eb} we={we} | (A)fullSC={dA:.2e}  (B)interleave1={dB:.2e}  (C)windowedFF={dC:.2e}  (NEG)noCrossFF={dN:.2e}")

print("\n"+"="*100)
print(f"(A) full semiclassical read == fused (model check, Griffiths-Niu): worst {wA:.2e}  {'OK' if wA<1e-9 else 'MODEL WRONG'}")
print(f"(B) single-bit interleaved == fused (deferred measurement):        worst {wB:.2e}  {'OK' if wB<1e-9 else 'FAIL'}")
print(f"(C) WINDOWED interleaved + cross-window FF == fused (~3n OBJECT):   worst {wC:.2e}  {'OK — BUILDABLE' if wC<1e-9 else 'FAIL — real obstruction'}")
print(f"(NEG) windowed WITHOUT cross-window FF (block-diag):               worst {wNEG:.2e}  {'OK (fires)' if wNEG>1e-3 else 'neg control did not fire'}")
ok = wA<1e-9 and wB<1e-9 and wC<1e-9 and wNEG>1e-3
print("\n"+("==> INTERLEAVED ~3n RECYCLING IS MARGINAL-CORRECT (δ=0) with cross-window feed-forward; the\n"
            "    INC-2 'obstruction' was a modeling artifact (missing cross-window FF).  BUILD IT (with cross-window FF)."
            if ok else
            "==> Something failed — inspect which check.  If (A)/(B) fail, model is wrong; if (C) fails with (A)/(B) ok,\n"
            "    the windowed interleaving is a genuine obstruction."))
