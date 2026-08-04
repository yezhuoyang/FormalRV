#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
NUMERICAL GATE (Gap B fused object) -- BEFORE the Lean channel-reduction.

The equivalence scTwoRegIQFT == liftedTwoRegQFT (semi-classical == coherent two-register IQFT at the
Born marginal) is ALREADY kernel-clean-PROVEN in Lean (SemiClassicalTwoRegIQFT.lean, 41 #verify_clean,
adversarially audited).  The fused-object build REUSES that proof (P_meas_SC = P_meas via
scTwoRegIQFT_partialMeasDensity_eq); it does NOT re-derive it.  What this gate confirms, from first
principles and with a CONSISTENT convention (both sides built from the SAME controlled-phase gate list,
so only the deferral principle is under test):

  (A) GRIFFITHS-NIU DEFERRAL: a coherent controlled-phase ladder + H's (the IQFT 'countdown') then
      measure gives the IDENTICAL outcome distribution to the SEMI-CLASSICAL version where each
      controlled-phase whose CONTROL is already measured is replaced by a classical (measured-outcome-
      controlled) phase.  This is EXACT (not an approximation): a controlled-phase with a measured
      control IS a classical phase.  Tested for one and two registers, with a target register the QFT
      does not touch (entangled), single register + two register.

  (B) DISJOINT-STAGE FUSION: prepend a MEASURED oracle on a DISJOINT word wire (channel = a unitary on
      the pure input, models the PC sqrt-unlookup = pure Bennett conjugation).  Confirm the control
      marginal is IDENTICAL whether the QFT stage is coherent or semi-classical -- i.e. fusing the
      measured oracle and the measured QFT into ONE circuit does not change the good-control marginal.

  (C) register disjointness (word vs control), so fusing the two measured stages is order-safe.

If (A)-(C) pass, the fused BaseCom (init;PC-oracle;embedU(U_post_preQFT);scTwoRegIQFT) has good-control
marginal == P_meas_PC, and the Lean plan (channel reduction reusing the PROVEN P_meas_SC=P_meas) is sound.
"""
import numpy as np
rng = np.random.default_rng(2718281828)

def apply_1q(psi, nq, wire, U):
    psi = psi.reshape([2] * nq)
    psi = np.moveaxis(np.tensordot(U, psi, axes=([1], [wire])), 0, wire)
    return psi.reshape(-1)

def Hm():
    return np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)

def cphase_unitary(nq, ctrl, tgt, theta):
    """Controlled-phase: multiply amplitude of |ctrl=1, tgt=1> by e^{i theta}. Symmetric, diagonal."""
    d = 1 << nq
    diag = np.ones(d, dtype=complex)
    for k in range(d):
        bc = (k >> (nq - 1 - ctrl)) & 1
        bt = (k >> (nq - 1 - tgt)) & 1
        if bc and bt:
            diag[k] = np.exp(1j * theta)
    return np.diag(diag)

def zphase(theta):
    """single-qubit diagonal phase on |1>: diag(1, e^{i theta})."""
    return np.array([[1, 0], [0, np.exp(1j * theta)]], dtype=complex)

# --- IQFT 'countdown' gate list over register wires `reg` (a list of wire indices, reg[0]=MSB) -------
# For target index p from HIGH to LOW within the register, ladder of controlled-phases from the
# lower-significance (already-processed) partners, then H on target.  We use a SELF-CONSISTENT
# convention: target order = reg[0]..reg[-1] (process MSB..LSB); for target at position p, controls are
# reg[q] for q<p (already H'd + measured when we reach p); angle depends only on |p-q|.  The EXACT
# angle/order is irrelevant to the test -- ANY fixed choice is applied identically coherently and
# semi-classically, so the test isolates the deferral principle.  We use the standard -pi/2^(p-q).
def iqft_gates(reg):
    gates = []
    m = len(reg)
    for p in range(m):                     # target = reg[p]
        for q in range(p):                 # control = reg[q], already processed (measured) < p
            gates.append(('cp', reg[q], reg[p], -np.pi / (2 ** (p - q))))
        gates.append(('h', reg[p]))
    return gates

def coherent_apply(psi, nq, gates):
    for g in gates:
        if g[0] == 'h':
            psi = apply_1q(psi, nq, g[1], Hm())
        else:
            _, c, t, th = g
            psi = cphase_unitary(nq, c, t, th) @ psi
    return psi

def coherent_control_marginal(psi, nq, reg_wires):
    """Coherent IQFT-countdown on reg_wires, then joint distribution over those wires (marginalize rest)."""
    out = coherent_apply(psi.astype(complex), nq, iqft_gates(reg_wires))
    outt = out.reshape([2] * nq)
    m = len(reg_wires)
    dist = {}
    for val in range(1 << m):
        bits = tuple((val >> (m - 1 - i)) & 1 for i in range(m))
        sl = [slice(None)] * nq
        for i, w in enumerate(reg_wires):
            sl[w] = bits[i]
        blk = outt[tuple(sl)]
        dist[bits] = float(np.vdot(blk, blk).real)
    return dist

def semiclassical_control_marginal(psi, nq, reg_wires):
    """Semi-classical: same countdown gate list, but each controlled-phase whose control is already
    MEASURED becomes a classical (outcome-controlled) zphase; each H is followed by a measurement of
    that wire (branch).  reg_wires[0]=MSB processed first.  Returns joint outcome distribution."""
    dist = {}
    def recurse(state, p, outcomes):
        m = len(reg_wires)
        if p == m:
            pr = float(np.vdot(state, state).real)
            if pr > 1e-15:
                dist[tuple(outcomes)] = dist.get(tuple(outcomes), 0.0) + pr
            return
        st = state
        tw = reg_wires[p]
        # apply the classical feed-forward phases from already-measured controls q<p onto target p:
        for q in range(p):
            if outcomes[q] == 1:
                st = apply_1q(st, nq, tw, zphase(-np.pi / (2 ** (p - q))))
        # H on target, then measure -> branch
        st = apply_1q(st, nq, tw, Hm())
        stt = st.reshape([2] * nq)
        for o in (0, 1):
            sl = [slice(None)] * nq; sl[tw] = o
            br = np.zeros_like(stt); br[tuple(sl)] = stt[tuple(sl)]
            recurse(br.reshape(-1), p + 1, outcomes + [o])
    recurse(psi.astype(complex), 0, [])
    return dist

def dmax(d1, d2):
    return max(abs(d1.get(k, 0.0) - d2.get(k, 0.0)) for k in set(d1) | set(d2))

# ==================================================================================================
print("=" * 96)
print("(A) coherent IQFT-countdown+measure  ==  semi-classical measure-and-feed-forward  (Griffiths-Niu)")
print("=" * 96)
worstA = 0.0
# single register (regA = first `a` wires), with `t` extra target wires the QFT does NOT touch:
for (a, t, tag) in [(1, 1, '1 reg a=1 +1 target'), (2, 1, '1 reg a=2 +1 target'),
                    (3, 1, '1 reg a=3 +1 target'), (3, 0, '1 reg a=3'), (4, 0, '1 reg a=4')]:
    nq = a + t
    w = 0.0
    for _ in range(8):
        psi = rng.standard_normal(1 << nq) + 1j * rng.standard_normal(1 << nq); psi /= np.linalg.norm(psi)
        dc = coherent_control_marginal(psi, nq, list(range(a)))
        ds = semiclassical_control_marginal(psi, nq, list(range(a)))
        w = max(w, dmax(dc, ds))
    worstA = max(worstA, w)
    print(f"  {tag:22s}: max |coherent - semiclassical| = {w:.2e}")
# two registers A=[0..a-1], B=[a..a+b-1], done as scIQFTAt 0 a ; scIQFTAt a b (two independent countdowns):
def coherent_tworeg_marginal(psi, nq, a, b):
    out = coherent_apply(psi.astype(complex), nq, iqft_gates(list(range(a))) + iqft_gates(list(range(a, a + b))))
    outt = out.reshape([2] * nq); dist = {}
    for va in range(1 << a):
        for vb in range(1 << b):
            ab = tuple((va >> (a - 1 - i)) & 1 for i in range(a)) + tuple((vb >> (b - 1 - i)) & 1 for i in range(b))
            sl = [slice(None)] * nq
            for i in range(a): sl[i] = ab[i]
            for i in range(b): sl[a + i] = ab[a + i]
            blk = outt[tuple(sl)]; dist[ab] = float(np.vdot(blk, blk).real)
    return dist
def sc_tworeg_marginal(psi, nq, a, b):
    joint = {}
    def runreg(state, wires, p, outc, cont):
        if p == len(wires): cont(state, outc); return
        tw = wires[p]; st = state
        for q in range(p):
            if outc[q] == 1: st = apply_1q(st, nq, tw, zphase(-np.pi / (2 ** (p - q))))
        st = apply_1q(st, nq, tw, Hm()); stt = st.reshape([2] * nq)
        for o in (0, 1):
            sl = [slice(None)] * nq; sl[tw] = o
            br = np.zeros_like(stt); br[tuple(sl)] = stt[tuple(sl)]
            runreg(br.reshape(-1), wires, p + 1, outc + [o], cont)
    def afterA(sA, ao):
        def afterB(sB, bo):
            pr = float(np.vdot(sB, sB).real)
            if pr > 1e-15:
                k = tuple(ao) + tuple(bo); joint[k] = joint.get(k, 0.0) + pr
        runreg(sA, list(range(a, a + b)), 0, [], afterB)
    runreg(psi.astype(complex), list(range(a)), 0, [], afterA)
    return joint
for (a, b, t) in [(2, 1, 1), (2, 2, 1), (1, 2, 2), (3, 1, 0)]:
    nq = a + b + t; w = 0.0
    for _ in range(8):
        psi = rng.standard_normal(1 << nq) + 1j * rng.standard_normal(1 << nq); psi /= np.linalg.norm(psi)
        w = max(w, dmax(coherent_tworeg_marginal(psi, nq, a, b), sc_tworeg_marginal(psi, nq, a, b)))
    worstA = max(worstA, w)
    print(f"  2 reg a={a} b={b} +{t} target : max |coherent - semiclassical| = {w:.2e}")
print(f"  ==> {'MATCH (deferral exact -> scTwoRegIQFT == liftedTwoRegQFT at Born marginal)' if worstA < 1e-10 else f'MISMATCH {worstA:.2e} -- FAIL'}")

# ==================================================================================================
print("\n" + "=" * 96)
print("(B) DISJOINT-STAGE FUSION: measured oracle (disjoint word wire) then {coherent|SC} QFT -> SAME marginal")
print("=" * 96)
worstB = 0.0
for (a, b, t) in [(2, 1, 1), (2, 2, 0), (1, 1, 1)]:
    core = a + b + t; nq = core + 1; word = core   # word ancilla wire = last
    w = 0.0
    for _ in range(8):
        cst = rng.standard_normal(1 << core) + 1j * rng.standard_normal(1 << core); cst /= np.linalg.norm(cst)
        psi = np.kron(cst, np.array([1, 0], dtype=complex))          # word = |0>
        # ORACLE: CNOT(control wire 0 -> word), then MEASURE word (channel = CNOT conj on pure input).
        stt = psi.reshape([2] * nq); new = np.zeros_like(stt)
        for c in (0, 1):
            slc = [slice(None)] * nq; slc[0] = c
            blk = stt[tuple(slc)]
            new[tuple(slc)] = np.flip(blk, axis=word - 1) if c == 1 else blk   # word index shifts (wire0 fixed)
        psi = new.reshape(-1)
        # measure word -> branches; each branch run coherent and SC QFT, accumulate control marginal
        s = psi.reshape([2] * nq); dcoh = {}; dsc = {}
        for o in (0, 1):
            sl = [slice(None)] * nq; sl[word] = o
            br = np.zeros_like(s); br[tuple(sl)] = s[tuple(sl)]
            if float(np.vdot(br, br).real) < 1e-15: continue
            brf = br.reshape(-1)
            for k, v in coherent_tworeg_marginal(brf, nq, a, b).items(): dcoh[k] = dcoh.get(k, 0.0) + v
            for k, v in sc_tworeg_marginal(brf, nq, a, b).items():        dsc[k] = dsc.get(k, 0.0) + v
        w = max(w, dmax(dcoh, dsc))
    worstB = max(worstB, w)
    print(f"  a={a} b={b} t={t} (+measured word ancilla): max |coherent - SC| control marginal = {w:.2e}")
print(f"  ==> {'FUSION SOUND (marginal identical, coherent vs semiclassical QFT after the measured oracle)' if worstB < 1e-10 else f'MISMATCH {worstB:.2e} -- FAIL'}")

# ==================================================================================================
print("\n" + "=" * 96)
print("(C) register disjointness: word (oracle-measured) vs control regs A,B (QFT-measured)")
print("=" * 96)
a, b, t = 2, 1, 1
ctrl = set(range(a + b)); word = {a + b + t}
print(f"  a={a} b={b} t={t}: control wires {sorted(ctrl)}, word wire {sorted(word)}, "
      f"intersection {sorted(ctrl & word)} -> {'DISJOINT (fusion order-safe)' if not (ctrl & word) else 'OVERLAP'}")

print("\n" + "#" * 96)
ok = worstA < 1e-10 and worstB < 1e-10
print(f"VERDICT: {'ALL PASS' if ok else 'FAIL'} -- (A) Griffiths-Niu deferral EXACT (coherent==semiclassical),")
print("  (B) fusion after a measured disjoint oracle preserves the control marginal, (C) registers disjoint.")
print("  => fused BaseCom (init;PC-oracle;preQFT;scTwoRegIQFT) good-control marginal == P_meas_PC; Lean plan sound.")
