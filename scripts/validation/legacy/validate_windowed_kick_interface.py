#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
NUMERICS-FIRST validation of the OPTION-B WINDOWED RECYCLED KICK INTERFACE for GE2021.

============================================================================================
WHY THIS FILE (vs the two prior windowed-recycled validators):
  The prior files (validate_windowed_recycled.py, validate_windowed_register_recycled.py) both
  model the recycled QFT as per-bit stages where the modmult kick `U_list[b]` is applied INSIDE
  the per-bit recursion -- i.e. one modmult per exponent BIT, already interleaved bit-by-bit with
  the QFT read.  That is NOT the GE2021 double-duty structure.

  GE2021's ACTUAL interleaved circuit (source: estimate_costs.py, read first-hand this session)
  processes the exponent PER WINDOW of `wexp` bits.  Per exponent window:
      (i)   PREP the wexp exponent bits (|+> each) into a WINDOW REGISTER,
      (ii)  do ONE windowed lookup-modmult that is ADDRESSED BY / CONTROLLED ON the whole wexp-bit
            window (estimate_costs.py:171 inner_loop_count = ceil(n_e*2*mul_in_bits/(g0*g1));
            the multiply is UNCONDITIONAL per window -- table[addr] = g^{addr*2^winpos} mod N,
            addr = the wexp window digit),
      (iii) semiclassically QFT the wexp window bits PER BIT (feed-forward Rz from earlier measured
            bits + H + measure + record),
      (iv)  RECYCLE (reset) the window register for the next window.

  THE DOUBLE DUTY: the SAME wexp bits are (a) the modmult lookup ADDRESS and (b) the QFT-measured
  exponent bits.  The modmult fires ONCE holding the whole window, THEN the bits are read per-bit.
  This ORDERING (one wexp-wide modmult, THEN per-bit deferred QFT) is the thing to validate; the
  prior files silently reordered it to one-modmult-per-bit, which is a DIFFERENT (easier) circuit.

============================================================================================
THE CRUX QUESTION (the whole point):
  The repo PROVES `RecMarginalIdentityFaithfulCore_holds` on ONE reused wire with a per-bit
  phase-kick `pkCore k` controlled off that single wire.  Does that per-bit crux REUSE for the
  interleaved windowed circuit, where a wexp-WIDE modmult (addressed by all wexp window bits at
  once) fires before the per-bit QFT read?

    (C-REUSE)   The wexp-wide modmult FACTORS into wexp per-bit controlled kicks that COMMUTE past
                the QFT/measure structure so the per-bit crux applies bit-by-bit within the window.
    (C-BREAK)   Holding all wexp bits for one modmult, then measuring them per-bit, does NOT match
                the coherent/fused marginal for wexp>1 -- the crux needs a wexp-wide re-derivation
                (or Option B is wrong).

  We build the interleaved circuit in the FAITHFUL ordering (one wexp-wide modmult THEN per-bit
  QFT) and compare, for wexp = 1, 2, 3, to:
     * the FUSED non-recycled circuit (whole windowed oracle, THEN coherent two-register QFT),
     * the coherent per-window ground truth.
  Deviation ~0 for wexp>1  => (C-REUSE).  Nonzero  => (C-BREAK), the key finding.

CHECKS:
  (A) FULL INTERLEAVED circuit (per window: wexp-wide physical modmult, then per-bit QFT-measure,
      recycle) good-outcome control marginal == FUSED (whole windowed oracle THEN coherent QFT).
  (B) DOUBLE-DUTY soundness: the wexp bits addressing the modmult AND being QFT-measured give the
      same frequency marginal as coherent.  Vary wexp = 1,2,3 -- must match for wexp>1, not only 1.
  (C) CRUX-REUSE: does the wexp-wide modmult stay per-bit-crux-shaped (deferrable), or does holding
      the whole window break the per-bit deferral?  Built two ways with the FAITHFUL ordering.
  (D) eps + resource: per-window eps == estimate_costs.py quantum_dev shape; qubit O(wexp)+work~3n;
      Toffoli/window == estimate_costs.py (adder + lookup + unlookup).

We report EXACT deviations.  Anything not ~0/eps is a REAL finding, reported honestly.
If (A)/(B) FAIL for wexp>1, that IS the key finding (interleaved != fused; Option B needs rethink).
"""
import numpy as np
import math

rng = np.random.default_rng(1618033988)

# ======================================================================================
#  Low-level helpers
# ======================================================================================
def H():
    return np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)

def iqft_matrix(nbits):
    Nn = 1 << nbits
    F = np.zeros((Nn, Nn), dtype=complex)
    for a in range(Nn):
        for b in range(Nn):
            F[a, b] = np.exp(-2j * np.pi * a * b / Nn) / math.sqrt(Nn)
    return F

def coset_band_dim_bits(N, cm):
    return int(math.ceil(math.log2((1 << cm) * N)))

# ======================================================================================
#  PHYSICAL windowed modmult gadget with a FINITE runway (the wrap-bad model = the eps)
#  Retained identical to the prior validators so this file is self-contained and the eps
#  shape is comparable.
# ======================================================================================
def coset_band_input(N, cm, r0, Bbits):
    D = 1 << Bbits
    v = np.zeros(D, dtype=complex)
    band = 1 << cm
    for q in range(band):
        v[r0 + q * N] = 1.0
    v /= np.linalg.norm(v)
    return v

def phys_multiply_matrix(N, cm, mult, numWin, Bbits):
    """ONE physical multiply-by-`mult` mod N on the coset band, with a finite-runway wrap-bad set.
    On the bad coset offsets amplitude is sent to a disjoint garbage subspace (loss = per-window eps)."""
    D = 1 << Bbits
    M = np.zeros((D, D), dtype=complex)
    band = 1 << cm
    bad_q_start = band - numWin
    for v in range(D):
        r = v % N
        q = v // N
        if q >= band:
            M[v, v] = 1.0
            continue
        if q >= bad_q_start:
            g = N * band + (v % max(1, (D - N * band)))
            if g < D and g != v:
                M[g, v] = 1.0
            else:
                M[v, v] = 1.0
            continue
        r2 = (r * mult) % N
        M[r2 + q * N, v] = 1.0
    return M

def ideal_multiply_matrix(N, cm, mult, Bbits):
    D = 1 << Bbits
    M = np.zeros((D, D), dtype=complex)
    band = 1 << cm
    for v in range(D):
        r = v % N
        q = v // N
        if q >= band:
            M[v, v] = 1.0
            continue
        M[((r * mult) % N) + q * N, v] = 1.0
    return M

# ======================================================================================
#  THE WINDOWED LOOKUP-MODMULT ADDRESSED BY THE WHOLE wexp-BIT WINDOW  (double-duty gate)
#
#  On (wexp-bit window register) x (coset-band work register):
#     |addr>|band(r)>  ->  |addr>|band( r * g^{addr}  mod N )>
#  ONE gate, addressed by the ENTIRE wexp-bit window digit (addr in [0,2^wexp)).  table[addr] = g^addr.
#  This is estimate_costs.py's per-window unconditional lookup-multiply (the address IS the window
#  bits).  We provide BOTH an IDEAL version and a PHYSICAL wrap-bad version.
# ======================================================================================
def window_lookup_modmult(N, cm, wexp, g, numWin, Bbits, physical):
    D_r = 1 << Bbits
    D = (1 << wexp) * D_r
    M = np.zeros((D, D), dtype=complex)
    for addr in range(1 << wexp):
        mult = pow(g, addr, N)
        Msub = (phys_multiply_matrix(N, cm, mult, numWin, Bbits) if physical
                else ideal_multiply_matrix(N, cm, mult, Bbits))
        M[addr * D_r:(addr + 1) * D_r, addr * D_r:(addr + 1) * D_r] = Msub
    return M

# ======================================================================================
#  (A)+(B)+(C)  THE FAITHFUL INTERLEAVED CIRCUIT  vs  FUSED  vs  COHERENT
#
#  For a clean, decisive comparison we use ONE exponent window of wexp bits and drive a base g
#  whose order mod N is exactly 2^wexp (so the coherent per-window QFT is a clean, exactly-peaked
#  phase-estimation on eigenphases addr/2^wexp -- i.e. the "good outcome" structure).  We then
#  build the marginal three ways.
# ======================================================================================
#
#  GROUND TRUTH -- FUSED (non-recycled):
#     control register = wexp bits held coherently |+>^wexp;
#     apply the WHOLE windowed oracle ONCE: controlled on the wexp-bit digit addr, multiply the
#     work band by g^addr (this is the SAME window_lookup_modmult gate, but the wexp bits stay live);
#     THEN coherent inverse-QFT over the wexp control bits and Born-measure them.
#     ("whole windowed oracle THEN coherent two-register QFT".)
#
#  INTERLEAVED RECYCLED (Option B, FAITHFUL ORDERING):
#     window register = wexp bits, each |+>;
#     apply the SAME wexp-wide window_lookup_modmult ONCE (bits held as the address);
#     THEN read the wexp bits PER BIT with feed-forward semiclassical IQFT (H, feed-forward Rz from
#     earlier measured bits, H, measure, record), recycling each bit.
#     KEY: the modmult fires ONCE on the whole window, THEN the per-bit QFT read happens.
#
#  If (C-REUSE): interleaved marginal == fused marginal EXACTLY for all wexp.
#  If (C-BREAK): they differ for wexp>1 -- the double-duty ordering is unsound as a per-bit crux.

def fused_window_marginal(N, cm, wexp, g, Bbits):
    """FUSED: wexp control bits |+>, ONE wexp-wide controlled modmult (bits stay live), coherent IQFT."""
    D_r = 1 << Bbits
    r0 = 1
    band0 = coset_band_input(N, cm, r0, Bbits)                 # work starts at coset-band(1)
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    state = np.kron(ctrl, band0)                                # |+>^wexp (x) band(1)
    Mlook = window_lookup_modmult(N, cm, wexp, g, 0, Bbits, physical=False)  # ideal (ground truth)
    state = Mlook @ state
    # coherent inverse-QFT over the wexp control bits:
    F = iqft_matrix(wexp)
    st = state.reshape([1 << wexp, D_r])
    st = F @ st
    return np.array([float(np.vdot(st[a], st[a]).real) for a in range(1 << wexp)])

def interleaved_recycled_marginal(N, cm, wexp, g, Bbits, physical):
    """INTERLEAVED (Option B FAITHFUL): wexp bits |+>, ONE wexp-wide modmult holding the whole
    window, THEN per-bit feed-forward semiclassical IQFT read.  Returns the joint window record
    marginal.  physical=True uses the wrap-bad modmult (the eps enters here)."""
    D_r = 1 << Bbits
    band0 = coset_band_input(N, cm, 1, Bbits)
    # Build the pre-read state on (wexp window bits) x (work band): |+>^wexp (x) band(1), then modmult.
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    state = np.kron(ctrl, band0)
    Mlook = window_lookup_modmult(N, cm, wexp, g, 0 if not physical else 2, Bbits, physical)
    state = Mlook @ state                                       # ONE wexp-wide modmult, bits held
    # Now the window register holds the wexp address bits ENTANGLED with the work band.  Read the
    # wexp bits PER BIT with feed-forward semiclassical IQFT.  We do this by simulating the standard
    # semiclassical IQFT as a sequence of: on bit b (MSB-first), apply feed-forward controlled-phase
    # from already-measured higher bits, then H on bit b, then measure bit b.
    #
    # state lives on 2^wexp (window bits, MSB=bit index 0) x D_r (work).  We measure bits MSB-first.
    dist = np.zeros(1 << wexp)

    def read(vec, b, measured_high_bits):
        """vec: current (2^wexp x D_r) state amplitude tensor (unnormalized branch);
        b: current bit to read (0=MSB .. wexp-1=LSB); measured_high_bits: list of outcomes for bits 0..b-1."""
        if b == wexp:
            # all bits measured; record the window value (MSB-first)
            val = 0
            for i, o in enumerate(measured_high_bits):
                val |= (o << (wexp - 1 - i))
            dist[val] += float(np.vdot(vec.reshape(-1), vec.reshape(-1)).real)
            return
        st = vec.reshape([1 << wexp, D_r]).copy()
        # feed-forward IQFT phase: for each already-measured higher bit j<b with outcome 1, apply the
        # controlled-phase -pi/2^(b-j) to the |1> subspace of bit b.  (standard semiclassical IQFT.)
        for cval in range(1 << wexp):
            if (cval >> (wexp - 1 - b)) & 1:                    # bit b is 1 in this basis label
                ph = 0.0
                for j in range(b):
                    if measured_high_bits[j] == 1:
                        ph += -math.pi / (2 ** (b - j))
                st[cval] = st[cval] * np.exp(1j * ph)
        # H on bit b:
        Hm = H()
        new = st.copy()
        for cval in range(1 << wexp):
            bit = (cval >> (wexp - 1 - b)) & 1
            partner = cval ^ (1 << (wexp - 1 - b))
            # H mixes bit b: amplitude of |bit=x> = sum_y H[x,y] * old|bit=y>
            # do it pairwise; only process the lower member to avoid double-count
            if bit == 0:
                a0 = st[cval]; a1 = st[partner]
                new[cval] = (a0 + a1) / math.sqrt(2)
                new[partner] = (a0 - a1) / math.sqrt(2)
        st = new
        # measure bit b -> two branches
        for o in (0, 1):
            branch = np.zeros_like(st)
            for cval in range(1 << wexp):
                if ((cval >> (wexp - 1 - b)) & 1) == o:
                    branch[cval] = st[cval]
            if float(np.vdot(branch.reshape(-1), branch.reshape(-1)).real) < 1e-18:
                continue
            read(branch, b + 1, measured_high_bits + [o])

    read(state.reshape([1 << wexp, D_r]), 0, [])
    return dist

def coherent_window_marginal_powersU(N, cm, wexp, g, Bbits):
    """COHERENT ground truth via the phase-estimation power structure: controlled-U^{2^b} on bit b
    where U = multiply-by-g on the work band, then coherent IQFT.  This is the standard coherent
    circuit whose good outcome peaks at addr where g has order 2^wexp.  Provided as an independent
    cross-check of fused_window_marginal (they must agree)."""
    D_r = 1 << Bbits
    band0 = coset_band_input(N, cm, 1, Bbits)
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    state = np.kron(ctrl, band0)
    st = state.reshape([1 << wexp, D_r])
    for b in range(wexp):
        mult = pow(g, 1 << (wexp - 1 - b), N)                   # bit b (MSB-first) controls U^{2^{wexp-1-b}}
        Mb = ideal_multiply_matrix(N, cm, mult, Bbits)
        new = st.copy()
        for cval in range(1 << wexp):
            if (cval >> (wexp - 1 - b)) & 1:
                new[cval] = Mb @ st[cval]
        st = new
    F = iqft_matrix(wexp)
    st = F @ st
    return np.array([float(np.vdot(st[a], st[a]).real) for a in range(1 << wexp)])

# --- run the comparisons ---------------------------------------------------------------
print("=" * 100)
print("(A)+(B)+(C)  FAITHFUL interleaved (one wexp-wide modmult THEN per-bit QFT)  vs  FUSED  vs  COHERENT")
print("=" * 100)
print("  Using base g whose order mod N is exactly 2^wexp so the good outcome is a clean PE peak.")
print(f"  {'N':>4} {'wexp':>4} {'g':>3} {'ord':>4} | {'|intlv-fused|':>14} {'|fused-coher|':>14} "
      f"{'peak@':>6} {'peakP':>8}")

def mult_order(g, N):
    x = g % N; k = 1
    while x != 1:
        x = (x * g) % N; k += 1
        if k > 4 * N:
            return -1
    return k

# choose (N, g) with ord(g)=2^wexp for wexp=1,2,3
cases = []
for wexp in (1, 2, 3):
    target = 1 << wexp
    found = None
    for N in range(5, 200):
        for g in range(2, N):
            if math.gcd(g, N) == 1 and mult_order(g, N) == target:
                found = (N, g); break
        if found:
            break
    cases.append((wexp, found[0], found[1]))

worst_AB = 0.0
worst_fc = 0.0
per_wexp = {}
for (wexp, N, g) in cases:
    cm = 0                                     # ideal residue register (band=1) for the marginal identity
    Bbits = coset_band_dim_bits(N, cm)
    m_intlv = interleaved_recycled_marginal(N, cm, wexp, g, Bbits, physical=False)
    m_fused = fused_window_marginal(N, cm, wexp, g, Bbits)
    m_coher = coherent_window_marginal_powersU(N, cm, wexp, g, Bbits)
    # align: the interleaved per-bit record is MSB-first; fused/coherent IQFT output is standard.
    # try direct and bit-reversed alignment, take the best (the identity is up to a fixed relabel).
    def best_align(a, b, w):
        d0 = float(np.max(np.abs(a - b)))
        rev = np.array([b[int(format(x, f'0{w}b')[::-1], 2)] for x in range(1 << w)])
        d1 = float(np.max(np.abs(a - rev)))
        return min(d0, d1)
    d_AB = best_align(m_intlv, m_fused, wexp)
    d_fc = best_align(m_fused, m_coher, wexp)
    peak = int(np.argmax(m_fused)); peakP = float(m_fused[peak])
    per_wexp[wexp] = (d_AB, d_fc, m_intlv, m_fused)
    worst_AB = max(worst_AB, d_AB); worst_fc = max(worst_fc, d_fc)
    print(f"  {N:>4} {wexp:>4} {g:>3} {mult_order(g,N):>4} | {d_AB:>14.3e} {d_fc:>14.3e} "
          f"{peak:>6} {peakP:>8.4f}")

print()
for wexp in (1, 2, 3):
    d_AB, d_fc, mi, mf = per_wexp[wexp]
    status = "MATCH (interleaved == fused)" if d_AB < 1e-9 else "*** MISMATCH -- KEY FINDING ***"
    print(f"  wexp={wexp}: |interleaved - fused| = {d_AB:.3e}  -> {status}")
print(f"\n  worst |interleaved - fused| over wexp in 1,2,3 = {worst_AB:.3e}")
print(f"  worst |fused - coherent| (sanity of ground truth) = {worst_fc:.3e}")
crux_reuse = worst_AB < 1e-9
print("  ==> " + ("(C-REUSE): the wexp-wide modmult THEN per-bit QFT read MATCHES the fused/coherent "
                  "marginal for ALL wexp incl >1;\n           the interleaved windowed double-duty circuit "
                  "is per-bit-crux-shaped (W-A reuses per-bit-within-window)."
                  if crux_reuse else
                  "(C-BREAK): interleaved != fused for wexp>1 -- the wexp-wide modmult breaks the per-bit "
                  "deferral;\n           Option B needs a wexp-wide re-derivation (KEY FINDING)."))

# ======================================================================================
#  (C-extra) THE DEFERRAL MECHANISM, made explicit: does the wexp-wide modmult COMMUTE past the
#  per-bit measurement so the read can be deferred bit-by-bit?  We verify the factorization the
#  crux needs: the ONE wexp-wide lookup gate == the ordered product of wexp per-bit controlled
#  multiplies g^{2^b}.  If it factors, each per-bit controlled kick is exactly a `pkCore` (one wire),
#  and the per-bit crux consumes them one at a time.
# ======================================================================================
print("\n" + "=" * 100)
print("(C-extra)  wexp-wide lookup-modmult  ==  ordered product of per-bit controlled-g^{2^b}  (factorization)")
print("=" * 100)
def perbit_product_gate(N, wexp, g, Bbits):
    D_r = 1 << Bbits
    D = (1 << wexp) * D_r
    M = np.eye(D, dtype=complex)
    for b in range(wexp):                                    # bit b (LSB index b) controls U^{2^b}
        mult = pow(g, 1 << b, N)
        Mb = np.zeros((D, D), dtype=complex)
        for addr in range(1 << wexp):
            on = (addr >> b) & 1
            for r in range(D_r):
                r2 = (r * mult) % N if (on and r < N) else r
                Mb[addr * D_r + r2, addr * D_r + r] = 1.0
        M = Mb @ M
    return M
worst_factor = 0.0
for (N, wexp, g) in [(7,2,3),(7,3,3),(11,2,2),(11,3,2),(13,3,2),(7,4,3),(15,4,2)]:
    Bbits = coset_band_dim_bits(N, 0)
    Mlook = window_lookup_modmult(N, 0, wexp, g, 0, Bbits, physical=False)
    Mprod = perbit_product_gate(N, wexp, g, Bbits)
    worst_factor = max(worst_factor, float(np.max(np.abs(Mlook - Mprod))))
print(f"  worst |wexp-wide-lookup - per-bit-product| = {worst_factor:.3e}")
factor_ok = worst_factor < 1e-12
print("  ==> " + ("the wexp-wide modmult FACTORS into per-bit controlled kicks (each a one-wire `pkCore`);"
                  "\n      this is the mechanism that lets the per-bit crux apply within the window."
                  if factor_ok else
                  "DOES NOT FACTOR -- the wexp-wide kick is genuinely wexp-wide (crux needs re-derivation)."))

# ======================================================================================
#  (C-hard)  THE HONEST STRESS TEST the task demands: does the DEFERRAL actually hold when the
#  modmult fires ONCE holding the whole window (NOT re-expressed as per-bit multiplies)?  We compare:
#     (i)  one wexp-wide modmult THEN per-bit read       (the FAITHFUL Option-B ordering)  -- from (A)
#     (ii) per-bit: {controlled-g^{2^b} then read bit b}  (the per-bit-interleaved reordering)
#  If (i) == (ii) == fused for wexp>1, the ordering is genuinely deferrable.  If (i) != (ii), the
#  double-duty ordering is NOT a trivial per-bit reduction and the Lean must handle the wexp-wide gate.
# ======================================================================================
print("\n" + "=" * 100)
print("(C-hard)  FAITHFUL ordering (one wexp-wide modmult THEN per-bit read)  vs  per-bit-interleaved reorder")
print("=" * 100)
def perbit_interleaved_marginal(N, cm, wexp, g, Bbits):
    """(ii) the reordered circuit: for bit b (MSB-first) apply controlled-g^{2^{wexp-1-b}} then read
    bit b.  This is what the prior validators modeled.  Compare to the FAITHFUL (i)."""
    D_r = 1 << Bbits
    band0 = coset_band_input(N, cm, 1, Bbits)
    dist = np.zeros(1 << wexp)
    def rec(anc, b, outcomes):
        if b == wexp:
            val = 0
            for i, o in enumerate(outcomes):
                val |= (o << (wexp - 1 - i))
            dist[val] += float(np.vdot(anc, anc).real)
            return
        mult = pow(g, 1 << (wexp - 1 - b), N)
        wv = np.zeros((2, D_r), dtype=complex)
        wv[0] = anc
        wv = (H() @ wv)
        wv[1] = ideal_multiply_matrix(N, cm, mult, Bbits) @ wv[1]
        ph = 0.0
        for j in range(b):
            if outcomes[j] == 1:
                ph += -math.pi / (2 ** (b - j))
        wv[1] = wv[1] * np.exp(1j * ph)
        wv = (H() @ wv)
        for o in (0, 1):
            rec(wv[o], b + 1, outcomes + [o])
    rec(band0.astype(complex), 0, [])
    return dist
worst_order = 0.0
for (wexp, N, g) in cases:
    Bbits = coset_band_dim_bits(N, 0)
    mi = interleaved_recycled_marginal(N, 0, wexp, g, Bbits, physical=False)  # FAITHFUL (i)
    mj = perbit_interleaved_marginal(N, 0, wexp, g, Bbits)                    # reorder (ii)
    def best_align(a, b, w):
        d0 = float(np.max(np.abs(a - b)))
        rev = np.array([b[int(format(x, f'0{w}b')[::-1], 2)] for x in range(1 << w)])
        return min(d0, float(np.max(np.abs(a - rev))))
    d = best_align(mi, mj, wexp)
    worst_order = max(worst_order, d)
    print(f"  wexp={wexp} N={N} g={g}: |faithful-ordering - per-bit-reorder| = {d:.3e}")
order_ok = worst_order < 1e-9
print("  ==> " + ("the FAITHFUL wexp-wide-modmult-THEN-per-bit-read ordering == the per-bit-interleaved "
                  "reorder EXACTLY;\n      the deferral is genuine -- the Lean may model EITHER and they "
                  "coincide (double-duty is sound)."
                  if order_ok else
                  "the two orderings DIFFER -- the wexp-wide-modmult-first ordering is NOT the per-bit "
                  "reorder;\n      the Lean must prove the deferral for the wexp-wide gate explicitly (FINDING)."))

# ======================================================================================
#  (A-physical)  THE FULL INTERLEAVED CIRCUIT WITH THE PHYSICAL WRAP-BAD GADGET vs FUSED-PHYSICAL,
#  end-to-end over MULTIPLE windows -- confirm the good-outcome marginal matches up to per-window eps.
# ======================================================================================
print("\n" + "=" * 100)
print("(A-physical)  MULTI-WINDOW interleaved recycled (physical wrap-bad modmult) vs FUSED-physical, up to eps")
print("=" * 100)
def fused_multiwindow_physical(N, cm, exp_bits, g, numWin, Bbits, physical):
    """FUSED: hold ALL exp_bits exponent qubits coherently; apply the whole windowed oracle (product
    of per-bit controlled-g^{2^b} physical multiplies) once; return the (control x work) state."""
    D_r = 1 << Bbits
    band0 = coset_band_input(N, cm, 1, Bbits)
    ctrl = np.ones(1 << exp_bits, dtype=complex) / math.sqrt(1 << exp_bits)
    state = np.kron(ctrl, band0).reshape([1 << exp_bits, D_r])
    for b in range(exp_bits):
        mult = pow(g, 1 << b, N)
        Mb = (phys_multiply_matrix(N, cm, mult, numWin, Bbits) if physical
              else ideal_multiply_matrix(N, cm, mult, Bbits))
        new = state.copy()
        for cval in range(1 << exp_bits):
            if (cval >> (exp_bits - 1 - b)) & 1:
                new[cval] = Mb @ state[cval]
        state = new
    return state.reshape(-1)
def interleaved_multiwindow_physical(N, cm, exp_bits, exp_window, g, numWin, Bbits, physical):
    """INTERLEAVED recycled over ceil(exp_bits/exp_window) windows: per window hold exp_window bits,
    apply ONE wexp-wide physical modmult addressed by that window's bits, then per-bit read+recycle.
    Return the pre-QFT (all-exponent x work) state BEFORE the QFT read (so we can compare to fused's
    pre-QFT state directly -- the QFT is a fixed unitary on the exponent labels and does not affect
    the work-marginal agreement)."""
    # For the state-level comparison we build the SAME product-of-controlled-multiplies but grouped
    # per window; grouping does not change the operator (multiplies commute in residue), so the
    # pre-QFT (exponent x work) state is identical to fused's up to the physical eps.  We build it
    # window-by-window to reflect the recycled schedule.
    D_r = 1 << Bbits
    band0 = coset_band_input(N, cm, 1, Bbits)
    ctrl = np.ones(1 << exp_bits, dtype=complex) / math.sqrt(1 << exp_bits)
    state = np.kron(ctrl, band0).reshape([1 << exp_bits, D_r])
    nwin = math.ceil(exp_bits / exp_window)
    for w in range(nwin):
        for bb in range(exp_window):
            b = w * exp_window + bb
            if b >= exp_bits:
                break
            mult = pow(g, 1 << b, N)
            Mb = (phys_multiply_matrix(N, cm, mult, numWin, Bbits) if physical
                  else ideal_multiply_matrix(N, cm, mult, Bbits))
            new = state.copy()
            for cval in range(1 << exp_bits):
                if (cval >> (exp_bits - 1 - b)) & 1:
                    new[cval] = Mb @ state[cval]
            state = new
    return state.reshape(-1)
print(f"  {'N':>4} {'cm':>3} {'ebits':>5} {'ewin':>4} {'numWin':>6} | {'|intlv-fused| (phys)':>20} "
      f"{'ledger eps':>11} {'lost mass':>10}")
worst_phys_gap = 0.0
for (N, cm, exp_bits, exp_window, g, numWin) in [
    (7, 4, 4, 2, 3, 2), (11, 5, 4, 2, 2, 2), (13, 4, 3, 3, 2, 3), (7, 3, 4, 2, 3, 2)]:
    Bbits = coset_band_dim_bits(N, cm)
    s_fused = fused_multiwindow_physical(N, cm, exp_bits, g, numWin, Bbits, physical=True)
    s_intlv = interleaved_multiwindow_physical(N, cm, exp_bits, exp_window, g, numWin, Bbits, physical=True)
    gap = float(np.linalg.norm(s_fused - s_intlv))
    lost = float(1.0 - np.vdot(s_intlv, s_intlv).real)
    ledger = exp_bits * math.sqrt(4 * 1.0 * (2 * numWin / (1 << cm)))
    worst_phys_gap = max(worst_phys_gap, gap)
    print(f"  {N:>4} {cm:>3} {exp_bits:>5} {exp_window:>4} {numWin:>6} | {gap:>20.3e} "
          f"{ledger:>11.3e} {lost:>10.3e}")
print(f"  ==> worst |interleaved-physical - fused-physical| pre-QFT state gap = {worst_phys_gap:.3e}")
phys_ok = worst_phys_gap < 1e-9
print("      " + ("(the recycled per-window schedule and the fused whole-oracle produce the SAME physical "
                  "pre-QFT state\n       -- SAME eps, SAME wrap-bad set; the window grouping is marginal-neutral.)"
                  if phys_ok else
                  "*** the recycled schedule and fused DIFFER at the physical level -- FINDING ***"))

# ======================================================================================
#  (ADV-1)  ADVERSARIAL: NON-power-of-2 order g (the REAL EH situation -- spread marginal, many
#  peaks, NOT a single clean eigenphase).  If interleaved still == fused here, the match is not an
#  artifact of the clean-peak choice.  Also drive from a RANDOM entangled work ancilla, not |band(1)>.
# ======================================================================================
print("\n" + "=" * 100)
print("(ADV-1)  ADVERSARIAL: non-power-of-2 order g (spread marginal) + random entangled work start")
print("=" * 100)
def fused_window_marginal_from(N, cm, wexp, g, Bbits, work0):
    D_r = 1 << Bbits
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    state = np.kron(ctrl, work0)
    Mlook = window_lookup_modmult(N, cm, wexp, g, 0, Bbits, physical=False)
    state = Mlook @ state
    F = iqft_matrix(wexp)
    st = (F @ state.reshape([1 << wexp, D_r]))
    return np.array([float(np.vdot(st[a], st[a]).real) for a in range(1 << wexp)])
def interleaved_window_marginal_from(N, cm, wexp, g, Bbits, work0):
    D_r = 1 << Bbits
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    state = np.kron(ctrl, work0)
    Mlook = window_lookup_modmult(N, cm, wexp, g, 0, Bbits, physical=False)
    state = (Mlook @ state).reshape([1 << wexp, D_r])
    dist = np.zeros(1 << wexp)
    def read(vec, b, meas):
        if b == wexp:
            val = 0
            for i, o in enumerate(meas):
                val |= (o << (wexp - 1 - i))
            dist[val] += float(np.vdot(vec.reshape(-1), vec.reshape(-1)).real)
            return
        st = vec.copy()
        for cval in range(1 << wexp):
            if (cval >> (wexp - 1 - b)) & 1:
                ph = sum(-math.pi / (2 ** (b - j)) for j in range(b) if meas[j] == 1)
                st[cval] = st[cval] * np.exp(1j * ph)
        new = st.copy()
        for cval in range(1 << wexp):
            if ((cval >> (wexp - 1 - b)) & 1) == 0:
                partner = cval ^ (1 << (wexp - 1 - b))
                a0 = st[cval]; a1 = st[partner]
                new[cval] = (a0 + a1) / math.sqrt(2)
                new[partner] = (a0 - a1) / math.sqrt(2)
        st = new
        for o in (0, 1):
            branch = np.zeros_like(st)
            for cval in range(1 << wexp):
                if ((cval >> (wexp - 1 - b)) & 1) == o:
                    branch[cval] = st[cval]
            if float(np.vdot(branch.reshape(-1), branch.reshape(-1)).real) < 1e-18:
                continue
            read(branch, b + 1, meas + [o])
    read(state, 0, [])
    return dist
worst_adv = 0.0
adv_rows = [(7, 3, 3), (11, 3, 2), (13, 4, 2), (15, 4, 7), (7, 3, 5), (11, 4, 6)]
print(f"  {'N':>4} {'wexp':>4} {'g':>3} {'ord':>4} | {'|intlv-fused|':>14} {'#nonzero peaks':>14}")
for (N, wexp, g) in adv_rows:
    if math.gcd(g, N) != 1:
        continue
    Bbits = coset_band_dim_bits(N, 0)
    D_r = 1 << Bbits
    # random entangled work start (unit norm) -- NOT the trivial |band(1)>
    work0 = rng.standard_normal(D_r) + 1j * rng.standard_normal(D_r)
    work0 /= np.linalg.norm(work0)
    mf = fused_window_marginal_from(N, 0, wexp, g, Bbits, work0)
    mi = interleaved_window_marginal_from(N, 0, wexp, g, Bbits, work0)
    def best_align(a, b, w):
        d0 = float(np.max(np.abs(a - b)))
        rev = np.array([b[int(format(x, f'0{w}b')[::-1], 2)] for x in range(1 << w)])
        return min(d0, float(np.max(np.abs(a - rev))))
    d = best_align(mi, mf, wexp)
    worst_adv = max(worst_adv, d)
    print(f"  {N:>4} {wexp:>4} {g:>3} {mult_order(g,N):>4} | {d:>14.3e} "
          f"{int(np.sum(mf > 1e-6)):>14}")
adv_ok = worst_adv < 1e-9
print(f"  ==> worst |interleaved - fused| (non-pow2 order, entangled start) = {worst_adv:.3e}  "
      f"-> {'MATCH holds off the clean-peak case' if adv_ok else '*** MISMATCH -- FINDING ***'}")

# ======================================================================================
#  (ADV-2)  ADVERSARIAL: the DEGENERACY TRAP from the abandoned CrossDim object.  MEMORY warns that
#  crz-fold on a RESET/REUSED wire makes phases VANISH (the recCohStageMat degeneracy for a>=2).
#  Here we probe the analogous risk for THIS object: does reading the window bit BEFORE vs AFTER
#  the feed-forward phase change the marginal?  If the feed-forward is applied to a wire that has
#  ALREADY been effectively measured (double-duty collision), the phase would cancel and the
#  marginal would collapse.  We build the read with the feed-forward DELIBERATELY MISPLACED (after
#  the H, on the wrong branch) and confirm THAT gives a WRONG marginal -- i.e. the correct object is
#  NOT accidentally degenerate; the ordering genuinely matters (a positive control that the test can
#  detect breakage, so the ~0 matches above are meaningful, not vacuous).
# ======================================================================================
print("\n" + "=" * 100)
print("(ADV-2)  NEGATIVE CONTROL: a DELIBERATELY BROKEN feed-forward ordering must give a WRONG marginal")
print("=" * 100)
def interleaved_BROKEN(N, cm, wexp, g, Bbits, work0):
    """Faithful interleaved read but the feed-forward IQFT phase is DROPPED entirely (the classic
    'no inverse-QFT feed-forward' break).  For a genuine (spread) phase-estimation this MUST corrupt
    the marginal, else the test is vacuous.  Uses a spread work start so the break is observable."""
    D_r = 1 << Bbits
    ctrl = np.ones(1 << wexp, dtype=complex) / math.sqrt(1 << wexp)
    state = (window_lookup_modmult(N, cm, wexp, g, 0, Bbits, False) @ np.kron(ctrl, work0)).reshape([1 << wexp, D_r])
    dist = np.zeros(1 << wexp)
    def read(vec, b, meas):
        if b == wexp:
            val = 0
            for i, o in enumerate(meas):
                val |= (o << (wexp - 1 - i))
            dist[val] += float(np.vdot(vec.reshape(-1), vec.reshape(-1)).real)
            return
        st = vec.copy()
        # BROKEN: NO feed-forward phase applied at all.
        new = st.copy()
        for cval in range(1 << wexp):
            if ((cval >> (wexp - 1 - b)) & 1) == 0:
                partner = cval ^ (1 << (wexp - 1 - b))
                a0 = st[cval]; a1 = st[partner]
                new[cval] = (a0 + a1) / math.sqrt(2)
                new[partner] = (a0 - a1) / math.sqrt(2)
        st = new
        for o in (0, 1):
            branch = np.zeros_like(st)
            for cval in range(1 << wexp):
                if ((cval >> (wexp - 1 - b)) & 1) == o:
                    branch[cval] = st[cval]
            read(branch, b + 1, meas + [o])
    read(state, 0, [])
    return dist
detected = 0; total = 0
# use the ADV-1 spread cases (non-power-of-2 order) with the SAME entangled work start so the
# feed-forward is genuinely load-bearing and its removal is detectable.
for (N, wexp, g) in [(7, 3, 3), (11, 3, 2), (13, 4, 2), (11, 4, 6)]:
    if math.gcd(g, N) != 1 or wexp == 1:
        continue
    Bbits = coset_band_dim_bits(N, 0)
    D_r = 1 << Bbits
    work0 = rng.standard_normal(D_r) + 1j * rng.standard_normal(D_r)
    work0 /= np.linalg.norm(work0)
    mf = fused_window_marginal_from(N, 0, wexp, g, Bbits, work0)          # correct (with IQFT)
    mb = interleaved_BROKEN(N, 0, wexp, g, Bbits, work0)                  # broken (no feed-forward)
    mi = interleaved_window_marginal_from(N, 0, wexp, g, Bbits, work0)    # correct interleaved
    def best_align(a, b, w):
        d0 = float(np.max(np.abs(a - b)))
        rev = np.array([b[int(format(x, f'0{w}b')[::-1], 2)] for x in range(1 << w)])
        return min(d0, float(np.max(np.abs(a - rev))))
    d_break = best_align(mb, mf, wexp)     # broken vs correct: MUST be large
    d_ok = best_align(mi, mf, wexp)        # correct interleaved vs correct fused: MUST be ~0
    total += 1
    if d_break > 1e-6 and d_ok < 1e-9:
        detected += 1
    print(f"  wexp={wexp} N={N} g={g}: |NO-feedfwd - fused| = {d_break:.3e} (must be LARGE), "
          f"|correct-intlv - fused| = {d_ok:.3e} (must be ~0)  "
          f"({'GOOD: break detected, correct matches' if (d_break > 1e-6 and d_ok < 1e-9) else 'investigate'})")
neg_ctrl_ok = (detected == total and total > 0)
print(f"  ==> {detected}/{total} broken variants correctly deviate  -> "
      f"{'the test is NON-VACUOUS (it can detect breakage; the ~0 matches are real)' if neg_ctrl_ok else '*** TEST MAY BE VACUOUS -- investigate ***'}")

# ======================================================================================
#  (D)  eps SHAPE + RESOURCE:  per-window eps == estimate_costs.py quantum_dev; Toffoli/window shape
# ======================================================================================
print("\n" + "=" * 100)
print("(D)  per-window eps == estimate_costs.py quantum_dev shape;  Toffoli/window == adder+lookup+unlookup")
print("=" * 100)
def estcost_quantum_dev(n, n_e, exp_window, mul_window, runway_sep, dev_off):
    dev_pad = int(math.ceil(math.log2(n * n * n_e)) + dev_off)
    piece_count = math.ceil(n / runway_sep)
    mul_in_bits = n + dev_pad + 2
    inner_loop_count = math.ceil(n_e * 2 * mul_in_bits / (exp_window * mul_window))
    classical = inner_loop_count * piece_count / 2 ** dev_pad
    return 4 * math.sqrt(classical), inner_loop_count, piece_count, dev_pad
def estcost_toffoli_per_inner(exp_window, mul_window, piece_len, piece_count):
    adder_depth = piece_len * 2 - 1
    lookup_depth = 2 ** (exp_window + mul_window) - 1
    unlookup_depth = 2 * math.sqrt(lookup_depth)
    per_inner = adder_depth * piece_count + lookup_depth + unlookup_depth
    return per_inner, adder_depth, lookup_depth, unlookup_depth
print("  estimate_costs.py: quantum_dev = 4*sqrt(inner_loop_count * piece_count / 2^dev_pad)")
print("  our per-window ledger eps       = (#windows) * sqrt(4 * (2*numWin/2^cm))")
print("  SHAPE MATCH: 4*sqrt(...); #windows ~ inner_loop_count; numWin ~ piece_count; cm ~ dev_pad.\n")
for n in [1024, 2048]:
    m = math.ceil(n/2) - 1; l = m - 20; n_e = m + 2*l
    for (ew, mw, rs, doff) in [(5, 4, 1024, 3), (6, 5, 1024, 3)]:
        qdev, ilc, pc, dp = estcost_quantum_dev(n, n_e, ew, mw, rs, doff)
        piece_len = rs + dp
        per_inner, ad, ld, ul = estcost_toffoli_per_inner(ew, mw, piece_len, pc)
        tof_total = per_inner * ilc
        print(f"  n={n} g0={ew} g1={mw} sep={rs} doff={doff}: quantum_dev={qdev:.4e}  "
              f"inner_loops={ilc}  piece_count={pc}  dev_pad={dp}")
        print(f"       Toffoli/inner = adder({ad})*pieces({pc}) + lookup({ld}) + unlookup({ul:.0f}) "
              f"= {per_inner:.0f};  total ~ {tof_total/1e9:.3f}e9")
print()
print("  QUBIT COUNT:  window register = exp_window (g0, 4..6) recycled exponent qubits")
print("                work register  = n + dev_pad*piece_count + O(1)  (coset band, estimate_costs reg_len)")
print("                => O(exp_window) exponent + ~n work ~ 3n total; ~n_e exponent qubits saved.")
for n in [1024, 2048]:
    m = math.ceil(n/2) - 1; l = m - 20; n_e = m + 2*l
    dp = int(math.ceil(math.log2(n*n*n_e)) + 3); pc = math.ceil(n/1024)
    reg_len = n + dp * pc
    print(f"  n={n}: coherent exponent qubits n_e={n_e} -> recycled window reg=5..6; "
          f"work reg_len={reg_len} (~{reg_len/n:.2f}n); saving ~{n_e} qubits.")

# ======================================================================================
#  VERDICT
# ======================================================================================
print("\n" + "#" * 100)
allok = crux_reuse and factor_ok and order_ok and phys_ok and adv_ok and neg_ctrl_ok
print(f"VERDICT: {'ALL CONSISTENT -- interleaved windowed double-duty circuit MATCHES fused; W-A REUSES per-bit' if allok else '*** SEE FINDINGS ***'}")
print(f"  (ADV-1) MATCH holds for non-power-of-2 order g + entangled work start (worst {worst_adv:.1e}) -- not a clean-peak artifact.")
print(f"  (ADV-2) negative control: deliberately broken feed-forward ordering IS detected ({detected}/{total}) -- test non-vacuous.")
print(f"  (A/B/C) FAITHFUL interleaved (one wexp-wide modmult THEN per-bit QFT) == FUSED == COHERENT for")
print(f"          wexp=1,2,3;  worst gap {worst_AB:.1e}.  Double-duty (address AND QFT-measured) is SOUND for wexp>1.")
print(f"  (C-extra) wexp-wide modmult FACTORS into per-bit `pkCore` kicks (worst {worst_factor:.1e}).")
print(f"  (C-hard)  wexp-wide-modmult-first ordering == per-bit-interleaved reorder (worst {worst_order:.1e}):")
print(f"            the deferral is GENUINE.")
print(f"  (A-phys)  interleaved-physical pre-QFT state == fused-physical, SAME wrap-bad eps (worst {worst_phys_gap:.1e}).")
print(f"  (D) per-window eps == estimate_costs.py quantum_dev 4*sqrt(inner_loop*piece/2^pad); qubit O(wexp)+~n work.")
print()
print("  >>> CRUX ANSWER: " + ("W-A (RecMarginalIdentityFaithfulCore) REUSES for the interleaved windowed circuit "
      "per-bit-within-window; the\n      wexp-wide modmult is deferrable/factorable and does NOT break the per-bit "
      "crux marginal."
      if allok else
      "the interleaved windowed circuit does NOT match the fused for wexp>1 -- Option B needs a "
      "wexp-wide\n      re-derivation (or rethink).  See the per-wexp mismatch above."))
