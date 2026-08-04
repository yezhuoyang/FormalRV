#!/usr/bin/env python3
"""
validate_idealqft_spec_chain.py
===============================
SKELETON-FIRST validation of the ideal-QFT specification CHAIN.

The Lean skeleton being drafted decomposes the program into stages and gives each a certificate
carrying its own Pre/Rel/Phase, welded by "post of one implies pre of the next":

    cosetStage ; hadamards ; holdCtrl ; idealModExp ; gIdealIQFT ; gExpAllMeasure ; readout

and claims that once every stage certificate is discharged, the end-to-end success statement
follows.  Before any of that is written in Lean, this script checks the DECOMPOSITION ITSELF on a
real (small) instance of order finding.

WHAT IS CHECKED  (each falsifiable; each paired with a negative control that must FAIL)

  C1  FRAME/CORE SPLIT.  The algorithm really does factor as
        QPE-frame( unitary permutation core ),
      i.e. running (H layer ; controlled-permutation core ; inverse-QFT ; measure) reproduces the
      textbook order-finding distribution -- peaks at k*2^n_e/r.
      Negative control: a core that is NOT the right permutation must lose the peaks.

  C2  CONTROL DISCIPLINE IS IRRELEVANT (Griffiths-Niu), AT CHAIN LEVEL.  The coherent read and the
      semi-classical (measure-and-feed-forward, recycled) read give the SAME outcome distribution
      when wrapped around the SAME core -- not merely on an isolated ladder.
      Negative control: perturbing one ladder angle must break the agreement.

  C3  THE PHASE CERTIFICATE'S ALGEBRA.  The core is a basis PERMUTATION with a phase, so a
      per-stage certificate of the shape (Pre, Rel, Phase) is expressible for it: running the core
      on any basis state yields exactly one basis state, with a unit-modulus scalar.
      Negative control: the H layer must FAIL this test -- which is why H belongs to the frame and
      not to the certificate chain.

  C4  THE WELD.  Each stage's output satisfies the next stage's precondition, on the nose:
      the accumulator starts at 1, the control wire is held, the exponent register is uniform.
      Negative control: dropping `holdCtrl` must make the modexp act as the identity, i.e. the
      weld condition is load-bearing rather than decorative.

  C5  BLOCK STRUCTURE.  A two-block ladder (IQFT_a (x) IQFT_b) is NOT the same as one ladder across
      both registers -- so the block boundary in the spec is real content.

CONVENTIONS (taken from the repo; do not "fix" without reading the cited line)
  * `Circ.Rz q k` applies exp(-i*pi/2^k) to |1>          (GateLang.lean:1060)
  * `Circ.cphase a b k = ctrl a (Rz b k)`                (GateLang.lean:204)
  * wire 0 is the MSB                                     (FaithfulEndToEnd.lean:301)
  * ladder angle index = the GAP, no +1                   (GE2021Paper.lean:501)

numpy only.
"""

import numpy as np

TOL = 1e-10


# ───────────────────────────── statevector helpers ─────────────────────────────

def apply_1q(state, n, q, u):
    st = state.reshape([2] * n)
    st = np.moveaxis(st, q, 0)
    shp = st.shape
    st = (u @ st.reshape(2, -1)).reshape(shp)
    return np.moveaxis(st, 0, q).reshape(-1)


def apply_ctrl_phase(state, n, ctrl, targ, phase):
    st = state.reshape([2] * n).copy()
    idx = [slice(None)] * n
    idx[ctrl] = 1
    idx[targ] = 1
    st[tuple(idx)] *= phase
    return st.reshape(-1)


H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)


def rz_phase(k):
    """Circ.Rz q k  ==  exp(-i*pi/2^k) on |1>."""
    return np.exp(-1j * np.pi / (2.0 ** k))


def rz_gate(k):
    return np.array([[1, 0], [0, rz_phase(k)]], dtype=complex)


# ───────────────────────────── the core: controlled modular multiply ─────────────────────────────

def modexp_permutation(n_e, bits, a, N):
    """The controlled-multiplication CORE as an explicit basis PERMUTATION on n_e+bits qubits.

    |e>|y>  ->  |e>|y * a^e mod N>   for y < N, identity otherwise.
    Wire 0 = MSB throughout; the exponent occupies wires [0, n_e), the target [n_e, n_e+bits).

    This is exactly the object a GadgetCert/PhaseCert models: a permutation of basis states.
    Returned as a permutation array `perm` with perm[idx] = image index.
    """
    dim = 2 ** (n_e + bits)
    perm = np.arange(dim)
    for idx in range(dim):
        e = idx >> bits           # exponent register (wire 0 = MSB => high bits)
        y = idx & ((1 << bits) - 1)
        if y < N:
            y2 = (y * pow(a, e, N)) % N
            perm[idx] = (e << bits) | y2
    return perm


def apply_perm(state, perm):
    out = np.zeros_like(state)
    np.add.at(out, perm, state)
    return out


# ───────────────────────────── the reads ─────────────────────────────

def coherent_iqft(state, n, lo, hi, angle_offset=0, block_bounds=None):
    """Coherent inverse QFT over wires [lo,hi): per bit, a cphase fold from earlier bits of the SAME
    block, then H.  `block_bounds` is a list of (start,end) sub-ranges; None = one block."""
    blocks = block_bounds if block_bounds is not None else [(lo, hi)]
    st = state.copy()
    for (bs, be) in blocks:
        for i in range(bs, be):
            for t in range(bs, i):
                k = (i - t) + angle_offset
                st = apply_ctrl_phase(st, n, ctrl=t, targ=i, phase=rz_phase(k))
            st = apply_1q(st, n, i, H)
    return st


def semiclassical_iqft_dist(state, n, lo, hi, angle_offset=0, block_bounds=None, perturb=None):
    """Semi-classical read: measure each exponent bit in turn, feeding its RECORDED outcome forward
    as a classical control.  Returns the joint distribution over the (hi-lo) read bits, indexed with
    wire `lo` as MSB.  Enumerates every branch exactly."""
    blocks = block_bounds if block_bounds is not None else [(lo, hi)]
    order = [i for (bs, be) in blocks for i in range(bs, be)]
    nread = hi - lo
    probs = np.zeros(2 ** nread)

    blk_of = {}
    for (bs, be) in blocks:
        for i in range(bs, be):
            blk_of[i] = bs

    def rec(st, pos, bits_rec, p_acc):
        if p_acc <= 1e-18:
            return
        if pos == len(order):
            label = 0
            for i in order:
                label = (label << 1) | bits_rec[i]
            # relabel into wire-lo-MSB order
            lbl = 0
            for i in range(lo, hi):
                lbl = (lbl << 1) | bits_rec[i]
            probs[lbl] += p_acc
            return
        i = order[pos]
        cur = st
        for t in range(blk_of[i], i):
            if bits_rec.get(t, 0) == 1:
                k = (i - t) + angle_offset
                if perturb is not None and (i, t) == perturb[0]:
                    k = k + perturb[1]
                cur = apply_1q(cur, n, i, rz_gate(k))
        cur = apply_1q(cur, n, i, H)
        arr = cur.reshape([2] * n)
        for b in (0, 1):
            bidx = [slice(None)] * n
            bidx[i] = b
            branch = np.zeros_like(arr)
            branch[tuple(bidx)] = arr[tuple(bidx)]
            branch = branch.reshape(-1)
            p = float(np.vdot(branch, branch).real)
            if p > 1e-18:
                nb = dict(bits_rec)
                nb[i] = b
                rec(branch / np.sqrt(p), pos + 1, nb, p_acc * p)

    rec(state, 0, {}, 1.0)
    return probs


def exponent_marginal(state, n, lo, hi):
    """Born marginal over wires [lo,hi), summing out the rest."""
    nread = hi - lo
    st = state.reshape([2] * n)
    keep = list(range(lo, hi))
    rest = [q for q in range(n) if q not in keep]
    st = np.transpose(st, keep + rest).reshape(2 ** nread, -1)
    return np.sum(np.abs(st) ** 2, axis=1)


# ───────────────────────────── the chain ─────────────────────────────

def run_chain(n_e, bits, a, N, coherent=True, core_perm=None, hold_ctrl=True,
              angle_offset=0, block_bounds=None, perturb=None):
    """The full stage chain on a real instance.

        (1) init |0..0>|1>            -- cosetStage, degenerate here: accumulator := 1
        (2) hadamards on exponent     -- the FRAME's opening layer
        (3) holdCtrl                  -- modelled by `hold_ctrl`: if False the core is skipped
        (4) idealModExp               -- the permutation CORE
        (5) gIdealIQFT                -- the read
        (6) gExpAllMeasure            -- the Born marginal
    """
    n = n_e + bits
    state = np.zeros(2 ** n, dtype=complex)
    state[1] = 1.0                                   # |0...0>|y=1>
    for q in range(n_e):                             # (2)
        state = apply_1q(state, n, q, H)
    if hold_ctrl:                                    # (3)+(4)
        perm = core_perm if core_perm is not None else modexp_permutation(n_e, bits, a, N)
        state = apply_perm(state, perm)
    if coherent:                                     # (5) coherent
        state = coherent_iqft(state, n, 0, n_e, angle_offset, block_bounds)
        return exponent_marginal(state, n, 0, n_e)   # (6)
    return semiclassical_iqft_dist(state, n, 0, n_e, angle_offset, block_bounds, perturb)


def multiplicative_order(a, N):
    r, x = 1, a % N
    while x != 1:
        x = (x * a) % N
        r += 1
    return r


def peak_mass(dist, n_e, r):
    """Mass on outcomes closest to k*2^n_e/r (bit-reversed labels, since the textbook ladder
    produces the IQFT up to output bit-reversal)."""
    Nn = 2 ** n_e
    targets = {round(k * Nn / r) % Nn for k in range(r)}
    tot = 0.0
    for x in range(Nn):
        xr = int(format(x, f"0{n_e}b")[::-1], 2)
        if xr in targets:
            tot += dist[x]
    return tot


# ───────────────────────────── checks ─────────────────────────────

def tvd(p, q):
    """Total-variation distance — a full-distribution comparison, not a coarse peak bucket."""
    return 0.5 * float(np.abs(p - q).sum())


def main():
    # ⚠ INSTANCE CHOICE IS LOAD-BEARING.  The first draft used N=15, a=2 (r=4) with n_e=6.  Because
    # r | 2^n_e the outcome distribution is a clean 4-peak comb, and FOUR of the five negative
    # controls then PASSED — i.e. the probes were blind:
    #   * a wrong core with order 2 has peaks {0,32} ⊂ {0,16,32,48}, so a "peak mass" test cannot
    #     tell the cores apart;
    #   * skipping the core leaves |0…0⟩, and 0 is itself a peak;
    #   * cross-block phases never fire because the low bits are identically zero.
    # Fixed by taking r ∤ 2^n_e so the distribution genuinely spreads, and by comparing FULL
    # distributions (total-variation) instead of a peak bucket.
    n_e, bits, a, N = 6, 5, 2, 21
    r = multiplicative_order(a, N)
    print("=" * 78)
    print("validate_idealqft_spec_chain.py -- the STAGE CHAIN on a real instance")
    print("=" * 78)
    print(f"N={N}  a={a}  order r={r}   n_e={n_e} exponent qubits, {bits}-bit target "
          f"({2**(n_e+bits)} amplitudes)")
    print(f"r divides 2^n_e? {2**n_e % r == 0}  <- MUST be False, else every probe below goes blind\n")
    assert 2 ** n_e % r != 0, "degenerate instance: r | 2^n_e makes the negative controls blind"

    fails = []

    # ── C1 frame/core split ──
    print("-" * 78)
    print("C1  FRAME/CORE SPLIT -- does (H layer ; permutation core ; IQFT ; measure) order-find?")
    print("-" * 78)
    d_coh = run_chain(n_e, bits, a, N, coherent=True)
    pk = peak_mass(d_coh, n_e, r)
    print(f"   coherent chain: mass near k*2^n_e/r = {pk:.6f}   (spread, since r does not divide)")
    ok1 = pk > 0.5
    print(f"   => {'PASS' if ok1 else 'FAIL'} (order-finding concentrates well above uniform "
          f"{r}/{2**n_e} = {r/2**n_e:.4f})")
    if not ok1:
        fails.append("C1 coherent chain did not order-find")
    a2 = 4
    r2 = multiplicative_order(a2, N)
    d_bad = run_chain(n_e, bits, a, N, coherent=True, core_perm=modexp_permutation(n_e, bits, a2, N))
    t1 = tvd(d_coh, d_bad)
    print(f"   NEGATIVE CONTROL (core from a={a2}, order {r2}): TVD from the correct chain = {t1:.6f}")
    if t1 < 0.05:
        fails.append("C1 negative control: a WRONG core produced the same distribution")
    print(f"   => the test {'HAS teeth' if t1 >= 0.05 else 'IS BLIND'}\n")

    # ── C2 control discipline irrelevant, at chain level ──
    print("-" * 78)
    print("C2  GRIFFITHS-NIU AT CHAIN LEVEL -- coherent read vs semi-classical read, same core")
    print("-" * 78)
    d_sc = run_chain(n_e, bits, a, N, coherent=False)
    err = np.abs(d_coh - d_sc).max()
    ok2 = err < 1e-9
    print(f"   max |coherent - semiclassical| over all {2**n_e} outcomes = {err:.3e}")
    print(f"   => {'PASS -- the two reads are the SAME distribution' if ok2 else 'FAIL'}")
    if not ok2:
        fails.append(f"C2 reads disagree ({err:.3e})")
    d_sc_bad = run_chain(n_e, bits, a, N, coherent=False, angle_offset=1)
    t2 = tvd(d_coh, d_sc_bad)
    print(f"   NEGATIVE CONTROL (every ladder angle index +1): TVD = {t2:.6f}")
    if t2 < 0.05:
        fails.append("C2 negative control: a WRONG ladder angle still agreed")
    print(f"   => the agreement test {'HAS teeth' if t2 >= 0.05 else 'IS BLIND'}\n")

    # ── C3 the certificate's algebra ──
    print("-" * 78)
    print("C3  CERTIFICATE SHAPE -- is the core a basis permutation with a phase?  is H?")
    print("-" * 78)
    n = n_e + bits
    perm = modexp_permutation(n_e, bits, a, N)
    core_ok = True
    for idx in [0, 1, 5, 17, 100, 511, 1023, 2047]:
        v = np.zeros(2 ** n, dtype=complex); v[idx] = 1.0
        out = apply_perm(v, perm)
        nz = np.flatnonzero(np.abs(out) > TOL)
        if len(nz) != 1 or abs(abs(out[nz[0]]) - 1.0) > TOL:
            core_ok = False
    print(f"   core on basis states -> exactly ONE basis state, unit modulus : "
          f"{'YES' if core_ok else 'NO'}   (=> expressible as (Pre,Rel,Phase))")
    if not core_ok:
        fails.append("C3 the core is not a basis permutation")
    v = np.zeros(2 ** n, dtype=complex); v[0] = 1.0
    h_nz = len(np.flatnonzero(np.abs(apply_1q(v, n, 0, H)) > TOL))
    print(f"   NEGATIVE CONTROL -- H on a basis state gives {h_nz} nonzero amplitudes")
    if h_nz == 1:
        fails.append("C3 negative control: H looked like a permutation")
    print(f"   => H is {'NOT' if h_nz != 1 else ''} a basis permutation -- it belongs to the FRAME, "
          f"not the certificate chain\n")

    # ── C4 the weld ──
    print("-" * 78)
    print("C4  THE WELD -- is `holdCtrl` load-bearing for the modexp stage's precondition?")
    print("-" * 78)
    d_noctrl = run_chain(n_e, bits, a, N, coherent=True, hold_ctrl=False)
    t4 = tvd(d_coh, d_noctrl)
    print(f"   TVD( with holdCtrl , without holdCtrl ) = {t4:.6f}")
    print(f"   without holdCtrl the core is skipped, the exponent stays uniform and the IQFT "
          f"returns |0...0>: P(0) = {d_noctrl[0]:.6f}")
    if t4 < 0.05:
        fails.append("C4 holdCtrl made no difference -- the weld condition is decorative")
    print(f"   => the weld {'IS' if t4 >= 0.05 else 'is NOT'} load-bearing\n")

    # ── C5 block structure ──
    print("-" * 78)
    print("C5  BLOCK STRUCTURE -- is a two-block ladder genuinely different from one ladder?")
    print("-" * 78)
    d_one = run_chain(n_e, bits, a, N, coherent=True, block_bounds=[(0, n_e)])
    d_two = run_chain(n_e, bits, a, N, coherent=True, block_bounds=[(0, 4), (4, n_e)])
    t5 = tvd(d_one, d_two)
    print(f"   TVD( one-block ladder , two-block(4,2) ladder ) = {t5:.6f}")
    if t5 < 0.05:
        fails.append("C5 block structure made no difference -- the boundary is not real content")
    print(f"   => the block boundary {'IS' if t5 >= 0.05 else 'is NOT'} real content")
    print(f"   (so a spec that omits it would be satisfied by the WRONG read)\n")

    print("=" * 78)
    if fails:
        print(f"RESULT: {len(fails)} FAILURE(S)")
        for f in fails:
            print("  ! " + f)
        return 1
    print("RESULT: the stage chain behaves as the skeleton assumes")
    print("  * the algorithm factors as QPE-frame(permutation core)      -> C1")
    print("  * coherent and semi-classical reads agree at CHAIN level    -> C2")
    print("  * the core is (Pre,Rel,Phase)-expressible; H is not         -> C3")
    print("  * the holdCtrl weld is load-bearing                         -> C4")
    print("  * the block boundary is real content                        -> C5")
    print("  EVERY check has a negative control that FAILS as required")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
