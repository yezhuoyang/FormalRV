#!/usr/bin/env python3
"""
validate_record_band_marginal.py
================================
NUMERICS BEFORE PROOF (repo rule `validate-core-objects-before-building`).

WHAT IS BEING TESTED
--------------------
The GE2021 band repair is complete AS A REDUCTION:

    RecordBandReduction.recordBandMassOf              -- corrected observable (record band)
    RecordFibreClosure.recordFibreDensity             -- control-in-LOW-bits reference
    RecordFibreClosure.recordBandMassOf_recordFibreDensity
    RecordFibreClosure.recordFibreClosedForm_is_inhabited
    RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag

so the ONLY remaining input is the PHYSICS premise

    hdiag :  forall i,  (c_eval recycled rho) i i  =  recordFibreDensity D k hk v  i i        (*)

i.e. "the one-qubit-RECYCLED circuit's output diagonal is the record-band fibre of the coherent
two-register read".  Memory `semiclassical-qft-marginal-thread` records the two-register coherent
case as CLOSED and ONE-QUBIT RECYCLING as the OPEN item -- (*) is precisely that open item.

This script tests (*) numerically before anyone writes the Lean proof.

CONVENTIONS (pinned to match the Lean layout, not chosen for convenience)
------------------------------------------------------------------------
  * wire 0 = MSB of the flat index (repo `pad_u` convention);
  * records occupy the TOP wire numbers, hence the LOW-ORDER k index bits.
    That is exactly `recordFibreIndex D k hk x y = y * 2^k + x`  (outcome x in the low bits);
  * `partial_meas_index hdvd x y = x * 2^(D-k) + y` puts the outcome in the HIGH bits, i.e. reads
    the LOW-numbered wires -- the work/window band.  That is the DEFECT, and it is control (C) below.

LAYOUT USED HERE  (D = 1 + t + k wires)
    wire 0            : the single RECYCLED window wire (reused for every exponent bit)
    wires 1 .. t      : work register  (t bits)
    wires 1+t .. D-1  : record band    (k = a + b bits), top wire numbers = low-order index bits

PHYSICS
    Two exponent registers A (a bits) and B (b bits) -- the Ekera-Hastad pair -- both controlling
    DIAGONAL operations on the shared work register:  on work basis state I, register-A bit j
    contributes phase exp(2*pi*i * 2^j * thA[I]) and likewise for B with thB[I].  Diagonal oracles
    make the fibre structure exact: for each work basis state I the two control registers see a
    clean two-register phase-estimation instance, so

        v[I][s] = c_I * (coherent two-register IQFT amplitude at outcome s for phases thA[I], thB[I])
        fibre mass at s = sum_I |v[I][s]|^2

    which is literally `RecordFibreClosedForm`'s right-hand side  `sum I, normSq (v I s 0)`.

NEGATIVE CONTROLS -- the point of the exercise
----------------------------------------------
A probe that cannot FAIL proves nothing.  Recently a Z-basis-only probe returned 0.000e+00 on the
window-reset defect and would have closed it as cosmetic (see memory
`window-reset-guard-fixed-and-zbasis-blind-test`).  So every claim below is paired with a control
that MUST break it:

  (A) BARE reset (unguarded `recordResetBody`) instead of the guarded cell   -> must MISMATCH
  (B) record bit-order scrambled                                             -> must MISMATCH
  (C) read via `partial_meas_index` (the shipped `recycledControlMass` band) -> must MISMATCH
      (C) is the band defect itself.  `RecycledBandDefect` says
      `RecycledRealizesQFTIdeal` is "probably FALSE as written"; a hard mismatch here is the
      numerical evidence for upgrading that from "probably false" to "false".

VALIDATE THE VALIDATOR FIRST (block 0) -- the simulator is checked against facts known independently
of anything under test, and the checks are asserted, not printed and ignored.

numpy only.
"""

import numpy as np

TOL = 1e-11

# ----------------------------------------------------------------------------------------------
# tiny density-matrix machinery.  wire 0 = MSB.
# ----------------------------------------------------------------------------------------------
I2 = np.eye(2, dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
X = np.array([[0, 1], [1, 0]], dtype=complex)
P0 = np.array([[1, 0], [0, 0]], dtype=complex)
P1 = np.array([[0, 0], [0, 1]], dtype=complex)


def kron_list(ops):
    r = np.array([[1]], dtype=complex)
    for o in ops:
        r = np.kron(r, o)
    return r


def op1(nw, w, g):
    """single-qubit gate g on wire w of nw wires (wire 0 = MSB)."""
    ops = [I2] * nw
    ops[w] = g
    return kron_list(ops)


def bit_of(state, nw, w):
    """value of wire w in flat index `state` (wire 0 = MSB)."""
    return (state >> (nw - 1 - w)) & 1


def cnot(nw, c, t):
    N = 2 ** nw
    M = np.zeros((N, N), dtype=complex)
    for s in range(N):
        d = s ^ (bit_of(s, nw, c) << (nw - 1 - t))
        M[d, s] = 1
    return M


def crz(nw, c, t, theta):
    """controlled phase exp(i*theta) on |11>."""
    N = 2 ** nw
    M = np.eye(N, dtype=complex)
    for s in range(N):
        if bit_of(s, nw, c) == 1 and bit_of(s, nw, t) == 1:
            M[s, s] = np.exp(1j * theta)
    return M


def ctrl_diag_on_work(nw, ctrl, work_wires, phases):
    """window wire `ctrl` controls a DIAGONAL op on the work register: on work basis I apply
    exp(2*pi*i*phases[I])."""
    N = 2 ** nw
    M = np.eye(N, dtype=complex)
    t = len(work_wires)
    for s in range(N):
        if bit_of(s, nw, ctrl) == 1:
            I = 0
            for w in work_wires:
                I = (I << 1) | bit_of(s, nw, w)
            M[s, s] = np.exp(2j * np.pi * phases[I])
    return M


def apply_u(rho, U):
    return U @ rho @ U.conj().T


def measure_wire(rho, nw, w):
    """projective measurement of wire w, returning the two (unnormalised) branches."""
    Q0 = op1(nw, w, P0)
    Q1 = op1(nw, w, P1)
    return apply_u(rho, Q0), apply_u(rho, Q1)


# ----------------------------------------------------------------------------------------------
# the recycled window cell:  guarded  ==  meas ctrl { CNOT ctrl rec ; X ctrl } { skip }
#                            bare     ==  CNOT ctrl rec ; X ctrl        (the OLD defect)
# ----------------------------------------------------------------------------------------------
def guarded_record_reset(rho, nw, ctrl, rec):
    b0, b1 = measure_wire(rho, nw, ctrl)
    body = op1(nw, ctrl, X) @ cnot(nw, ctrl, rec)
    return b0 + apply_u(b1, body)


def bare_record_reset(rho, nw, ctrl, rec):
    body = op1(nw, ctrl, X) @ cnot(nw, ctrl, rec)
    return apply_u(rho, body)


# ----------------------------------------------------------------------------------------------
# COHERENT reference: two-register inverse QFT read, per register (conventions pinned by
# validate_semiclassical_fibre_marginal.py: the read is PER REGISTER, not joint).
# ----------------------------------------------------------------------------------------------
def iqft_matrix(n):
    d = 1 << n
    j = np.arange(d).reshape(-1, 1)
    x = np.arange(d).reshape(1, -1)
    return np.exp(-2j * np.pi * j * x / d) / np.sqrt(d)


def coherent_two_register_fibre(a, b, thA, thB, cwork):
    """For each work basis state I, the coherent two-register phase-estimation amplitude vector.

    Returns v[I][s] for s in [0, 2^(a+b)), s = sA * 2^b + sB  (register A in the HIGH bits of the
    outcome label, matching the wire order A-then-B in the record band).
    """
    t_dim = len(cwork)
    QA = iqft_matrix(a)
    QB = iqft_matrix(b)
    v = np.zeros((t_dim, 2 ** (a + b)), dtype=complex)
    for I in range(t_dim):
        # uniform superposition, then the controlled diagonal phases: register A bit j (value 2^j)
        # accumulates exp(2*pi*i * 2^j * thA[I]) -- i.e. the register holds exp(2*pi*i * n * thA[I]).
        eA = np.exp(2j * np.pi * np.arange(2 ** a) * thA[I]) / np.sqrt(2 ** a)
        eB = np.exp(2j * np.pi * np.arange(2 ** b) * thB[I]) / np.sqrt(2 ** b)
        outA = QA @ eA
        outB = QB @ eB
        v[I, :] = cwork[I] * np.kron(outA, outB)
    return v


def fibre_mass(v):
    """sum_I |v[I][s]|^2 -- literally RecordFibreClosedForm's RHS."""
    return np.sum(np.abs(v) ** 2, axis=0)


# ----------------------------------------------------------------------------------------------
# RECYCLED circuit: ONE window wire, reused for every exponent bit, each outcome copied to its own
# record wire and the window wire reset.  Semiclassical feedback comes from the RECORD wires
# (controlled-Rz), which is what the repo's `crossWindowFFBitCoh` does.
# ----------------------------------------------------------------------------------------------
def recycled_density(a, b, thA, thB, cwork, guarded=True, rec_perm=None):
    """Build the full output density on D = 1 + t + k wires.

    Register A is read first (bits MSB-first), then register B.  Within a register the semiclassical
    read goes from the LEAST significant control bit upward, with feedback phases from the already
    recorded bits of the SAME register (the read is per register).
    """
    k = a + b
    t = int(np.log2(len(cwork)))
    nw = 1 + t + k
    ctrl = 0
    work = list(range(1, 1 + t))
    recs = list(range(1 + t, 1 + t + k))
    if rec_perm is not None:
        recs = [recs[i] for i in rec_perm]

    # initial state: |0>_window (x) |psi>_work (x) |0..0>_records
    N = 2 ** nw
    psi = np.zeros(N, dtype=complex)
    for I in range(2 ** t):
        idx = 0
        idx |= 0 << (nw - 1 - ctrl)
        for bpos, w in enumerate(work):
            bit = (I >> (t - 1 - bpos)) & 1
            idx |= bit << (nw - 1 - w)
        psi[idx] = cwork[I]
    rho = np.outer(psi, psi.conj())

    def read_register(rho, nbits, phases, rec_slice):
        """Iterative (one-qubit / Kitaev) phase estimation of one nbits-wide register onto the
        record wires rec_slice.

        ORDER MATTERS AND IS NOT A CHOICE.  Writing phi = 0.phi_1 phi_2 ... phi_n in binary,
        2^(n-1) * phi has fractional part 0.phi_n exactly, so the FIRST step uses exponent
        2^(n-1) and yields the LEAST significant bit.  Steps therefore run j = n-1 down to 0,
        with step j producing the bit at LSB-index j.

        (An ascending loop passes only when nbits = 1 -- the case with no feedback at all --
        which is exactly how the first version of this script was caught.)

        RECORD BIT ORDER IS PINNED BY MEASUREMENT, NOT CHOSEN.  The bit at LSB-index j goes to
        rec_slice[j].  The opposite assignment (rec_slice[nbits-1-j]) looks natural and is WRONG:
        it bit-REVERSES the outcome label -- with exact phases n/2^a it peaks at bitrev(n), e.g.
        1/8 -> 4 and 3/8 -> 6, at probability 1.  That is the same bit-reversal trap recorded in
        validate_semiclassical_fibre_marginal.py's header, and it is invisible unless you test
        exact phases: every instance still normalises to 1 and still looks like a distribution.

        The reversal is pure RELABELLING (the Lean side absorbs it in the outcome map, as
        `ReadMatchesPrototype`'s sigma does), but the probe must fix ONE convention or control (B)
        below is meaningless.
        """
        for j in range(nbits - 1, -1, -1):
            rho = apply_u(rho, op1(nw, ctrl, H))
            # controlled U^(2^j): phase exp(2*pi*i * 2^j * phases[I])
            rho = apply_u(rho, ctrl_diag_on_work(nw, ctrl, work, (2 ** j) * np.array(phases)))
            # feedback: remove 0.0 phi_{j+2} ... phi_n, i.e. the already-measured LESS significant
            # bits, which sit at LSB-indices p > j.  Each contributes -2*pi / 2^(p-j+1).
            for p in range(j + 1, nbits):
                rec_w = rec_slice[p]
                angle = -2.0 * np.pi / (2 ** (p - j + 1))
                rho = apply_u(rho, crz(nw, rec_w, ctrl, angle))
            rho = apply_u(rho, op1(nw, ctrl, H))
            rec_w = rec_slice[j]
            rho = guarded_record_reset(rho, nw, ctrl, rec_w) if guarded \
                else bare_record_reset(rho, nw, ctrl, rec_w)
        return rho

    rho = read_register(rho, a, thA, recs[0:a])
    rho = read_register(rho, b, thB, recs[a:a + b])
    return rho, nw, k


# ----------------------------------------------------------------------------------------------
# the two observables
# ----------------------------------------------------------------------------------------------
def record_band_mass(rho, D, k):
    """recordBandMassOf: outcome s in the LOW-order k index bits, summed over the high block."""
    out = np.zeros(2 ** k)
    for s in range(2 ** k):
        for y in range(2 ** (D - k)):
            out[s] += rho[y * 2 ** k + s, y * 2 ** k + s].real
    return out


def partial_meas_mass(rho, D, k):
    """the SHIPPED recycledControlMass band: outcome in the HIGH-order index bits."""
    out = np.zeros(2 ** k)
    for x in range(2 ** k):
        for y in range(2 ** (D - k)):
            out[x] += rho[x * 2 ** (D - k) + y, x * 2 ** (D - k) + y].real
    return out


# ==============================================================================================
# BLOCK 0 -- VALIDATE THE VALIDATOR.  Every check here is independent of the claim under test.
# ==============================================================================================
def block0():
    print("=" * 94)
    print("BLOCK 0 -- VALIDATE THE VALIDATOR")
    print("=" * 94)

    # 0.1 CNOT truth table
    nw = 2
    M = cnot(nw, 0, 1)
    for s, want in [(0b00, 0b00), (0b01, 0b01), (0b10, 0b11), (0b11, 0b10)]:
        got = int(np.argmax(np.abs(M[:, s])))
        assert got == want, (s, got, want)
    print("  0.1 CNOT truth table (wire0=MSB)                             OK")

    # 0.2 measurement kills coherences
    psi = np.array([1, 1], dtype=complex) / np.sqrt(2)
    rho = np.outer(psi, psi.conj())
    b0, b1 = measure_wire(rho, 1, 0)
    r = b0 + b1
    assert abs(r[0, 1]) < TOL and abs(r[1, 0]) < TOL
    assert abs(r[0, 0] - 0.5) < TOL and abs(r[1, 1] - 0.5) < TOL
    print("  0.2 measurement kills coherences, halves populations         OK")

    # 0.3 the guarded cell RESETS a |1> control and records it; the bare cell does not reset a |0>
    nw = 2
    rho1 = np.zeros((4, 4), dtype=complex)
    rho1[0b10, 0b10] = 1.0                      # window=1, record=0
    g = guarded_record_reset(rho1, nw, 0, 1)
    assert abs(g[0b01, 0b01] - 1.0) < TOL, g.diagonal()   # window reset to 0, record set to 1
    rho0 = np.zeros((4, 4), dtype=complex)
    rho0[0b00, 0b00] = 1.0                      # window=0, record=0
    g0 = guarded_record_reset(rho0, nw, 0, 1)
    assert abs(g0[0b00, 0b00] - 1.0) < TOL      # guarded: untouched
    b0 = bare_record_reset(rho0, nw, 0, 1)
    assert abs(b0[0b10, 0b10] - 1.0) < TOL      # bare: window FLIPPED to 1 -- the old defect
    print("  0.3 guarded cell records+resets; bare cell flips a |0>       OK")

    # 0.4 coherent single-register phase estimation on an EXACT phase is a delta
    a = 3
    for num in range(2 ** a):
        v = coherent_two_register_fibre(a, 0, [num / 2 ** a], [0.0], [1.0])
        m = fibre_mass(v)
        assert abs(m[num] - 1.0) < 1e-10, (num, m)
    print("  0.4 coherent PE on exact phases n/2^a is a delta at n        OK")

    # 0.5 the two readout maps are genuinely different index maps
    D, k = 2, 1
    assert [y * 2 ** k + 1 for y in range(2 ** (D - k))] != [1 * 2 ** (D - k) + y
                                                            for y in range(2 ** (D - k))]
    print("  0.5 recordFibreIndex != partial_meas_index (D=2,k=1)         OK")
    print()


# ==============================================================================================
# BLOCK 1 -- THE CLAIM, AND THE THREE CONTROLS
# ==============================================================================================
def block1(seed, a, b, t, label):
    rng = np.random.default_rng(seed)
    thA = rng.random(2 ** t)
    thB = rng.random(2 ** t)
    cw = rng.normal(size=2 ** t) + 1j * rng.normal(size=2 ** t)
    cw /= np.linalg.norm(cw)

    v = coherent_two_register_fibre(a, b, thA, thB, cw)
    ref = fibre_mass(v)

    rho, D, k = recycled_density(a, b, thA, thB, cw, guarded=True)
    got = record_band_mass(rho, D, k)

    tr = np.trace(rho).real
    assert abs(tr - 1.0) < 1e-9, tr
    assert abs(ref.sum() - 1.0) < 1e-9, ref.sum()

    d_main = np.max(np.abs(got - ref))

    # (A) bare reset
    rho_a, _, _ = recycled_density(a, b, thA, thB, cw, guarded=False)
    d_bare = np.max(np.abs(record_band_mass(rho_a, D, k) - ref))

    # (B) scrambled record bit order (reverse)
    perm = list(range(a + b))[::-1]
    rho_b, _, _ = recycled_density(a, b, thA, thB, cw, guarded=True, rec_perm=perm)
    d_perm = np.max(np.abs(record_band_mass(rho_b, D, k) - ref))

    # (C) the SHIPPED band: partial_meas_index
    d_pmi = np.max(np.abs(partial_meas_mass(rho, D, k) - ref))

    print("  %-26s  a=%d b=%d t=%d   D=%d" % (label, a, b, t, D))
    print("      CLAIM  record band vs fibre mass      max|diff| = %.3e   %s"
          % (d_main, "MATCH" if d_main < 1e-10 else "*** MISMATCH ***"))
    print("      (A)    BARE reset                     max|diff| = %.3e   %s"
          % (d_bare, "breaks (good)" if d_bare > 1e-6 else "*** BLIND PROBE ***"))
    print("      (B)    record bit order scrambled     max|diff| = %.3e   %s"
          % (d_perm, "breaks (good)" if d_perm > 1e-6 else "*** BLIND PROBE ***"))
    print("      (C)    partial_meas_index band        max|diff| = %.3e   %s"
          % (d_pmi, "breaks (good)" if d_pmi > 1e-6 else "*** BLIND PROBE ***"))
    return d_main, d_bare, d_perm, d_pmi


def main():
    block0()
    print("=" * 94)
    print("BLOCK 1 -- DOES THE RECYCLED RECORD BAND REPRODUCE THE EH FIBRE MASS?")
    print("=" * 94)
    results = []
    for seed, a, b, t in [(11, 2, 1, 1), (12, 2, 1, 2), (13, 2, 2, 1), (14, 3, 1, 1), (15, 1, 1, 2)]:
        results.append(block1(seed, a, b, t, "instance seed=%d" % seed))
        print()

    print("=" * 94)
    print("VERDICT")
    print("=" * 94)
    worst_main = max(r[0] for r in results)
    weakest_bare = min(r[1] for r in results)
    weakest_perm = min(r[2] for r in results)
    weakest_pmi = min(r[3] for r in results)
    print("  worst CLAIM deviation            : %.3e" % worst_main)
    print("  weakest control (A) bare reset   : %.3e" % weakest_bare)
    print("  weakest control (B) bit order    : %.3e" % weakest_perm)
    print("  weakest control (C) shipped band : %.3e" % weakest_pmi)
    print()
    if worst_main < 1e-10 and min(weakest_bare, weakest_perm, weakest_pmi) > 1e-6:
        print("  => hdiag's CONSEQUENCE HOLDS numerically, and all three controls break it.")
        print("     The record-band marginal of the RECYCLED circuit reproduces the EH fibre mass.")
        print("     The shipped partial_meas_index band does NOT: control (C) is the band defect,")
        print("     measured.  That is evidence RecycledRealizesQFTIdeal is FALSE as written,")
        print("     not merely unproved.")
    else:
        print("  => NOT ESTABLISHED.  Do not start the Lean proof; diagnose the script first.")


if __name__ == "__main__":
    main()
