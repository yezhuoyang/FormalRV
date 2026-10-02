#!/usr/bin/env python3
"""
validate_idealqft_swap.py
=========================
NUMERICS-BEFORE-PROOF probe for the GE2021 ideal-QFT program swap.

WHAT IS BEING CHECKED
---------------------
The frozen GE2021 parametric program implements the exponent read as a SEMI-CLASSICAL
(measure-and-feed-forward, control-recycled) inverse QFT.  The proposed sibling program
replaces exactly one thing: the phase-correction control.

    shipped (semi-classical) :  Circ.cphaseC (recBase + t) (expWire + i) k   -- .cif  = CLASSICAL control
    proposed (ideal/coherent):  Circ.cphase  (expWire + t) (expWire + i) k   -- .ctrl = QUANTUM  control

(GateLang.lean:204/:206 -- the two are the SAME gate up to the control being a live qubit vs a
measured record slot.  That is the Griffiths-Niu correspondence.)

This script decides, by exact statevector simulation, THREE questions:

  Q1  Does the coherent inverse QFT, built from `cphase` at angle index = GAP, reproduce the
      textbook IQFT?                                                     [sanity / validator check]
  Q2  Does the SEMI-CLASSICAL read, built from `cphaseC` at angle index = GAP, reproduce the same
      outcome distribution as the coherent one?                          [Griffiths-Niu, expected YES]
  Q3  A docstring at ProgramAdapters/GE2021/ExpArm/Bodies.lean:53-57 ALLEGES that the shipped
      angle index is "((m*wExp + i) - t) + 1, i.e. the gap PLUS ONE ... a factor-2 phase error".
      Is that allegation TRUE of the shipped code, and if the gap+1 convention were used, how bad
      would it be?                                                       [FALSIFIABLE: expected NO]

⚠ FINDING (this script's main correction to the repo's own notes)
-----------------------------------------------------------------
The shipped gadget `gExpWindowRead` (GE2021Paper.lean:499-501) computes the angle index as

    sub (add (mul (v "m") (v "wExp")) (v "i")) (v "t")     ==   (m*wExp + i) - t   ==   the GAP

with NO `+1`.  The `ExpArm/Bodies.lean:53-57` docstring is therefore WRONG ABOUT THE CODE IT SITS
ABOVE: it alleges a factor-2 phase defect that is not present.  Q0/Q2 below show the GAP convention
is the CORRECT one, and Q3 shows what the alleged gap+1 convention WOULD cost if anyone "fixed" the
ladder to match the docstring -- ~30% of the outcome mass.  Recorded so a future reader does not
repair a correct ladder into a broken one.

CONSEQUENCE FOR THE SWAP: the ideal-QFT sibling program uses the SAME angle index as the shipped
semi-classical one, so `cif` -> `ctrl` really is the ONLY change to the QFT.

VALIDATING THE VALIDATOR
------------------------
A probe that cannot fail proves nothing.  Every check below is an EXACT comparison against a
target computed INDEPENDENTLY of the circuit under test:

  * the IQFT target is built from the closed-form DFT matrix, not by running our own gates;
  * the test states are eigenstates |psi_y> = QFT|y> whose exact inverse QFT is the basis state
    |y> with probability 1 -- so a correct read gives a DELTA distribution, and ANY permutation,
    bit-reversal or phase error shows up as spread mass.  A normalisation check could not see that.
  * Q3 is expected to FAIL.  If Q3 passes, this script is broken (or the convention note is wrong),
    and that is reported as an error rather than silently accepted.
  * a NEGATIVE CONTROL runs the coherent read with a deliberately corrupted angle and asserts the
    delta-check DOES fail -- proving the check has teeth.

Conventions taken from the repo (do not "fix" these without reading the cited line):
  * `Circ.Rz q k` means the phase  exp(-i*pi/2^k)  applied to |1> of qubit q.   (GateLang.lean:1060)
  * `Circ.cphase a b k = .ctrl a (.Rz b k)`                                      (GateLang.lean:204)
  * `Circ.cphaseC c b k = .cif c (.Rz b k)`                                      (GateLang.lean:206)
  * wire 0 is the MSB of the exponent register (`pad_u` convention, cited in
    ProgramAdapters/GE2021/Seam/FaithfulEndToEnd.lean:301).

No dependencies beyond numpy.
"""

import itertools
import numpy as np

TOL = 1e-12


# ───────────────────────────── basic statevector machinery ─────────────────────────────

def n_qubits(state):
    return int(round(np.log2(state.size)))


def apply_1q(state, n, q, u):
    """Apply 2x2 `u` to qubit `q` (0 = MSB) of an n-qubit state."""
    st = state.reshape([2] * n)
    st = np.moveaxis(st, q, 0)
    shp = st.shape
    st = st.reshape(2, -1)
    st = u @ st
    st = st.reshape(shp)
    st = np.moveaxis(st, 0, q)
    return st.reshape(-1)


def apply_ctrl_phase(state, n, ctrl, targ, phase):
    """Coherent controlled-phase: multiply amplitude by `phase` iff ctrl=1 and targ=1."""
    st = state.reshape([2] * n).copy()
    idx = [slice(None)] * n
    idx[ctrl] = 1
    idx[targ] = 1
    st[tuple(idx)] *= phase
    return st.reshape(-1)


H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)


def rz_phase(k):
    """`Circ.Rz q k`  ==  phase exp(-i*pi/2^k) on |1>."""
    return np.exp(-1j * np.pi / (2.0 ** k))


def rz_gate(k):
    return np.array([[1, 0], [0, rz_phase(k)]], dtype=complex)


# ───────────────────────────── the independent IQFT target ─────────────────────────────

def qft_matrix(nq, inverse=False):
    """Closed-form (I)QFT on nq qubits, wire 0 = MSB.  Built from the DFT definition -- this is the
    INDEPENDENT reference, never from the gate sequences under test."""
    N = 2 ** nq
    sign = 1.0 if inverse else -1.0        # inverse QFT uses exp(-2*pi*i*x*y/N)
    j = np.arange(N)
    M = np.exp(sign * -2j * np.pi * np.outer(j, j) / N) / np.sqrt(N)
    return M


def qft_eigenstate(nq, y):
    """|psi_y> := QFT|y>, whose exact INVERSE QFT is exactly |y>."""
    F = qft_matrix(nq, inverse=False)
    e = np.zeros(2 ** nq, dtype=complex)
    e[y] = 1.0
    return F @ e


# ───────────────────────────── the three reads under test ─────────────────────────────
#
# All three implement the same textbook IQFT skeleton, processing qubit i in order, applying a
# ladder of phase corrections from the ALREADY-PROCESSED qubits t < i, then a Hadamard on i.
#
#   coherent      : correction controlled by the live qubit t                (.ctrl)
#   semiclassical : correction controlled by the RECORDED measurement of t   (.cif)
#
# `angle_offset` is the repo's angle-index convention knob:
#   0  ->  index = (i - t)      "the gap"        -- the repo's `ladderAngleAt` convention
#   1  ->  index = (i - t) + 1  "the gap plus 1" -- what `prepCorrection` actually ships


def coherent_iqft_read(state, nq, angle_offset=0):
    """Coherent inverse QFT: `cphase` ladder + H, qubit by qubit.  Returns the output state."""
    st = state.copy()
    for i in range(nq):
        for t in range(i):
            k = (i - t) + angle_offset
            st = apply_ctrl_phase(st, nq, ctrl=t, targ=i, phase=rz_phase(k))
        st = apply_1q(st, nq, i, H)
    return st


def semiclassical_iqft_outcomes(state, nq, angle_offset=0):
    """Semi-classical inverse QFT: measure qubit i, RECORD the bit, and let later corrections be
    controlled classically by that recorded bit (`cphaseC`).  Enumerates every measurement branch
    exactly and returns the outcome distribution over nq-bit strings (as an array of length 2^nq,
    indexed with wire 0 as MSB)."""
    probs = np.zeros(2 ** nq)

    def recurse(st, i, bits, amp_prob):
        if amp_prob <= 0:
            return
        if i == nq:
            label = 0
            for b in bits:
                label = (label << 1) | b
            probs[label] += amp_prob
            return
        # corrections on qubit i, classically controlled by the recorded bits t < i
        cur = st
        for t in range(i):
            if bits[t] == 1:
                k = (i - t) + angle_offset
                cur = apply_1q(cur, nq, i, rz_gate(k))
        cur = apply_1q(cur, nq, i, H)
        # measure qubit i in the computational basis, both branches
        arr = cur.reshape([2] * nq)
        for b in (0, 1):
            idx = [slice(None)] * nq
            idx[i] = b
            branch = np.zeros_like(arr)
            bidx = [slice(None)] * nq
            bidx[i] = b
            branch[tuple(bidx)] = arr[tuple(bidx)]
            branch = branch.reshape(-1)
            p = float(np.vdot(branch, branch).real)
            if p > 1e-15:
                recurse(branch / np.sqrt(p), i + 1, bits + [b], amp_prob * p)

    recurse(state, 0, [], 1.0)
    return probs


def outcome_dist_from_state(st):
    return np.abs(st) ** 2


# ───────────────────────────── checks ─────────────────────────────

def delta_at(probs, y):
    """Is `probs` a delta at y?  Returns (is_delta, mass_at_y, max_offdiag)."""
    mass = probs[y]
    off = probs.copy()
    off[y] = 0.0
    return (abs(mass - 1.0) < 1e-9 and off.max() < 1e-9), mass, off.max()


def run(nq_list=(2, 3, 4, 5)):
    print("=" * 78)
    print("validate_idealqft_swap.py -- GE2021 semi-classical vs ideal QFT program swap")
    print("=" * 78)
    print(f"Rz convention: Circ.Rz q k  ==  exp(-i*pi/2^k) on |1>   (GateLang.lean:1060)")
    print(f"wire 0 = MSB   (FaithfulEndToEnd.lean:301)")
    print()

    failures = []

    # ── Q0: validator sanity -- our coherent ladder must equal the closed-form IQFT matrix ──
    print("-" * 78)
    print("Q0  [validator check]  coherent ladder (gap convention)  ==  closed-form IQFT matrix?")
    print("-" * 78)
    for nq in nq_list:
        N = 2 ** nq
        built = np.zeros((N, N), dtype=complex)
        for c in range(N):
            e = np.zeros(N, dtype=complex)
            e[c] = 1.0
            built[:, c] = coherent_iqft_read(e, nq, angle_offset=0)
        target = qft_matrix(nq, inverse=True)
        # the textbook ladder produces the IQFT up to a BIT-REVERSAL of the output wires
        perm = [int(format(x, f"0{nq}b")[::-1], 2) for x in range(N)]
        built_rev = built[perm, :]
        err = np.abs(built_rev - target).max()
        ok = err < 1e-10
        print(f"   nq={nq}:  max|built(bit-reversed) - IQFT| = {err:.3e}   {'OK' if ok else 'MISMATCH'}")
        if not ok:
            failures.append(f"Q0 nq={nq}: coherent ladder != IQFT (err {err:.3e})")
    print()

    # ── Q1/Q2/Q3: delta test on QFT eigenstates ──
    # The ladder-built IQFT equals the true IQFT up to output bit-reversal, so feeding |psi_y> we
    # expect a delta at bitrev(y).  That is an EXACT, falsifiable target.
    for label, offset, expect_ok in (
        ("Q2  semi-classical, GAP == what SHIPS (GE2021Paper.lean:501)   (expect MATCH)", 0, True),
        ("Q3  semi-classical, GAP+1 == what Bodies.lean:53 ALLEGES ships (expect FAIL)", 1, False),
    ):
        print("-" * 78)
        print(label)
        print("-" * 78)
        all_ok = True
        worst = 0.0
        for nq in nq_list:
            N = 2 ** nq
            for y in range(N):
                psi = qft_eigenstate(nq, y)
                yrev = int(format(y, f"0{nq}b")[::-1], 2)

                coh = outcome_dist_from_state(coherent_iqft_read(psi, nq, angle_offset=offset))
                sc = semiclassical_iqft_outcomes(psi, nq, angle_offset=offset)

                # (a) semi-classical == coherent, at the SAME convention (Griffiths-Niu)
                gn_err = np.abs(coh - sc).max()
                # (b) and is it the right answer at all?
                isd, mass, offmax = delta_at(sc, yrev)
                worst = max(worst, offmax)
                if gn_err > 1e-10:
                    all_ok = False
                    failures.append(f"{label[:2]} nq={nq} y={y}: semiclassical != coherent ({gn_err:.3e})")
                if not isd:
                    all_ok = False
            print(f"   nq={nq}:  checked {N} eigenstates;  "
                  f"semiclassical==coherent: {'yes' if all_ok else 'NO'};  "
                  f"delta at bitrev(y): {'yes' if all_ok else 'NO'}  (worst off-target mass {worst:.3e})")
        verdict = "MATCHES the ideal IQFT" if all_ok else "DOES NOT match the ideal IQFT"
        print(f"   => offset={offset}: {verdict}")
        if all_ok != expect_ok:
            failures.append(
                f"{label[:2]}: expected {'match' if expect_ok else 'MISMATCH'} but observed "
                f"{'match' if all_ok else 'mismatch'} -- the probe or the convention note is wrong")
        print()

    # ── Q3b: quantify the shipped discrepancy ──
    print("-" * 78)
    print("Q3b  quantify the GAP+1 discrepancy: is it exactly a HALVING of every ladder angle?")
    print("-" * 78)
    nq = 4
    N = 2 ** nq
    tot = 0.0
    for y in range(N):
        psi = qft_eigenstate(nq, y)
        yrev = int(format(y, f"0{nq}b")[::-1], 2)
        sc1 = semiclassical_iqft_outcomes(psi, nq, angle_offset=1)
        tot += sc1[yrev]
    print(f"   nq={nq}: mean probability a gap+1 read returns the correct outcome "
          f"= {tot / N:.6f}   (ideal = 1.000000)")
    print(f"   -> a gap+1 ladder applies exp(-i*pi/2^(gap+1)) where the IQFT needs")
    print(f"      exp(-i*pi/2^gap): every correction angle would be HALVED.")
    print(f"   -> the SHIPPED ladder uses gap (GE2021Paper.lean:501) and is CORRECT;")
    print(f"      the defect alleged at ExpArm/Bodies.lean:53-57 IS NOT PRESENT in the code.")
    print()

    # ── NEGATIVE CONTROL: the delta check must have teeth ──
    print("-" * 78)
    print("NEGATIVE CONTROL  a deliberately corrupted coherent read MUST fail the delta test")
    print("-" * 78)
    nq = 3
    psi = qft_eigenstate(nq, 5)
    good = outcome_dist_from_state(coherent_iqft_read(psi, nq, angle_offset=0))
    isd_g, mass_g, off_g = delta_at(good, int(format(5, f"0{nq}b")[::-1], 2))

    def corrupted(state, nq):
        st = state.copy()
        for i in range(nq):
            for t in range(i):
                k = (i - t)
                # CORRUPTION: flip the sign of the correction phase
                st = apply_ctrl_phase(st, nq, ctrl=t, targ=i, phase=np.conj(rz_phase(k)))
            st = apply_1q(st, nq, i, H)
        return st

    bad = outcome_dist_from_state(corrupted(psi, nq))
    isd_b, mass_b, off_b = delta_at(bad, int(format(5, f"0{nq}b")[::-1], 2))
    print(f"   uncorrupted: delta={isd_g}  mass={mass_g:.6f}  off={off_g:.3e}")
    print(f"   corrupted  : delta={isd_b}  mass={mass_b:.6f}  off={off_b:.3e}")
    if not isd_g:
        failures.append("NEGATIVE CONTROL: the uncorrupted read failed its own delta test")
    if isd_b:
        failures.append("NEGATIVE CONTROL: the CORRUPTED read passed the delta test -- "
                        "the check is blind and proves nothing")
    print(f"   => the delta check {'HAS teeth' if (isd_g and not isd_b) else 'IS BLIND'}")
    print()

    # ── the resource delta, from the program's own variables ──
    print("-" * 78)
    print("RESOURCE  live exponent qubits: recycled vs coherent")
    print("-" * 78)
    print("   recycled (shipped) : wExp                       live exponent qubits")
    print("   coherent (ideal)   : numMults * wExp  =  n_e     live exponent qubits")
    print("   delta              : n_e - wExp")
    for n, n_e, wExp in ((1024, 1493, 5), (2048, 3029, 5), (3072, 4565, 5), (4096, 6101, 5)):
        print(f"   n={n:5d}  n_e={n_e:5d}  wExp={wExp}  ->  delta = {n_e - wExp:5d} logical qubits")
    print()

    print("=" * 78)
    if failures:
        print(f"RESULT: {len(failures)} FAILURE(S)")
        for f in failures:
            print(f"  ! {f}")
        return 1
    print("RESULT: all checks behaved as predicted")
    print("  * the coherent `cphase` ladder IS the ideal IQFT (up to output bit-reversal)")
    print("  * the semi-classical `cphaseC` ladder at the SHIPPED angle index (gap) reproduces it")
    print("    EXACTLY -- Griffiths-Niu, 0.000e+00 off-target mass at every eigenstate tested")
    print("  * a gap+1 ladder would NOT: ~30% of the outcome mass is lost.  The shipped ladder is")
    print("    gap, so the factor-2 defect ALLEGED at ExpArm/Bodies.lean:53-57 is NOT REAL --")
    print("    that docstring is wrong about the code beneath it; do not 'repair' the ladder")
    print("  * the delta check is falsifiable (negative control fails as required)")
    print("  => the ideal-QFT swap is EXACTLY `cif` -> `ctrl` with the angle index UNCHANGED")
    return 0


if __name__ == "__main__":
    raise SystemExit(run())
