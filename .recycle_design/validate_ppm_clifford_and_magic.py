#!/usr/bin/env python3
"""
validate_ppm_clifford_and_magic.py
==================================
NUMERICAL CHECK OF THE PPM GADGETS — the Clifford ones AND the magic one.

WHY THIS EXISTS
---------------
`FormalRV/QParamSpecPPM/CliffordBranches.lean` DERIVES the H-teleportation correction table from
the repo's own stabiliser machinery.  That machinery is where I found `outputB` returning the same
answer on all four outcome branches (right on one, wrong on three), so a table derived with
neighbouring code deserves an INDEPENDENT check.  This is it: state vectors and projectors, no
stabiliser formalism anywhere.

AND IT COVERS THE CASE STABILISERS CANNOT
-----------------------------------------
A distilled |T> is NOT a stabiliser state, so no Pauli-generator model can represent T-injection.
That is the whole point of the PPM layer ("the non-Clifford power enters ONLY by consuming a
distilled state"), and it is why §3 below is not optional garnish: it is the case that decides
whether the semantics generalises past DJ.

WHAT IS CHECKED
---------------
  §1  H-teleportation   4 outcome branches x 4 basis inputs + random states
  §2  CNOT (lattice-surgery, 3 measurements)   all branches, vs the CNOT matrix
  §3  T-INJECTION (MAGIC)  both outcomes, vs the T matrix          <- not a stabiliser state
  §4  NEGATIVE CONTROLS   drop each correction and confirm the check FAILS
  §5  `LowerRotN.lowerRotN` at exp = 2 (pi/4)  -- the block `injectT` does NOT produce

A PPM measurement is a projective joint-Pauli measurement, so it is applied here as the exact
projector (I +- P)/2 followed by renormalisation.  No sampling, no shots: every branch is taken
deterministically and checked.
"""
import itertools
import sys
import numpy as np

# ⚠ Windows consoles default to cp1252 and this script prints ✅/⚠/★/§.  Without this the run dies
#   in `print`, AFTER the physics has already passed — a failure mode that looks like a real one.
try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass
from qiskit.quantum_info import Statevector, Operator, random_statevector

# ── Pauli matrices and helpers ────────────────────────────────────────────────────────────────
I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
H = (X + Z) / np.sqrt(2)
T = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=complex)
S = np.array([[1, 0], [0, 1j]], dtype=complex)
PAULI = {"I": I2, "X": X, "Y": Y, "Z": Z}


def kron(*ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def pauli_op(label):
    """`label` is a string like 'XXI', qubit 0 leftmost."""
    return kron(*[PAULI[c] for c in label])


def project(psi, label, outcome):
    """Exact projective measurement of the joint Pauli `label`.

    `outcome` is 0 for the +1 eigenspace, 1 for -1.  Returns the normalised post-measurement
    state and the Born probability.  ⚠ Returns None when the branch has probability 0 — a branch
    that cannot occur must not be silently renormalised into existence.
    """
    P = pauli_op(label)
    proj = (np.eye(P.shape[0]) + (-1) ** outcome * P) / 2
    out = proj @ psi
    p = float(np.real(np.vdot(out, out)))
    if p < 1e-12:
        return None, 0.0
    return out / np.sqrt(p), p


def up_to_phase(a, b, tol=1e-9):
    """Equal as physical states: |<a|b>| = 1."""
    return abs(abs(np.vdot(a, b)) - 1.0) < tol


def apply_1q(psi, U, q, n):
    """Apply single-qubit `U` to qubit `q` of an `n`-qubit state (qubit 0 leftmost)."""
    ops = [I2] * n
    ops[q] = U
    return kron(*ops) @ psi


def reduced_pure(psi, keep, n):
    """The state of qubit `keep`, assuming it is unentangled from the rest.  Verifies that."""
    M = psi.reshape([2] * n)
    M = np.moveaxis(M, keep, 0).reshape(2, -1)
    rho = M @ M.conj().T
    evals, evecs = np.linalg.eigh(rho)
    if abs(evals[-1] - 1.0) > 1e-8:          # ⚠ entangled ⇒ there is no pure reduced state
        return None
    return evecs[:, -1]


# ── The resource states ───────────────────────────────────────────────────────────────────────
BELL = np.array([1, 0, 0, 1], dtype=complex) / np.sqrt(2)      # stabilised by XX, ZZ


def h_resource():
    """|H> = (I (x) H)|Phi+> — stabilised by X_a Z_b and Z_a X_b, which is what
    `CliffordPPMRules.hRes_XZ` / `hRes_ZX` declare."""
    return kron(I2, H) @ BELL


def t_magic():
    """|T> = T|+> — ⚠ NOT A STABILISER STATE.  This is the line the stabiliser formalism cannot
    cross, and the reason §3 exists."""
    return T @ (np.array([1, 1], dtype=complex) / np.sqrt(2))


# ── §1  H-TELEPORTATION ───────────────────────────────────────────────────────────────────────
def h_gadget(psi_d, m_xx, m_zz, correct=True):
    """d=0, a=1, b=2.  Measure X_d X_a then Z_d Z_a; correct on b.

    THE TABLE UNDER TEST (derived in `CliffordBranches.lean`):
        X_d X_a = -1  =>  apply X on b
        Z_d Z_a = -1  =>  apply Z on b
    """
    psi = np.kron(psi_d, h_resource())
    psi, p1 = project(psi, "XXI", m_xx)
    if psi is None:
        return None, 0.0
    psi, p2 = project(psi, "ZZI", m_zz)
    if psi is None:
        return None, 0.0
    if correct:
        if m_xx:
            psi = apply_1q(psi, X, 2, 3)
        if m_zz:
            psi = apply_1q(psi, Z, 2, 3)
    return psi, p1 * p2


def check_h(correct=True):
    """Returns (n_checked, failures)."""
    inputs = {
        "|0>": np.array([1, 0], dtype=complex),
        "|1>": np.array([0, 1], dtype=complex),
        "|+>": np.array([1, 1], dtype=complex) / np.sqrt(2),
        "|->": np.array([1, -1], dtype=complex) / np.sqrt(2),
        "|i>": np.array([1, 1j], dtype=complex) / np.sqrt(2),
    }
    for _ in range(5):
        v = random_statevector(2).data
        inputs[f"rand{_}"] = v
    fails, n = [], 0
    for name, psi_d in inputs.items():
        want = H @ psi_d
        for m_xx, m_zz in itertools.product([0, 1], repeat=2):
            psi, p = h_gadget(psi_d, m_xx, m_zz, correct=correct)
            if psi is None:
                continue
            got = reduced_pure(psi, 2, 3)
            n += 1
            if got is None:
                fails.append((name, m_xx, m_zz, "output entangled"))
            elif not up_to_phase(got, want):
                fails.append((name, m_xx, m_zz, "!= H|psi>"))
    return n, fails


# ── §2  CNOT BY LATTICE SURGERY ───────────────────────────────────────────────────────────────
def cnot_state(psi_ct):
    """Embed a 2-qubit (c,t) state as (c, anc=|+>, t)."""
    plus = np.array([1, 1], dtype=complex) / np.sqrt(2)
    M = psi_ct.reshape(2, 2)                       # index [c, t]
    out = np.zeros(8, dtype=complex)
    for c in range(2):
        for t in range(2):
            for a in range(2):
                out[c * 4 + a * 2 + t] += M[c, t] * plus[a]
    return out


def cnot_run(psi_ct, outcomes, corr):
    """Run the three measurements at the given outcomes, then apply `corr` = (px_on_t, pz_on_c)."""
    psi = cnot_state(psi_ct)
    for label, o in zip(("ZZI", "IXX", "IZI"), outcomes):
        psi, _ = project(psi, label, o)
        if psi is None:
            return None
    px, pz = corr
    if px:
        psi = apply_1q(psi, X, 2, 3)
    if pz:
        psi = apply_1q(psi, Z, 0, 3)
    # the ancilla is now disentangled and in a Z eigenstate; trace it out by projecting
    M = psi.reshape(2, 2, 2)                        # [c, a, t]
    for a in range(2):
        blk = M[:, a, :].reshape(4)
        if np.linalg.norm(blk) > 1e-9:
            return blk / np.linalg.norm(blk)
    return None


def derive_cnot_corrections():
    """★ DERIVE the correction for each outcome triple, rather than assume it.

    For each branch, search the four Pauli corrections (X on t, Z on c) for the one that makes the
    gadget equal CNOT on a spanning set of inputs.  Reports None where no correction works, which
    is the honest outcome if the construction needs something outside this set.
    """
    CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
    basis = [np.array(v, dtype=complex) for v in
             ([1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1])]
    basis += [np.array([1, 1, 1, 1], dtype=complex) / 2,
              np.array([1, 1, -1, -1], dtype=complex) / 2,
              np.array([1, -1, 1j, -1j], dtype=complex) / 2]
    table = {}
    for outcomes in itertools.product([0, 1], repeat=3):
        found = None
        for corr in itertools.product([0, 1], repeat=2):
            ok = True
            for b in basis:
                got = cnot_run(b, outcomes, corr)
                if got is None:
                    ok = False
                    break
                if not up_to_phase(got, CNOT @ b):
                    ok = False
                    break
            if ok:
                found = corr
                break
        table[outcomes] = found
    return table


# ── §3  T-INJECTION — THE MAGIC CASE ──────────────────────────────────────────────────────────
def t_inject(psi_d, m_zz, m_x, corr):
    """d=0, anc=1 holding |T>.  Measure Z_d Z_anc, then read the ancilla out in X.

    ⚠ BOTH MEASUREMENTS HAVE TWO OUTCOMES.  An earlier version of this script fixed the ancilla
    readout to `+1` and reported Born probabilities summing to 0.5 — i.e. it was testing HALF the
    branches while looking like a full check.  `corr` = (apply_S, apply_Z) is now DERIVED per
    branch, exactly as §2 derives the CNOT corrections.

    ⚠ NEITHER THE RESOURCE NOR THE INTERMEDIATE STATE IS A STABILISER STATE.  This is precisely the
    fragment `StabilizerState` cannot hold, and the reason the PPM semantics must live in the
    channel column.
    """
    psi = np.kron(psi_d, t_magic())
    psi, p1 = project(psi, "ZZ", m_zz)
    if psi is None:
        return None, 0.0
    psi, p2 = project(psi, "IX", m_x)
    if psi is None:
        return None, 0.0
    do_s, do_z = corr
    if do_s:
        psi = apply_1q(psi, S, 0, 2)
    if do_z:
        psi = apply_1q(psi, Z, 0, 2)
    return psi, p1 * p2


def derive_t_corrections():
    """★ DERIVE the T-injection correction for each (Z_dZ_anc, X_anc) outcome pair."""
    basis = [np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex),
             np.array([1, 1], dtype=complex) / np.sqrt(2),
             np.array([1, 1j], dtype=complex) / np.sqrt(2)]
    table = {}
    for m_zz, m_x in itertools.product([0, 1], repeat=2):
        found = None
        for corr in itertools.product([0, 1], repeat=2):
            ok = True
            for b in basis:
                psi, _ = t_inject(b, m_zz, m_x, corr)
                if psi is None:
                    ok = False
                    break
                got = reduced_pure(psi, 0, 2)
                if got is None or not up_to_phase(got, T @ b):
                    ok = False
                    break
            if ok:
                found = corr
                break
        table[(m_zz, m_x)] = found
    return table


def check_t(table, correct=True):
    """Check every branch against `table`; `correct=False` drops the corrections (the control)."""
    inputs = {
        "|0>": np.array([1, 0], dtype=complex),
        "|1>": np.array([0, 1], dtype=complex),
        "|+>": np.array([1, 1], dtype=complex) / np.sqrt(2),
        "|->": np.array([1, -1], dtype=complex) / np.sqrt(2),
    }
    for k in range(6):
        inputs[f"rand{k}"] = random_statevector(2).data
    fails, n, probs = [], 0, []
    for name, psi_d in inputs.items():
        want = T @ psi_d
        tot = 0.0
        for m_zz, m_x in itertools.product([0, 1], repeat=2):
            corr = table[(m_zz, m_x)] if correct else (0, 0)
            if corr is None:
                fails.append((name, m_zz, m_x, "NO CORRECTION DERIVED"))
                continue
            psi, p = t_inject(psi_d, m_zz, m_x, corr)
            if psi is None:
                continue
            tot += p
            got = reduced_pure(psi, 0, 2)
            n += 1
            if got is None:
                fails.append((name, m_zz, m_x, "output entangled"))
            elif not up_to_phase(got, want):
                fails.append((name, m_zz, m_x, "!= T|psi>"))
        probs.append(tot)
    return n, fails, probs


# ── §5  `lowerRotN`'s π/4 BLOCK — the reference implementation already in the tree ────────────
def lower_rot_quarter(psi_d, m0, m1, anc_state, neg=False):
    """`LowerRotN.lowerRotN` at `exp = 2`, for the single-qubit axis `Z`:

        measure (Z_d Z_a) -> c
        measure (X_a)     -> c+1
        correct [c, c+1] Z            (apply Z when the XOR-parity is 1)
        if neg: frame Z

    ⚠ THIS IS THE FORM `injectT` DOES NOT PRODUCE.  `injectT` maps a π/4 rotation to a single
    `frameC`, which `events`/`eventsIn` then DELETE.  `lowerRotN` compiles the same rotation into
    two MEASUREMENTS and a correction — every piece of which survives lowering.
    """
    psi = np.kron(psi_d, anc_state)
    psi, p0 = project(psi, "ZZ", m0)
    if psi is None:
        return None, 0.0
    psi, p1 = project(psi, "IX", m1)
    if psi is None:
        return None, 0.0
    if (m0 ^ m1) == 1:
        psi = apply_1q(psi, Z, 0, 2)
    if neg:
        psi = apply_1q(psi, Z, 0, 2)
    return psi, p0 * p1


def check_lower_rot_quarter():
    """Does the block implement S (= the π/4 Z-rotation) up to phase, on every branch?

    The ancilla state is not written in `lowerRotN`; both stabiliser candidates are tried and the
    one that works is REPORTED, so this says which the block presupposes rather than assuming it.
    """
    inputs = [np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex),
              np.array([1, 1], dtype=complex) / np.sqrt(2),
              np.array([1, 1j], dtype=complex) / np.sqrt(2)]
    for k in range(4):
        inputs.append(random_statevector(2).data)
    # ⚠ THE ANCILLA STATE IS NOT WRITTEN ANYWHERE IN `lowerRotN`.  A π/4 rotation by measurement
    #   classically consumes a |Y> state (the +1 eigenstate of Y), NOT a |0> or |+>; all four
    #   candidates are tried so the block's presupposition is REPORTED, not assumed.
    cands = {"|0>": np.array([1, 0], dtype=complex),
             "|+>": np.array([1, 1], dtype=complex) / np.sqrt(2),
             "|Y+>": np.array([1, 1j], dtype=complex) / np.sqrt(2),
             "|Y->": np.array([1, -1j], dtype=complex) / np.sqrt(2)}
    out = {}
    for nm, anc in cands.items():
        fails, n, tot = [], 0, []
        for psi_d in inputs:
            want = S @ psi_d
            s = 0.0
            for m0, m1 in itertools.product([0, 1], repeat=2):
                psi, p = lower_rot_quarter(psi_d, m0, m1, anc)
                if psi is None:
                    continue
                s += p
                got = reduced_pure(psi, 0, 2)
                n += 1
                if got is None or not up_to_phase(got, want):
                    fails.append((nm, m0, m1))
            tot.append(s)
        out[nm] = (n, fails, (min(tot) if tot else 0.0))
    return out


# ── §6  THE REPLACEMENT `injectT` ARM, IN THE FRAGMENT `PPMSymN` CAN ACTUALLY EXPRESS ─────────
def inject_quarter_two_conds(psi_d, m0, m1, neg=False):
    """`lowerRotN` corrects a π/4 rotation with `.correct [c, c+1] P` — an XOR-PARITY of two
    outcomes.  **`PPMSymN` has no parity condition**: `.cond` takes ONE `CSite`, and nesting two
    gives AND, not XOR.

    ★ BUT TWO INDEPENDENT `.cond`s DO IT, because a Pauli applied twice is the identity:
    applying `P` once per set outcome applies `P^(m0+m1) = P^(m0 XOR m1)`.

    So the replacement arm is expressible with NO new constructor:

        measP (axis ++ [anc.z]) -> m[0]
        measP [anc.x]           -> m[1]
        cond m[0] (frameP axis)
        cond m[1] (frameP axis)
        (if neg) frameP axis

    ⚠ AND IT NEEDS THE ANCILLA IN |Y+>, which §5 pinned and which nothing in the IR prepares.
    """
    y_plus = np.array([1, 1j], dtype=complex) / np.sqrt(2)
    psi = np.kron(psi_d, y_plus)
    psi, p0 = project(psi, "ZZ", m0)
    if psi is None:
        return None, 0.0
    psi, p1 = project(psi, "IX", m1)
    if psi is None:
        return None, 0.0
    if m0:                                    # cond m[0] : frame Z
        psi = apply_1q(psi, Z, 0, 2)
    if m1:                                    # cond m[1] : frame Z   (independent, not nested)
        psi = apply_1q(psi, Z, 0, 2)
    if neg:
        psi = apply_1q(psi, Z, 0, 2)
    return psi, p0 * p1


def check_inject_quarter_two_conds():
    inputs = [np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex),
              np.array([1, 1], dtype=complex) / np.sqrt(2),
              np.array([1, 1j], dtype=complex) / np.sqrt(2)]
    for _ in range(4):
        inputs.append(random_statevector(2).data)
    fails, n, tot = [], 0, []
    for psi_d in inputs:
        want = S @ psi_d
        s = 0.0
        for m0, m1 in itertools.product([0, 1], repeat=2):
            psi, p = inject_quarter_two_conds(psi_d, m0, m1)
            if psi is None:
                continue
            s += p
            got = reduced_pure(psi, 0, 2)
            n += 1
            if got is None or not up_to_phase(got, want):
                fails.append((m0, m1))
        tot.append(s)
    return n, fails, (min(tot) if tot else 0.0)


# ── main ──────────────────────────────────────────────────────────────────────────────────────
def main():
    np.random.seed(20260823)
    print("=" * 78)
    print("PPM GADGETS — state-vector validation (no stabiliser formalism anywhere)")
    print("=" * 78)

    # §1
    n, fails = check_h(correct=True)
    print(f"\n§1  H-TELEPORTATION, all 4 outcome branches, {n} (input, branch) cases")
    print(f"    corrections under test:  X_dX_a = -1 -> X on b     Z_dZ_a = -1 -> Z on b")
    if fails:
        print(f"    ⚠ {len(fails)} FAILURES: {fails[:6]}")
    else:
        print(f"    ✅ every branch equals H|psi> after correction")

    # §4a negative control for §1
    n0, fails0 = check_h(correct=False)
    print(f"\n§4a NEGATIVE CONTROL — corrections REMOVED")
    print(f"    {'✅' if fails0 else '⚠'} {len(fails0)} of {n0} cases now FAIL "
          f"({'the check can fail' if fails0 else 'THE CHECK CANNOT FAIL — it proves nothing'})")

    # §2
    print(f"\n§2  CNOT BY LATTICE SURGERY — corrections DERIVED, not assumed")
    table = derive_cnot_corrections()
    solved = sum(1 for v in table.values() if v is not None)
    print(f"    (Z_cZ_a, X_aX_t, Z_a) -> (X on t, Z on c)")
    for k, v in sorted(table.items()):
        tag = "  ".join(str(x) for x in k)
        print(f"      {tag}   ->  {v if v is not None else 'NO PAULI CORRECTION FOUND'}")
    print(f"    {solved}/8 branches repaired by a Pauli correction")

    # §3
    ttab = derive_t_corrections()
    n3, fails3, probs = check_t(ttab, correct=True)
    print(f"\n§3  T-INJECTION (MAGIC) — |T> is NOT a stabiliser state, {n3} cases")
    print(f"    corrections DERIVED per branch: (Z_dZ_anc, X_anc) -> (apply S, apply Z)")
    for k, v in sorted(ttab.items()):
        print(f"      {k[0]}  {k[1]}   ->  {v if v is not None else 'NONE FOUND'}")
    if fails3:
        print(f"    ⚠ {len(fails3)} FAILURES: {fails3[:6]}")
    else:
        print(f"    ✅ every branch equals T|psi> after its correction")
    print(f"    ★ Born probabilities per input sum to {min(probs):.6f}..{max(probs):.6f} "
          f"(want 1 — ALL FOUR branches now covered)")

    # §4b negative control for §3
    n3b, fails3b, _ = check_t(ttab, correct=False)
    print(f"\n§4b NEGATIVE CONTROL — corrections REMOVED")
    print(f"    {'✅' if fails3b else '⚠'} {len(fails3b)} of {n3b} cases now FAIL "
          f"({'the check can fail' if fails3b else 'THE CHECK CANNOT FAIL'})")

    # §5
    print(f"\n§5  `LowerRotN.lowerRotN` AT exp = 2 (π/4) — the block `injectT` does NOT produce")
    lr = check_lower_rot_quarter()
    lr_ok = False
    for nm, (n5, f5, born) in lr.items():
        mark = "✅" if not f5 else "⚠"
        print(f"    ancilla {nm}: {mark} {n5 - len(f5)}/{n5} branches equal S|psi>, "
              f"Born per input = {born:.6f}")
        if not f5 and born > 0.999:
            lr_ok = True
            print(f"       ⇒ the block presupposes the ancilla in {nm}, and is EXACT on all "
                  f"four branches")
    print(f"    ★ every piece of it — measure, measure, correct — SURVIVES the lowering,")
    print(f"      unlike the single `frameC` that `injectT` emits for the same rotation.")

    # §6
    n6, f6, born6 = check_inject_quarter_two_conds()
    print(f"\n§6  THE REPLACEMENT `injectT` ARM — two INDEPENDENT `cond`s, no parity primitive")
    mark6 = "✅" if not f6 and born6 > 0.999 else "⚠"
    print(f"    {mark6} {n6 - len(f6)}/{n6} branches equal S|psi>, Born per input = {born6:.6f}")
    print(f"    ★ `PPMSymN.cond` takes ONE site and nesting gives AND, not XOR — but a Pauli")
    print(f"      applied twice is the identity, so two independent conds ARE the XOR parity.")
    print(f"    ⇒ expressible as measP / measP / cond frameP / cond frameP, NO new constructor.")

    print("\n" + "=" * 78)
    tsolved = sum(1 for v in ttab.values() if v is not None)
    ok = ((not fails) and fails0 and (not fails3) and fails3b
          and solved == 8 and tsolved == 4 and min(probs) > 0.999 and lr_ok
          and not f6 and born6 > 0.999)
    print("VERDICT:", "✅ ALL PASS, every branch covered, every negative control fires" if ok
          else "⚠ see above")
    print("=" * 78)


if __name__ == "__main__":
    main()
