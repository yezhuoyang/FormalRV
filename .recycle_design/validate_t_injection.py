"""
validate_t_injection.py -- DOES THE T-INJECTION GADGET ACTUALLY IMPLEMENT T?

    python3 .recycle_design/validate_t_injection.py

The smallest example in the PPM layer, and the one everything above it rests on.
`FormalRV/Descent/CoherentPPM.lean`'s `injectTRot` emits, for a pi/8 rotation on axis P:

    prepare |T> -> anc[0]
    measure <P> Z anc[0] -> m[0]
    when m[0]: frame(pi/2^2) <P>          the S-type correction
    measure X anc[0] -> m[1]
    when m[1]: frame <P>                  the Pauli byproduct

WHAT CORRECTNESS MEANS HERE, stated before it is tested:

  For EVERY input |psi> on the data qubit, and for EVERY one of the four measurement
  outcome branches (m0, m1) in {0,1}^2, the branch occurs with some probability p, and
  conditioned on it, the post-measurement data state -- AFTER applying that branch's
  frame corrections -- equals T|psi> up to global phase, with the ancilla left in a
  product state.

  Two things must hold and BOTH are checked:
    (a) every branch with p > 0 yields T|psi> after its correction  (correctness)
    (b) the probabilities sum to 1                                   (nothing is lost)

  (a) alone is satisfiable by a gadget that never fires; (b) alone by one that
  fires and is wrong.

CONVENTION.  P_theta = exp(-i*theta*P) as in Litinski.  So the T-type rotation is
P_{pi/8} = exp(-i*(pi/8)*Z), which equals diag(e^{-i pi/8}, e^{+i pi/8}) -- that is
the T gate up to a global phase, and global phase is not observable.
"""
import numpy as np

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)


def rot(P, theta):
    """P_theta = exp(-i theta P), for P a Pauli with P^2 = I."""
    return np.cos(theta) * np.eye(P.shape[0], dtype=complex) - 1j * np.sin(theta) * P


def proj(P, sign):
    """The (+-1)-eigenprojector of a Pauli P."""
    return (np.eye(P.shape[0], dtype=complex) + sign * P) / 2


def kron(*ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def equal_up_to_phase(a, b, tol=1e-9):
    """Two vectors equal up to a global phase."""
    na, nb = np.linalg.norm(a), np.linalg.norm(b)
    if na < tol or nb < tol:
        return na < tol and nb < tol
    a, b = a / na, b / nb
    return abs(abs(np.vdot(a, b)) - 1.0) < tol


# The magic state.  |T> = T|+> = (|0> + e^{i pi/4}|1>)/sqrt(2).
T_STATE = np.array([1, np.exp(1j * np.pi / 4)], dtype=complex) / np.sqrt(2)

# The target: the T-type rotation, P = Z, theta = pi/8.
TARGET = rot(Z, np.pi / 8)


def run_branches(psi):
    """Every measurement branch of the gadget, with its probability and corrected state."""
    # data (x) ancilla, ancilla prepared in |T>
    state = np.kron(psi, T_STATE)
    ZZ = kron(Z, Z)
    Xa = kron(I2, X)
    branches = []
    for m0 in (0, 1):
        s0 = proj(ZZ, +1 if m0 == 0 else -1) @ state
        p0 = np.linalg.norm(s0) ** 2
        if p0 < 1e-12:
            branches.append((m0, None, 0.0, None))
            continue
        s0 = s0 / np.linalg.norm(s0)
        # correction conditioned on m0: the S-type rotation P_{pi/4} on the DATA qubit
        if m0 == 1:
            s0 = kron(rot(Z, np.pi / 4), I2) @ s0
        for m1 in (0, 1):
            s1 = proj(Xa, +1 if m1 == 0 else -1) @ s0
            p1 = np.linalg.norm(s1) ** 2
            if p1 < 1e-12:
                branches.append((m0, m1, 0.0, None))
                continue
            s1 = s1 / np.linalg.norm(s1)
            # Pauli byproduct conditioned on m1
            if m1 == 1:
                s1 = kron(Z, I2) @ s1
            branches.append((m0, m1, p0 * p1, s1))
    return branches


def data_part(joint, tol=1e-9):
    """If `joint` is a product state, return its data factor; else None (entangled)."""
    M = joint.reshape(2, 2)          # data (x) ancilla
    u, s, vh = np.linalg.svd(M)
    if s[1] > tol:                   # second singular value non-zero => entangled
        return None
    return u[:, 0] * s[0]


def main():
    rng = np.random.default_rng(20260823)
    inputs = [
        np.array([1, 0], dtype=complex),
        np.array([0, 1], dtype=complex),
        np.array([1, 1], dtype=complex) / np.sqrt(2),
        np.array([1, 1j], dtype=complex) / np.sqrt(2),
    ]
    for _ in range(6):                              # and random ones, not only nice ones
        v = rng.normal(size=2) + 1j * rng.normal(size=2)
        inputs.append(v / np.linalg.norm(v))

    all_ok, fired, total_checked = True, 0, 0
    for psi in inputs:
        want = TARGET @ psi
        ptot = 0.0
        for (m0, m1, p, joint) in run_branches(psi):
            if p < 1e-12:
                continue
            ptot += p
            fired += 1
            d = data_part(joint)
            if d is None:
                print(f"  FAIL  branch ({m0},{m1}): data and ancilla remain ENTANGLED")
                all_ok = False
                continue
            total_checked += 1
            if not equal_up_to_phase(d, want):
                print(f"  FAIL  branch ({m0},{m1}) p={p:.3f}: got {np.round(d,4)} "
                      f"want {np.round(want,4)} (up to phase)")
                all_ok = False
        if abs(ptot - 1.0) > 1e-9:
            print(f"  FAIL  probabilities sum to {ptot:.6f}, not 1")
            all_ok = False

    # --- NEGATIVE CONTROL: a check that cannot fail is not a check. ---
    # Drop the m0-conditioned S correction; the gadget must then be WRONG on some branch.
    def run_no_correction(psi):
        state = np.kron(psi, T_STATE)
        out = []
        for m0 in (0, 1):
            s0 = proj(kron(Z, Z), +1 if m0 == 0 else -1) @ state
            if np.linalg.norm(s0) < 1e-12:
                continue
            s0 = s0 / np.linalg.norm(s0)
            for m1 in (0, 1):
                s1 = proj(kron(I2, X), +1 if m1 == 0 else -1) @ s0
                if np.linalg.norm(s1) < 1e-12:
                    continue
                s1 = s1 / np.linalg.norm(s1)
                if m1 == 1:
                    s1 = kron(Z, I2) @ s1
                out.append(s1)
        return out

    psi = np.array([1, 1], dtype=complex) / np.sqrt(2)
    want = TARGET @ psi
    bad = sum(1 for j in run_no_correction(psi)
              if (data_part(j) is None) or not equal_up_to_phase(data_part(j), want))
    print(f"\n  [negative control] with the S correction REMOVED, "
          f"{bad} of 4 branches are wrong (expected: > 0)")

    print(f"\n  branches that fired: {fired}   states compared: {total_checked}")
    print("  RESULT:", "T-INJECTION IS CORRECT on every branch" if all_ok else "*** DEFECT ***")
    return 0 if (all_ok and bad > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
