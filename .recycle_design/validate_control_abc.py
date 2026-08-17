#!/usr/bin/env python3
"""validate_control_abc.py — numerical validation of the BaseUCom control compiler's
R-arm (the ABC / "ABXBXC" decomposition WITH the control-wire phase P(alpha)).

WHAT IS VALIDATED (this is the repo's ACTUAL shipped decomposition, not a fresh design):

  Core/UnitaryOps.lean:968  `controlled_R q t th ph lam` emits, in APPLIED order,
      1. Rz(alpha) on the CONTROL q,      alpha  = (ph+lam)/2      <- the P(alpha) phase arm
      2. Rz((lam-ph)/2) on target t       [C]
      3. CNOT q t
      4. R(-th/2, 0, -(ph+lam)/2) on t    [B]
      5. CNOT q t
      6. R(th/2, ph, 0) on t              [A]
  and Core/UnitaryOps.lean:991  `control` maps  app1 (R th ph lam) t  |-> controlled_R,
  app2 CNOT a b |-> CCX (the 15-gate tree), seq |-> seq of controls.

  Repo conventions checked against source:
   - rotation(th,ph,lam) = [[cos(th/2), -e^{i lam} sin(th/2)],
                            [e^{i ph} sin(th/2), e^{i(ph+lam)} cos(th/2)]]
     (Core/UnitarySem/MatrixFoundations.lean:134 — the asymmetric u3/SQIR convention;
      Rz(lam) = R(0,0,lam) = diag(1, e^{i lam}) is the PHASE gate, det != 1).
   - qubit 0 is the MOST significant bit (pad_u tensors I(2^n) (x) M (x) I(...)).
   - seq c1 c2 denotes  uc_eval c2 * uc_eval c1  (right-to-left matrix order).
   - GateLangLower.lean:62 documents `Rz q k` carries angle -pi/2^k; those angles are in
     the special-point sweep.

CHECKS
  P1  2x2 identity:  A * B * C == I                                  (rotation_ABC_eq_one)
  P2  2x2 identity:  e^{i alpha} * A * X * B * X * C == rotation(th,ph,lam)
                                                        (rotation_eq_exp_smul_ABXBXC)
  P3  4x4 circuit:   full 6-gate circuit == blockdiag(I, U)  = |0><0| (x) I + |1><1| (x) U
  P4  4x4 circuit, control/target swapped wire order (control = qubit 1) — same identity
      through the pad convention.
  P5  8x8 CCX tree:  the shipped 15-gate CCX == |0><0|_c (x) I + |1><1|_c (x) CNOT
      (consumes the same H/T/Tdag/CNOT sequence as Core/QuantumGate.lean:189).
  N1  NEGATIVE CONTROL: drop gate 1 (the P(alpha) arm).  The circuit must FAIL P3
      exactly on the cases where e^{i alpha} != 1, and still pass where alpha = 0 mod 2pi.
      This is the witness that the phase arm is load-bearing (a global phase of U becomes
      a RELATIVE phase once controlled).

Exit 0 iff every P-case passes AND the negative control fails exactly where predicted.
"""

import numpy as np
import sys

TOL = 1e-12


def rotation(th, ph, lam):
    """Repo convention: MatrixFoundations.lean:134 (u3, asymmetric)."""
    return np.array(
        [[np.cos(th / 2), -np.exp(1j * lam) * np.sin(th / 2)],
         [np.exp(1j * ph) * np.sin(th / 2),
          np.exp(1j * (ph + lam)) * np.cos(th / 2)]], dtype=complex)


I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
P0 = np.array([[1, 0], [0, 0]], dtype=complex)
P1 = np.array([[0, 0], [0, 1]], dtype=complex)


def abc_parts(th, ph, lam):
    """A, B, C, alpha exactly as controlled_R emits them."""
    A = rotation(th / 2, ph, 0)
    B = rotation(-th / 2, 0, -(ph + lam) / 2)
    C = rotation(0, 0, (lam - ph) / 2)
    alpha = (ph + lam) / 2
    return A, B, C, alpha


def pad1(dim_qubits, wire, M):
    """pad_u: qubit 0 most significant. I(2^wire) (x) M (x) I(2^(n-wire-1))."""
    return np.kron(np.kron(np.eye(2 ** wire), M),
                   np.eye(2 ** (dim_qubits - wire - 1)))


def cnot(dim_qubits, c, t):
    """pad_ctrl c t X = P0_c + P1_c * X_t (works for any wire order c != t)."""
    return pad1(dim_qubits, c, P0) + pad1(dim_qubits, c, P1) @ pad1(dim_qubits, t, X)


def controlled_R_matrix(th, ph, lam, q, t, n=2, with_phase=True):
    """uc_eval of the 6-gate controlled_R circuit on n qubits (applied order 1..6)."""
    A, B, C, alpha = abc_parts(th, ph, lam)
    gates = []                                   # applied order
    if with_phase:
        gates.append(pad1(n, q, rotation(0, 0, alpha)))   # 1. P(alpha) on control
    gates.append(pad1(n, t, C))                            # 2. C on target
    gates.append(cnot(n, q, t))                            # 3. CNOT
    gates.append(pad1(n, t, B))                            # 4. B on target
    gates.append(cnot(n, q, t))                            # 5. CNOT
    gates.append(pad1(n, t, A))                            # 6. A on target
    M = np.eye(2 ** n, dtype=complex)
    for g in gates:                                        # matrix = last applied leftmost
        M = g @ M
    return M


def cu_block(U, q, t, n=2):
    """The spec: |0><0|_q (x) I + |1><1|_q (x) U_t."""
    return pad1(n, q, P0) + pad1(n, q, P1) @ pad1(n, t, U)


def ccx_tree(a, b, c, n=3):
    """The shipped 15-gate CCX (Core/QuantumGate.lean:189), applied order."""
    H = rotation(np.pi / 2, 0, np.pi)
    T = rotation(0, 0, np.pi / 4)
    Td = rotation(0, 0, -np.pi / 4)
    seq = [pad1(n, c, H), cnot(n, b, c), pad1(n, c, Td), cnot(n, a, c),
           pad1(n, c, T), cnot(n, b, c), pad1(n, c, Td), cnot(n, a, c),
           cnot(n, a, b), pad1(n, b, Td), cnot(n, a, b),
           pad1(n, a, T), pad1(n, b, T), pad1(n, c, T), pad1(n, c, H)]
    M = np.eye(2 ** n, dtype=complex)
    for g in seq:
        M = g @ M
    return M


def close(A, B):
    return np.max(np.abs(A - B)) < TOL


def main():
    rng = np.random.default_rng(20260813)
    cases = []
    # special points (X, H, Z, T, identity, Y, and the repo Rz ladder angle -pi/2^k)
    cases += [("X", (np.pi, 0.0, np.pi)),
              ("H", (np.pi / 2, 0.0, np.pi)),
              ("Z", (0.0, 0.0, np.pi)),
              ("T", (0.0, 0.0, np.pi / 4)),
              ("I", (0.0, 0.0, 0.0)),
              ("Y", (np.pi, np.pi / 2, np.pi / 2))]
    for k in range(7):
        cases.append((f"Rz(-pi/2^{k})", (0.0, 0.0, -np.pi / 2 ** k)))
    for i in range(40):
        th, ph, lam = rng.uniform(-2 * np.pi, 2 * np.pi, size=3)
        cases.append((f"rand{i}", (th, ph, lam)))

    n_fail = 0
    neg_ok = True

    for name, (th, ph, lam) in cases:
        U = rotation(th, ph, lam)
        A, B, C, alpha = abc_parts(th, ph, lam)

        p1 = close(A @ B @ C, I2)
        p2 = close(np.exp(1j * alpha) * (A @ X @ B @ X @ C), U)
        p3 = close(controlled_R_matrix(th, ph, lam, q=0, t=1), cu_block(U, 0, 1))
        p4 = close(controlled_R_matrix(th, ph, lam, q=1, t=0), cu_block(U, 1, 0))

        ok = p1 and p2 and p3 and p4
        n_fail += (0 if ok else 1)
        print(f"[{'PASS' if ok else 'FAIL'}] {name:14s} th={th:+.4f} ph={ph:+.4f} "
              f"lam={lam:+.4f}  P1={p1} P2={p2} P3={p3} P4={p4}")

        # N1: drop the P(alpha) arm. Predicted to fail iff e^{i alpha} != 1.
        no_phase = controlled_R_matrix(th, ph, lam, q=0, t=1, with_phase=False)
        fails = not close(no_phase, cu_block(U, 0, 1))
        predicted_fail = abs(np.exp(1j * alpha) - 1) > TOL
        attributable = (fails == predicted_fail)
        if not attributable:
            neg_ok = False
        tag = "drops-P(a) FAILS" if fails else "drops-P(a) passes"
        print(f"       negative: {tag:18s} predicted_fail={predicted_fail} "
              f"attributable={attributable}")

    p5 = close(ccx_tree(0, 1, 2), pad1(3, 0, P0) + pad1(3, 0, P1) @ cnot(3, 1, 2))
    print(f"[{'PASS' if p5 else 'FAIL'}] CCX 15-gate tree == P0_0 + P1_0 * CNOT(1,2)")
    if not p5:
        n_fail += 1

    print()
    print(f"positive cases failed : {n_fail}")
    print(f"negative control      : {'ATTRIBUTABLE (fails exactly iff e^ia != 1)' if neg_ok else 'NOT ATTRIBUTABLE'}")
    if n_fail == 0 and neg_ok:
        print("ALL PASS")
        return 0
    print("FAILURES PRESENT")
    return 1


if __name__ == "__main__":
    sys.exit(main())
