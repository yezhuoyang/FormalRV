#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE `BaseCom` INTERPRETATION OF EACH PPM LEAF — validated BEFORE any Lean is written.

`Circ.toBaseCom` is the repo's one canonical circuit lowering.  A PPM program reaches it by
translating each PPM LEAF into `Circ`, not by mirroring `toBaseCom` arm for arm — a mirror agrees
with its original by construction and carries no physics.  So the whole content lives in these leaf
translations, and this file is where they are checked against the operators they claim to be.

    §G  `measP P dst`  — a NON-DESTRUCTIVE joint Pauli measurement, as basis-change + CNOT ladder
                         onto a |0> ancilla + a single-qubit Z measurement + un-basis-change.
                         Compared against the EXACT projector (I ± P)/2, on state AND probability.
    §H  `prepMagic sp a` — |T> = T·H|0>, |Y+> = S·H|0>, both from |0>.
    §I  `frameP P`     — the Pauli product itself.
    §J  NEGATIVE CONTROLS — drop the un-basis-change, drop a ladder rung, start the ancilla in |1>,
                         and confirm each check FAILS.

⚠ THE ANCILLA IS A PRECONDITION, NOT A DETAIL.  §G's circuit is the measurement ONLY when its
ancilla starts in |0>; §J-c is that control.  Whatever Lean is written must state it.
"""
import itertools
import sys

import numpy as np

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
H = (X + Z) / np.sqrt(2)
S = np.array([[1, 0], [0, 1j]], dtype=complex)
SDG = S.conj().T
T = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=complex)
PAULI = {"I": I2, "X": X, "Y": Y, "Z": Z}


def kron(*ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def pauli_op(label):
    return kron(*[PAULI[c] for c in label])


def apply_1q(psi, U, q, n):
    ops = [I2] * n
    ops[q] = U
    return kron(*ops) @ psi


def apply_cx(psi, c, t, n):
    """CNOT with control `c`, target `t`, on `n` qubits (qubit 0 leftmost)."""
    d = 2 ** n
    out = np.zeros(d, dtype=complex)
    for i in range(d):
        bits = [(i >> (n - 1 - k)) & 1 for k in range(n)]
        if bits[c] == 1:
            bits[t] ^= 1
        j = 0
        for b in bits:
            j = (j << 1) | b
        out[j] += psi[i]
    return out


def project_exact(psi, label, outcome):
    """(I + (-1)^outcome P)/2 — the operator `measP` claims to be."""
    P = pauli_op(label)
    proj = (np.eye(P.shape[0]) + (-1) ** outcome * P) / 2
    out = proj @ psi
    p = float(np.real(np.vdot(out, out)))
    if p < 1e-12:
        return None, 0.0
    return out / np.sqrt(p), p


def up_to_phase(a, b, tol=1e-9):
    return abs(abs(np.vdot(a, b)) - 1.0) < tol


def random_state(n, rng):
    v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
    return v / np.linalg.norm(v)


# ── §G  `measP` AS A CIRCUIT ──────────────────────────────────────────────────────────────────
def measp_circuit(psi_d, n, label, outcome, anc_state=None, drop_unbasis=False,
                  drop_rung=None):
    """The circuit `PPMSymN.measP P dst` will translate to, on `n` data qubits + 1 ancilla:

        for each factor:  X -> H          (H X H = Z)
                          Y -> Sdg ; H    (H Sdg Y S H = H X H = Z)
                          Z -> nothing
        for each factor:  CX q_i -> anc            the parity ladder
        measure Z on anc  -> dst
        undo the basis change

    ⚠ THE LADDER IS WHAT MAKES IT NON-DESTRUCTIVE.  A direct Z-measurement of each qubit would
    collapse them individually; copying the PARITY onto a fresh ancilla and measuring THAT leaves
    the eigenspace coherent, which is exactly what the projector (I ± P)/2 does.
    """
    supp = [i for i, c in enumerate(label) if c != "I"]
    anc = n                                   # the ancilla is the LAST wire
    a0 = np.array([1, 0], dtype=complex) if anc_state is None else anc_state
    psi = np.kron(psi_d, a0)
    N = n + 1
    # basis change
    for i in supp:
        if label[i] == "X":
            psi = apply_1q(psi, H, i, N)
        elif label[i] == "Y":
            psi = apply_1q(psi, SDG, i, N)
            psi = apply_1q(psi, H, i, N)
    # parity ladder
    for k, i in enumerate(supp):
        if drop_rung is not None and k == drop_rung:
            continue
        psi = apply_cx(psi, i, anc, N)
    # measure the ancilla in Z
    proj = np.zeros((2, 2), dtype=complex)
    proj[outcome, outcome] = 1.0
    ops = [I2] * N
    ops[anc] = proj
    psi = kron(*ops) @ psi
    p = float(np.real(np.vdot(psi, psi)))
    if p < 1e-12:
        return None, 0.0
    psi = psi / np.sqrt(p)
    # undo the ladder, then the basis change
    if not drop_unbasis:
        for k, i in enumerate(reversed(supp)):
            kk = len(supp) - 1 - k
            if drop_rung is not None and kk == drop_rung:
                continue
            psi = apply_cx(psi, i, anc, N)
        for i in supp:
            if label[i] == "X":
                psi = apply_1q(psi, H, i, N)
            elif label[i] == "Y":
                psi = apply_1q(psi, H, i, N)
                psi = apply_1q(psi, S, i, N)
    return psi, p


def check_measp(n, labels, inputs, **kw):
    """⚠⚠ THREE THINGS ARE CHECKED, NOT ONE.  The data must match the projector, the Born
    probability must match, AND **THE ANCILLA MUST COME BACK TO |0>** — that last one is what lets
    ONE ancilla wire serve the whole program, exactly as `.app` being sequential lets one injection
    site serve every T.  Undoing the ladder after the measurement is what restores it: the ancilla
    holds the parity, and XOR-ing the parity back in clears it."""
    ok, tot, fails, pmax, ancmax = 0, 0, [], 0.0, 0.0
    for label in labels:
        for psi_d in inputs:
            for outcome in (0, 1):
                want, pw = project_exact(psi_d, label, outcome)
                got, pg = measp_circuit(psi_d, n, label, outcome, **kw)
                tot += 1
                if want is None and got is None:
                    ok += 1
                    continue
                if want is None or got is None:
                    fails.append((label, outcome, "one branch vanished"))
                    continue
                # the ancilla must be left UNENTANGLED …
                M = got.reshape(2 ** n, 2)
                rho = M @ M.conj().T
                ev = np.linalg.eigvalsh(rho)
                got_d = np.linalg.eigh(rho)[1][:, -1]
                pmax = max(pmax, abs(pw - pg))
                # … and specifically in |0>: the amplitude on ancilla = 1 must vanish
                anc_one = float(np.linalg.norm(got.reshape(2 ** n, 2)[:, 1]))
                ancmax = max(ancmax, anc_one)
                if (abs(ev[-1] - 1.0) < 1e-8 and up_to_phase(got_d, want)
                        and abs(pw - pg) < 1e-9 and anc_one < 1e-9):
                    ok += 1
                else:
                    fails.append((label, outcome,
                                  f"purity {abs(ev[-1]-1):.1e} anc|1> {anc_one:.1e}"))
    return ok, tot, fails, pmax, ancmax


# ── §H  `prepMagic` ───────────────────────────────────────────────────────────────────────────
def check_prep():
    zero = np.array([1, 0], dtype=complex)
    out = {}
    out["|T>  = T·H|0>"] = up_to_phase(T @ (H @ zero), T @ (np.array([1, 1], complex) / np.sqrt(2)))
    out["|Y+> = S·H|0>"] = up_to_phase(S @ (H @ zero), np.array([1, 1j], complex) / np.sqrt(2))
    # ⚠ the controls: the OTHER species must NOT satisfy the claim
    out["⚠ |T> != S·H|0>"] = not up_to_phase(S @ (H @ zero),
                                             T @ (np.array([1, 1], complex) / np.sqrt(2)))
    out["⚠ |Y+> != |Y->"] = not up_to_phase(S @ (H @ zero),
                                            np.array([1, -1j], complex) / np.sqrt(2))
    return out


# ── §I  `frameP` ──────────────────────────────────────────────────────────────────────────────
def check_framep(rng):
    """`frameP P` is the Pauli product itself.  ⚠ `Circ` has no Z and no Y gate: Z is `Rz q 0`
    (angle -π, so `i·Z` — a GLOBAL phase) and Y is Z then X (`i·Y`).  Both are checked up to
    phase, which is what a global phase means."""
    zc = np.exp(-1j * (-np.pi) / 2) * np.array([[1, 0], [0, np.exp(1j * (-np.pi))]], dtype=complex)
    # BaseUCom.Rz(λ) = diag(e^{-iλ/2}, e^{+iλ/2}); `Circ.Rz q 0` passes λ = -π
    rz0 = np.array([[np.exp(1j * np.pi / 2), 0], [0, np.exp(-1j * np.pi / 2)]], dtype=complex)
    res = {}
    res["Z ≐ Rz(k=0)"] = up_to_phase(rz0 @ np.array([1, 1]) / np.sqrt(2),
                                     Z @ np.array([1, 1]) / np.sqrt(2))
    v = random_state(1, rng)
    res["Z ≐ Rz(k=0) on a random state"] = up_to_phase(rz0 @ v, Z @ v)
    res["Y ≐ Rz(k=0) then X"] = up_to_phase(X @ (rz0 @ v), Y @ v)
    res["⚠ X != Z"] = not up_to_phase(X @ v, Z @ v)
    _ = zc
    return res


def main():
    rng = np.random.default_rng(20260824)
    print("=" * 88)
    print("THE PPM LEAVES AS `Circ` TERMS — validated before the Lean is written")
    print("=" * 88)
    verdicts = []

    print("\n§G  `measP P dst` vs the EXACT projector (I ± P)/2 — state, ancilla purity AND Born")
    for n in (1, 2, 3):
        alls = ["".join(t) for t in itertools.product("IXYZ", repeat=n)]
        labels = [s for s in alls if set(s) != {"I"}]
        if len(labels) > 12:
            labels = [labels[i] for i in rng.choice(len(labels), 12, replace=False)]
        inputs = [random_state(n, rng) for _ in range(4)]
        ok, tot, fails, pmax, ancmax = check_measp(n, labels, inputs)
        good = (ok == tot)
        verdicts.append(good)
        print(f"    n = {n}: {'OK   ' if good else '⚠ BAD'} {ok}/{tot} over {len(labels)} axes   "
              f"max |Born_exact - Born_circuit| = {pmax:.2e}   "
              f"max ancilla |1> amplitude = {ancmax:.2e}")
        if fails:
            print(f"      fails: {fails[:5]}")

    print("\n§H  `prepMagic sp a` from |0>")
    for k, v in check_prep().items():
        verdicts.append(v)
        print(f"    {'OK   ' if v else '⚠ BAD'} {k}")

    print("\n§I  `frameP P` — ⚠ `Circ` has no Z and no Y gate")
    for k, v in check_framep(rng).items():
        verdicts.append(v)
        print(f"    {'OK   ' if v else '⚠ BAD'} {k}")

    print("\n§J  NEGATIVE CONTROLS")
    n = 2
    labels = ["XZ", "YX", "ZZ", "XX"]
    inputs = [random_state(n, rng) for _ in range(4)]
    controls = []
    ok, tot, _, _, _ = check_measp(n, labels, inputs, drop_unbasis=True)
    controls.append(ok < tot)
    print(f"    drop the un-basis-change  → {ok}/{tot} still pass   "
          f"{'✅ FIRES' if ok < tot else '⚠ DID NOT FIRE'}")
    ok, tot, _, _, _ = check_measp(n, labels, inputs, drop_rung=0)
    controls.append(ok < tot)
    print(f"    drop one ladder rung      → {ok}/{tot} still pass   "
          f"{'✅ FIRES' if ok < tot else '⚠ DID NOT FIRE'}")
    one = np.array([0, 1], dtype=complex)
    ok, tot, _, _, _ = check_measp(n, labels, inputs, anc_state=one)
    controls.append(ok < tot)
    print(f"    ancilla starts in |1>     → {ok}/{tot} still pass   "
          f"{'✅ FIRES' if ok < tot else '⚠ DID NOT FIRE'}")
    plus = np.array([1, 1], dtype=complex) / np.sqrt(2)
    ok, tot, _, _, _ = check_measp(n, labels, inputs, anc_state=plus)
    controls.append(ok < tot)
    print(f"    ancilla starts in |+>     → {ok}/{tot} still pass   "
          f"{'✅ FIRES' if ok < tot else '⚠ DID NOT FIRE'}")
    print("    ⇒ the |0> ancilla is a PRECONDITION of the interpretation, not a detail.")

    print()
    print("=" * 88)
    if all(verdicts) and all(controls):
        print("VERDICT: ✅ ALL PASS — every PPM leaf has a `Circ` realisation that IS the operator")
        print("         it claims to be, and every negative control fires.")
        return 0
    print("VERDICT: ⚠ FAILED — see the ⚠ lines above.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
