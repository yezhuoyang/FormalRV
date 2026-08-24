#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE COMPOSITE — does the PPM pipeline's output for a WHOLE GATE act as that gate?

Every leaf has been validated separately (`validate_ppm_quarter_arm.py`,
`validate_ppm_leaf_circuits.py`).  **That is not the same as the composite being right**, and
composing MEASUREMENT BRANCHES is exactly where it could fail: each gadget splits the run in four,
the corrections exist to make the branches agree, and nothing so far has checked that they still
agree once three gadgets are chained.

    §K  `H q`   — `hRotsSym` = Z,X,Z at π/4, each replaced by `quarterRot`.  3 gadgets, 6 outcomes,
                  64 branches.  Compared against the H matrix.
    §L  `CX c t`— `cxRotsSym` = (Z⊗X), −Z, −X at π/4.  ⚠ TWO of the three are NEGATIVE, so this
                  exercises the `neg` arm inside a composite for the first time.
    §M  THE DICTIONARY ALONE — is the PRODUCT of the symbolic rotations the gate, before any
                  gadget is involved?  Separates a dictionary error from a gadget error.
    §N  NEGATIVE CONTROLS — drop a correction, drop the neg arm, reorder the rotations.

⚠ ONE ANCILLA PER GADGET.  `validate_ppm_quarter_arm.py` §E showed the site is returned unentangled,
so a fresh wire per gadget is exactly equivalent to reusing one and is far easier to read.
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
PAULI = {"I": I2, "X": X, "Y": Y, "Z": Z}
Y_PLUS = np.array([1, 1j], dtype=complex) / np.sqrt(2)

CXMAT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)


def kron(*ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def pauli_op(label):
    return kron(*[PAULI[c] for c in label])


def project(psi, label, outcome):
    P = pauli_op(label)
    proj = (np.eye(P.shape[0]) + (-1) ** outcome * P) / 2
    out = proj @ psi
    p = float(np.real(np.vdot(out, out)))
    if p < 1e-12:
        return None, 0.0
    return out / np.sqrt(p), p


def up_to_phase(a, b, tol=1e-8):
    return abs(abs(np.vdot(a, b)) - 1.0) < tol


def rot_exp(P, theta):
    return np.cos(theta) * np.eye(P.shape[0]) - 1j * np.sin(theta) * P


def random_state(n, rng):
    v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
    return v / np.linalg.norm(v)


def reduced_pure_block(psi, n_keep, n_total, tol=1e-7):
    M = psi.reshape(2 ** n_keep, 2 ** (n_total - n_keep))
    rho = M @ M.conj().T
    evals, evecs = np.linalg.eigh(rho)
    if abs(evals[-1] - 1.0) > tol:
        return None
    return evecs[:, -1]


# ── the two dictionaries, transcribed from `Descent/CoherentPPM.lean` ────────────────────────────
# `hRotsSym q`  = [ (+, 2, Z q), (+, 2, X q), (+, 2, Z q) ]
H_ROTS = [(False, "Z"), (False, "X"), (False, "Z")]
# `cxRotsSym c t` = [ (+, 2, Z c X t), (-, 2, Z c), (-, 2, X t) ]
CX_ROTS = [(False, "ZX"), (True, "ZI"), (True, "IX")]


def quarter_gadget(psi, nData, ancIdx, nTot, label, m0, m1, neg,
                   drop_c0=False, drop_c1=False, drop_neg=False):
    """`quarterRot` on ancilla wire `ancIdx` of an `nTot`-wire system.  The ancilla is |Y+> and is
    already in `psi`."""
    tag = ["I"] * (nTot - nData)
    tag[ancIdx - nData] = "Z"
    psi, p0 = project(psi, label + "".join(tag), m0)
    if psi is None:
        return None, 0.0
    tag[ancIdx - nData] = "X"
    psi, p1 = project(psi, "I" * nData + "".join(tag), m1)
    if psi is None:
        return None, 0.0
    corr = pauli_op(label + "I" * (nTot - nData))
    if m0 and not drop_c0:
        psi = corr @ psi
    if m1 and not drop_c1:
        psi = corr @ psi
    if neg and not drop_neg:
        psi = corr @ psi
    return psi, p0 * p1


def run_gate(psi_d, nData, rots, outcomes, **kw):
    """Chain one `quarterRot` per rotation, each with its own |Y+> ancilla."""
    k = len(rots)
    nTot = nData + k
    psi = psi_d
    for _ in range(k):
        psi = np.kron(psi, Y_PLUS)
    p = 1.0
    for j, (neg, lab) in enumerate(rots):
        m0, m1 = outcomes[2 * j], outcomes[2 * j + 1]
        psi, pj = quarter_gadget(psi, nData, nData + j, nTot, lab, m0, m1, neg, **kw)
        if psi is None:
            return None, 0.0
        p *= pj
    return psi, p


def check_gate(name, nData, rots, target, inputs, **kw):
    ok, tot, fails, borns = 0, 0, [], []
    k = len(rots)
    nTot = nData + k
    for psi_d in inputs:
        want = target @ psi_d
        s = 0.0
        for outcomes in itertools.product([0, 1], repeat=2 * k):
            psi, p = run_gate(psi_d, nData, rots, outcomes, **kw)
            if psi is None:
                continue
            s += p
            tot += 1
            got = reduced_pure_block(psi, nData, nTot)
            if got is not None and up_to_phase(got, want):
                ok += 1
            else:
                fails.append(outcomes)
        borns.append(s)
    return ok, tot, fails, (min(borns) if borns else 0.0), (max(borns) if borns else 0.0)


def dict_product(rots, nData):
    """The PRODUCT of the symbolic rotations — no gadgets, no measurement.  Circuit order: the
    FIRST rotation is applied first, so it is rightmost in the matrix product."""
    M = np.eye(2 ** nData, dtype=complex)
    for neg, lab in rots:
        P = pauli_op(lab)
        M = rot_exp(P, -np.pi / 4 if neg else np.pi / 4) @ M
    return M


def op_up_to_phase(A, B, tol=1e-8):
    n = A.shape[0]
    idx = np.unravel_index(np.argmax(np.abs(B)), B.shape)
    if abs(B[idx]) < 1e-12:
        return False
    ph = A[idx] / B[idx]
    return abs(abs(ph) - 1) < tol and np.allclose(A, ph * B, atol=tol)


def main():
    rng = np.random.default_rng(20260824)
    print("=" * 92)
    print("THE COMPOSITE — a whole GATE through the PPM pipeline, not one leaf at a time")
    print("=" * 92)
    verdicts, controls = [], []

    # §M first: a dictionary error and a gadget error would look identical downstream.
    print("\n§M  THE DICTIONARY ALONE — is the PRODUCT of the rotations the gate?")
    hProd = dict_product(H_ROTS, 1)
    cxProd = dict_product(CX_ROTS, 2)
    for nm, got, want in [("H  = Z(π/4);X(π/4);Z(π/4)", hProd, H),
                          ("CX = (Z⊗X)(π/4);−Z(π/4);−X(π/4)", cxProd, CXMAT)]:
        v = op_up_to_phase(got, want)
        verdicts.append(v)
        print(f"    {'OK   ' if v else '⚠ BAD'} {nm}")
    # control: a WRONG order must not also pass
    bad = dict_product([H_ROTS[1], H_ROTS[0], H_ROTS[2]], 1)
    controls.append(not op_up_to_phase(bad, H))
    print(f"    {'✅' if not op_up_to_phase(bad, H) else '⚠'} CONTROL — permuting Z,X,Z to X,Z,Z is NOT H")

    inputs1 = [random_state(1, rng) for _ in range(4)] + [
        np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex)]
    inputs2 = [random_state(2, rng) for _ in range(4)]

    print("\n§K  `H q` — three `quarterRot` gadgets, 6 outcomes, 64 branches per input")
    ok, tot, fails, blo, bhi = check_gate("H", 1, H_ROTS, H, inputs1)
    good = ok == tot and abs(blo - 1) < 1e-9 and abs(bhi - 1) < 1e-9
    verdicts.append(good)
    print(f"    {'OK   ' if good else '⚠ BAD'} {ok}/{tot} branches equal H|ψ⟩   "
          f"Born per input ∈ [{blo:.6f}, {bhi:.6f}] (want 1)")
    if fails:
        print(f"      fails: {fails[:6]}")

    print("\n§L  `CX c t` — ⚠ TWO of its three rotations are NEGATIVE")
    ok, tot, fails, blo, bhi = check_gate("CX", 2, CX_ROTS, CXMAT, inputs2)
    good = ok == tot and abs(blo - 1) < 1e-9 and abs(bhi - 1) < 1e-9
    verdicts.append(good)
    print(f"    {'OK   ' if good else '⚠ BAD'} {ok}/{tot} branches equal CX|ψ⟩   "
          f"Born per input ∈ [{blo:.6f}, {bhi:.6f}] (want 1)")
    if fails:
        print(f"      fails: {fails[:6]}")

    print("\n§N  NEGATIVE CONTROLS — each break must FAIL the check")
    for nm, kw in [("drop cond m[0]", dict(drop_c0=True)),
                   ("drop cond m[1]", dict(drop_c1=True)),
                   ("drop the neg arm", dict(drop_neg=True))]:
        ok, tot, _, _, _ = check_gate("CX", 2, CX_ROTS, CXMAT, inputs2, **kw)
        fired = ok < tot
        controls.append(fired)
        print(f"    {nm:<20} → {ok}/{tot} still pass   "
              f"{'✅ FIRES' if fired else '⚠ DID NOT FIRE'}")

    print()
    print("=" * 92)
    if all(verdicts) and all(controls):
        print("VERDICT: ✅ ALL PASS — the composite really is the gate, on EVERY outcome branch,")
        print("         for H and for CX, and every negative control fires.")
        return 0
    print("VERDICT: ⚠ FAILED — see the ⚠ lines above.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
