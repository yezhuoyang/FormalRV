#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""**IS `prepare |Y+>` THE RIGHT RESOURCE STATE — and is it legitimate not to charge it as magic?**

    PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_resource_states.py

The corpus prepares exactly two ancilla species: `|Y+>` for a π/4 rotation and `|T>` for π/8.
That is the standard Pauli-based-computation hierarchy (π/2 = frame update, free; π/4 = |Y>;
π/8 = |T>), but "standard" is not evidence.  This file checks the four things that would have to
be true for it to be right, and the one thing that is a POLICY rather than a fact.

  §A  `|Y+>` IS WHAT `H;S|0>` PRODUCES, and it is the +1 eigenstate of Y.
  §B  THE GADGET WITH `|Y+>` IS exp(-iπP/4), on all four outcome branches, at multi-factor axes.
  §C  THE EXTRA UNCONDITIONAL `frame P` IS THE NEGATIVE ROTATION — `cxRotsSym` emits two negative
      π/4 rotations per CX, and the artifact implements them by appending one `frame P`.
  §D  ⚠ NEGATIVE CONTROL — SUBSTITUTE A DIFFERENT ANCILLA.  If `|0>`, `|+>`, `|Y->` or `|T>` also
      worked, the choice of `|Y+>` would carry no content.  Each must BREAK the gadget.
  §E  `|Y+>` IS A STABILISER STATE, which is why `isMagic .yState = false` is sound as an
      ALGORITHMIC cost model.  ⚠ AND WHY THAT IS NOT THE WHOLE STORY AT THE PHYSICAL LAYER.
"""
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
T = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=complex)
PAULI = {"I": I2, "X": X, "Y": Y, "Z": Z}
RESULTS = []


def rec(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(f"    {'OK  ' if ok else 'FAIL'}  {name}{('   ' + detail) if detail else ''}")
    return ok


def kron(*ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def op(label):
    return kron(*[PAULI[c] for c in label])


def rot(P, theta):
    """exp(-i θ P) for P with P^2 = I."""
    return np.cos(theta) * np.eye(P.shape[0]) - 1j * np.sin(theta) * P


def proportional(a, b, tol=1e-9):
    """Equal up to a GLOBAL PHASE — which is all a gadget can promise."""
    na, nb = np.linalg.norm(a), np.linalg.norm(b)
    if na < tol or nb < tol:
        return na < tol and nb < tol
    return abs(abs(np.vdot(a / na, b / nb)) - 1.0) < 1e-8


# ─────────────────────────────────────────────────────────────────────────────
# The gadget, exactly as the artifact spells it
# ─────────────────────────────────────────────────────────────────────────────

def gadget(psi, label, anc_state, extra_P=False):
    """`prepare anc ; measure P(x)Z_anc -> m0 ; measure X_anc -> m1 ; correct on m0 XOR m1`.

    Returns {(m0, m1): (weight, data_state)} over the four branches.
    ⚠ The correction is applied when `m0 ^ m1 == 1` — which is what the artifact's TWO separate
    `when m[0]: frame P` / `when m[1]: frame P` blocks compute, since applying P twice is the
    identity.  Reading those two blocks as "correct on m0 OR m1" would be a different gadget.
    """
    n = len(label)
    P = op(label)
    full = np.kron(psi, anc_state)
    PZ = np.kron(P, Z)
    IX = np.kron(np.eye(2 ** n), X)
    eye = np.eye(2 ** (n + 1))
    out = {}
    for m0 in (0, 1):
        v0 = ((eye + (-1) ** m0 * PZ) / 2) @ full
        w0 = float(np.real(np.vdot(v0, v0)))
        if w0 < 1e-12:
            continue
        v0 = v0 / np.sqrt(w0)
        for m1 in (0, 1):
            v1 = ((eye + (-1) ** m1 * IX) / 2) @ v0
            w1 = float(np.real(np.vdot(v1, v1)))
            if w1 < 1e-12:
                continue
            v1 = v1 / np.sqrt(w1)
            # the ancilla is now unentangled and in an X eigenstate; read the data block off
            blk = v1.reshape(2 ** n, 2)
            col = blk[:, 0] if np.linalg.norm(blk[:, 0]) > 1e-9 else blk[:, 1]
            data = col / np.linalg.norm(col)
            if (m0 ^ m1) == 1:
                data = P @ data
            if extra_P:
                data = P @ data
            out[(m0, m1)] = (w0 * w1, data)
    return out


AXES = ["Z", "X", "Y", "ZX", "XY", "ZXZ", "ZXY"]
YPLUS = S @ H @ np.array([1, 0], dtype=complex)


def rand_state(n, seed):
    rng = np.random.default_rng(seed)
    v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
    return v / np.linalg.norm(v)


def main():
    print("=" * 78)
    print("IS `prepare |Y+>` THE RIGHT RESOURCE STATE FOR A π/4 ROTATION?")
    print("=" * 78)

    # ── §A ────────────────────────────────────────────────────────────────
    print("\n(A)  `|Y+>` is what `H;S|0>` builds, and it is the +1 eigenstate of Y")
    rec("H;S|0> == (|0> + i|1>)/sqrt(2)",
        proportional(YPLUS, np.array([1, 1j]) / np.sqrt(2)))
    rec("Y |Y+> == +1 |Y+>", np.allclose(Y @ YPLUS, YPLUS))
    rec("|Y+> is NOT an eigenstate of X or Z (so it is a genuine third basis)",
        not proportional(X @ YPLUS, YPLUS) and not proportional(Z @ YPLUS, YPLUS))

    # ── §B ────────────────────────────────────────────────────────────────
    print("\n(B)  the gadget with `|Y+>` IS exp(-iπP/4), on every branch, at every axis")
    allok, nb = True, 0
    for lab in AXES:
        n = len(lab)
        want_op = rot(op(lab), np.pi / 4)
        for seed in range(4):
            psi = rand_state(n, seed)
            want = want_op @ psi
            for (m0, m1), (w, got) in gadget(psi, lab, YPLUS).items():
                nb += 1
                if not proportional(got, want):
                    allok = False
                    rec(f"axis {lab} branch ({m0},{m1})", False)
    rec(f"exp(-iπP/4) on all {nb} (axis, state, branch) combinations, axes {AXES}", allok)

    # ── §C ────────────────────────────────────────────────────────────────
    print("\n(C)  the extra unconditional `frame P` IS the NEGATIVE rotation")
    print("     (`cxRotsSym` emits (Z(x)X), -Z, -X at π/4 — two of the three are negative, so")
    print("      every CX in the corpus depends on this)")
    allok, nb = True, 0
    for lab in AXES:
        n = len(lab)
        want_op = rot(op(lab), -np.pi / 4)
        for seed in range(4):
            psi = rand_state(n, seed)
            want = want_op @ psi
            for (m0, m1), (w, got) in gadget(psi, lab, YPLUS, extra_P=True).items():
                nb += 1
                if not proportional(got, want):
                    allok = False
                    rec(f"axis {lab} branch ({m0},{m1}) [negative]", False)
    rec(f"exp(+iπP/4) on all {nb} combinations once one `frame P` is appended", allok)

    # ── §D ────────────────────────────────────────────────────────────────
    print("\n(D)  ⚠ NEGATIVE CONTROLS — the ancilla species is LOAD-BEARING")
    others = {
        "|0>":  np.array([1, 0], dtype=complex),
        "|+>":  H @ np.array([1, 0], dtype=complex),
        "|Y->": np.array([1, -1j], dtype=complex) / np.sqrt(2),
        "|T>":  T @ H @ np.array([1, 0], dtype=complex),
    }
    for nm, anc in others.items():
        broke = False
        for lab in ("Z", "ZX"):
            n = len(lab)
            want_op = rot(op(lab), np.pi / 4)
            psi = rand_state(n, 7)
            want = want_op @ psi
            br = gadget(psi, lab, anc)
            if not br or any(not proportional(g, want) for _, (w, g) in br.items()):
                broke = True
        rec(f"substituting {nm} for |Y+> BREAKS the gadget", broke)

    # ── §E ────────────────────────────────────────────────────────────────
    print("\n(E)  `|Y+>` is a STABILISER state — why `isMagic .yState = false` is sound")
    #   A pure state is a stabiliser state iff it is stabilised by a maximal abelian subgroup of
    #   the Pauli group.  For one qubit: iff it is a +/-1 eigenstate of X, Y or Z.
    stab = any(proportional(M @ YPLUS, YPLUS) for M in (X, Y, Z))
    rec("|Y+> is stabilised by a Pauli (namely Y) ⇒ a stabiliser state", stab)
    tstate = T @ H @ np.array([1, 0], dtype=complex)
    rec("|T> is stabilised by NO Pauli ⇒ genuinely magic",
        not any(proportional(M @ tstate, tstate) for M in (X, Y, Z)))

    print("\n" + "=" * 78)
    bad = [r for r in RESULTS if not r[1]]
    if bad:
        print(f"VERDICT: {len(bad)} FAILURE(S)")
        for nm, _ in bad[:15]:
            print("    " + nm)
        return 1
    print("VERDICT: ALL PASS — `|Y+>` is the correct π/4 resource, the appended `frame P` is the")
    print("         negative rotation, every substitute ancilla breaks it, and `|Y+>` is a")
    print("         stabiliser state while `|T>` is not.")
    print("")
    print("⚠⚠ ONE CAVEAT, AND IT IS A COST-MODEL CAVEAT, NOT A SEMANTIC ONE.  §E justifies")
    print("   `isMagic .yState = false` at the ALGORITHMIC layer: |Y+> is Clifford-preparable, so")
    print("   charging it as magic would roughly triple every T count for no reason.  It does NOT")
    print("   follow that |Y+> is free in a SURFACE CODE: |Y> is not transversally preparable")
    print("   there, and a real factory needs either Y-state distillation or an in-place Y-basis")
    print("   construction.  Both are far cheaper than T distillation and a |Y> can be catalytic")
    print("   (returned unconsumed), which is why the policy is defensible — but a `magicT` count")
    print("   from this corpus is a count of T STATES, not a physical resource estimate.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
