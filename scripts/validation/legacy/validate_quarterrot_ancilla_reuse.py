"""
validate_quarterrot_ancilla_reuse.py
────────────────────────────────────
**THE `anc` REGISTER IS NEITHER FRESHENED NOR RESET, AND THE SECOND `quarterRot` IN A GADGET
THEREFORE COMPUTES THE WRONG THING.**

    python scripts/validation/legacy/validate_quarterrot_ancilla_reuse.py

## THE DEFECT, IN ONE LINE

`ToCirc.prepCirc` lowers `prepare |Y+> -> anc[0]` to `H ; S` **on the fixed wire `ancBase + 0`**,
under its own stated `PrepFromZero` precondition (`ToCirc.lean:365` — the wire must read `|0>`).
`allocCircAt`'s `.measP` arm allocates a FRESH record slot per site; its `.prepMagic` arm

    | _, base, cm, .prepMagic sp a => (prepCirc ancBase a sp).map (fun c => (c, base, cm))

passes `base` through UNCHANGED.  So every `prepare` in a gadget targets the SAME wire, and nothing
clears it.  A `quarterRot` ENDS by measuring that wire in the X basis, leaving it in `|±>` — so from
the second `quarterRot` onward the `|0>` precondition is violated.

⚠⚠ THIS IS THE EXACT DEFECT `ToCirc.lean` §5b RECORDS AND REPAIRS **FOR THE `m` REGISTER**:
    *"the parametric layer treats `m[k]` as a reusable name, and it is right to … the ground rail
    handles that correctly: `alloc`'s `.measP` arm gives every measurement a FRESH slot."*
The sibling `anc` register has the same reusable-name discipline and got neither treatment.

## WHY THE ARTIFACT IS NOT AT FAULT

`prepare |Y+> -> anc[0]` is a RESOURCE REQUEST: in lattice surgery the previous ancilla patch was
consumed by the measurement and a fresh one is initialised.  The `.qppm` is right; the LOWERING
models a resource request as unitary gates on a persistent wire, which is only faithful the first
time.  ⇒ the fix belongs in `ToCirc`, not in the corpus text.

## WHAT THIS SCRIPT SHOWS

  1. ONE `quarterRot` from a clean ancilla realises `S` exactly            -> the gadget is correct
  2. `Z,X,Z` with the ancilla RESET between gadgets realises `H` exactly   -> the chain is correct
  3. `Z,X,Z` REUSING one wire, as `toCircFresh` emits, leaves the data
     qubit MAXIMALLY MIXED                                                -> the lowering is wrong

★ (1) and (2) are the load-bearing controls.  Without them (3) would only show "some number is
wrong" and could be blamed on the gadget design or on this script.
"""

import itertools
import numpy as np

I2 = np.eye(2)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
S2 = np.sqrt(2) / 2
H = np.array([[S2, S2], [S2, -S2]], dtype=complex)
S = np.array([[1, 0], [0, 1j]], dtype=complex)

N = 4
Q, A = 0, 1          # wire 0 is the HIGH bit, matching `pad_u`/`bitAt` (QuarterRotLift.Zhigh_eq)


def pad(w, m):
    ops = [I2, I2]
    ops[w] = m
    return np.kron(ops[0], ops[1])


PREP = pad(A, S @ H)                      # exactly `prepCirc .yState`: H then S, no reset


def projs(op):
    return {False: (np.eye(N) + op) / 2, True: (np.eye(N) - op) / 2}


PX = projs(pad(A, X))


def quarter_rot(rho, axis):
    """`prepare |Y+> -> anc[0]` ; measure P_q Z_anc ; measure X_anc ; two `when` corrections."""
    rho = PREP @ rho @ PREP.conj().T
    pz = projs(pad(Q, axis) @ pad(A, Z))
    out = np.zeros((N, N), dtype=complex)
    for b0, b1 in itertools.product([False, True], repeat=2):
        corr = pad(Q, axis) if (b0 ^ b1) else np.eye(N)
        k = corr @ PX[b1] @ pz[b0]
        out = out + k @ rho @ k.conj().T
    return out


def reset_ancilla(rho):
    """discard `anc` and re-supply |0> — what a RESOURCE REQUEST actually means."""
    r = rho.reshape(2, 2, 2, 2)
    return np.kron(np.trace(r, axis1=1, axis2=3), np.outer([1, 0], [1, 0]))


def reduced_on_data(rho):
    return np.trace(rho.reshape(2, 2, 2, 2), axis1=1, axis2=3)


def run(axes, reset):
    v = np.array([0.6 + 0.2j, -0.3 + 0.7j])
    v = v / np.linalg.norm(v)
    rho_q = np.outer(v, v.conj())
    rho = np.kron(rho_q, np.outer([1, 0], [1, 0]))     # anc starts |0>, as the contract requires
    for axis in axes:
        if reset:
            rho = reset_ancilla(rho)
        rho = quarter_rot(rho, axis)
    got = reduced_on_data(rho)
    return got / np.trace(got), rho_q


def main():
    ok = True

    got, rho_q = run([Z], reset=False)
    err1 = np.max(np.abs(got - S @ rho_q @ S.conj().T))
    print(f"1) one quarterRot, clean ancilla        : |rho_Q - S rho S^H| = {err1:.2e}")
    ok &= err1 < 1e-12

    got, rho_q = run([Z, X, Z], reset=True)
    err2 = np.max(np.abs(got - H @ rho_q @ H.conj().T))
    print(f"2) Z,X,Z with the ancilla RESET each time: |rho_Q - H rho H^H| = {err2:.2e}")
    ok &= err2 < 1e-12

    got, rho_q = run([Z, X, Z], reset=False)
    err3 = np.max(np.abs(got - H @ rho_q @ H.conj().T))
    print(f"3) Z,X,Z REUSING one wire (toCircFresh)  : |rho_Q - H rho H^H| = {err3:.2e}")
    print(f"   reduced state on the data qubit = {np.round(got, 4).tolist()}")
    ok &= err3 > 1e-3          # the defect MUST show, or this control has stopped controlling

    print()
    if ok:
        print("VERDICT: gadget correct (1), chain correct (2), LOWERING WRONG (3).")
        print("         `allocCircAt` freshens `m` slots and leaves `anc` on one wire with no reset.")
    else:
        print("⚠ a control did not behave as expected — re-derive before trusting any conclusion")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
