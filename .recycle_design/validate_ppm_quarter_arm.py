#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE THREE BRANCHES OF THE π/4 REPLACEMENT ARM THAT `validate_ppm_clifford_and_magic.py` DID NOT TEST.

That file's §6 validated the replacement for `injectT`'s π/4 arm 32/32 — but only for
`neg = False`, only for the SINGLE-QUBIT axis `Z`, and never nested inside a T-injection.
The corpus needs all three: `RotSym.neg` is set on 380 of the corpus's 1032 S-type rotations,
a `CNOT` compiles to π/4 rotations about MULTI-FACTOR axes (`Z⊗X`, …), and `injectTRot`'s
S-correction is itself a π/4 rotation that has to be expanded the same way.

    §A  general Pauli-product axis P, |Y+> ancilla, both parities, all branches
    §B  neg = True  —  the claim `exp(+iπP/4) = exp(-iπP/4)·P` up to phase
    §C  the T-INJECTION with its S-correction EXPANDED and the ancilla site REUSED
    §D  NEGATIVE CONTROLS — drop each correction, confirm the check FAILS
    §E  the REUSE precondition — is the ancilla unentangled when the site is handed back?

⚠ Written against state vectors and exact projectors only; shares no code with the stabiliser
machinery, and no code with the Lean tree.
"""
import itertools
import sys

import numpy as np

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

# ── Pauli matrices and helpers ────────────────────────────────────────────────────────────────
I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
T1 = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=complex)
PAULI = {"I": I2, "X": X, "Y": Y, "Z": Z}

Y_PLUS = np.array([1, 1j], dtype=complex) / np.sqrt(2)      # +1 eigenstate of Y
T_MAGIC = T1 @ (np.array([1, 1], dtype=complex) / np.sqrt(2))   # |T> = T|+>, NOT a stabiliser state


def kron(*ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def pauli_op(label):
    """`label` is a string like 'XZI', qubit 0 leftmost."""
    return kron(*[PAULI[c] for c in label])


def project(psi, label, outcome):
    """Exact projective measurement of the joint Pauli `label`.  `outcome` 0 = +1 eigenspace.

    ⚠ Returns None on a probability-0 branch — a branch that cannot occur must not be
    renormalised into existence."""
    P = pauli_op(label)
    proj = (np.eye(P.shape[0]) + (-1) ** outcome * P) / 2
    out = proj @ psi
    p = float(np.real(np.vdot(out, out)))
    if p < 1e-12:
        return None, 0.0
    return out / np.sqrt(p), p


def up_to_phase(a, b, tol=1e-9):
    return abs(abs(np.vdot(a, b)) - 1.0) < tol


def rel_phase(a, b):
    """The phase by which `a` differs from `b` (both unit, parallel).  Reported, never assumed."""
    z = np.vdot(b, a)
    return float(np.angle(z))


def reduced_pure_block(psi, n_keep, n_total, tol=1e-8):
    """The joint state of the FIRST `n_keep` qubits, assuming they are unentangled from the rest.

    ⚠ Returns None when they are not — the caller must treat that as a failure, not renormalise.
    This is the multi-qubit generalisation the original file's single-qubit `reduced_pure` lacked."""
    M = psi.reshape(2 ** n_keep, 2 ** (n_total - n_keep))
    rho = M @ M.conj().T
    evals, evecs = np.linalg.eigh(rho)
    if abs(evals[-1] - 1.0) > tol:
        return None
    return evecs[:, -1]


def rot_exp(P, theta):
    """exp(-i·theta·P) for a Hermitian Pauli product P (P² = I), so cos - i sin P is exact."""
    return np.cos(theta) * np.eye(P.shape[0]) - 1j * np.sin(theta) * P


def random_state(n, rng):
    v = rng.normal(size=2 ** n) + 1j * rng.normal(size=2 ** n)
    return v / np.linalg.norm(v)


def pauli_labels(n, rng, k):
    """`k` random NON-IDENTITY Pauli labels on `n` qubits, plus every weight-n one when small."""
    alls = ["".join(t) for t in itertools.product("IXYZ", repeat=n)]
    alls = [s for s in alls if set(s) != {"I"}]
    if len(alls) <= k:
        return alls
    idx = rng.choice(len(alls), size=k, replace=False)
    return [alls[i] for i in idx]


# ── §A / §B  THE REPLACEMENT ARM AT A GENERAL AXIS, BOTH SIGNS ────────────────────────────────
def quarter_arm(psi_d, n, label, m0, m1, neg, corrections=(True, True, True)):
    """`injectT`'s REPLACEMENT π/4 arm, exactly as it will be emitted:

        measP (P ++ [anc .z]) -> m[0]
        measP [anc .x]        -> m[1]
        cond m[0] (frameP P)
        cond m[1] (frameP P)
        (if neg) frameP P

    `corrections` switches the three corrections off one at a time — that is §D's control.
    The ancilla is the LAST qubit and starts in |Y+>."""
    c0, c1, cneg = corrections
    psi = np.kron(psi_d, Y_PLUS)
    psi, p0 = project(psi, label + "Z", m0)
    if psi is None:
        return None, 0.0
    psi, p1 = project(psi, "I" * n + "X", m1)
    if psi is None:
        return None, 0.0
    corr = pauli_op(label + "I")
    if m0 and c0:
        psi = corr @ psi
    if m1 and c1:
        psi = corr @ psi
    if neg and cneg:
        psi = corr @ psi
    return psi, p0 * p1


def check_quarter_arm(n, labels, inputs, neg, corrections=(True, True, True)):
    """Does the arm implement exp(∓iπP/4) on EVERY branch, at EVERY axis?  Reports the Born sum
    and the spread of per-branch phases as well as the pass count."""
    ok, tot_cases, fails, borns, phases = 0, 0, [], [], []
    for label in labels:
        P = pauli_op(label)
        # neg = False is the π/4 rotation; neg = True is its inverse.
        want_op = rot_exp(P, -np.pi / 4) if neg else rot_exp(P, np.pi / 4)
        for psi_d in inputs:
            want = want_op @ psi_d
            s = 0.0
            for m0, m1 in itertools.product([0, 1], repeat=2):
                psi, p = quarter_arm(psi_d, n, label, m0, m1, neg, corrections)
                if psi is None:
                    continue
                s += p
                tot_cases += 1
                got = reduced_pure_block(psi, n, n + 1)
                if got is not None and up_to_phase(got, want):
                    ok += 1
                    phases.append(rel_phase(got, want))
                else:
                    fails.append((label, m0, m1))
            borns.append(s)
    return ok, tot_cases, fails, (min(borns) if borns else 0.0), (max(borns) if borns else 0.0), phases


# ── §C  THE T-INJECTION, S-CORRECTION EXPANDED, ANCILLA SITE REUSED ───────────────────────────
def t_inject_expanded(psi_d, n, label, m0, m1, m2, m3, corrections=(True, True, True, True)):
    """`injectTRot` with its `frameC` S-correction REPLACED by the §A block, in the order that
    lets ONE ancilla site serve both:

        prepMagic |T> anc                      the site is drawn
        measP (P ++ [anc .z]) -> m[0]
        measP [anc .x]        -> m[1]          ← MOVED UP; this is what FREES the site
        cond m[1] (frameP P)                   the Pauli byproduct
        cond m[0] (                            the S-correction, now a gadget on the freed site
            prepMagic |Y+> anc
            measP (P ++ [anc .z]) -> m[2]
            measP [anc .x]        -> m[3]
            cond m[2] (frameP P)
            cond m[3] (frameP P) )

    ⚠ THE REORDER IS THE ONLY NEW CLAIM.  `measP [anc .x]` acts on the ancilla alone and the
    S-correction on the data alone, so they commute on disjoint support; and the two data-side
    corrections are both generated by P, so they commute with each other.  This function tests
    the claim rather than restating it.

    ⚠ Modelled with a SECOND ancilla wire, which is exact iff the first is unentangled when the
    site is handed back — §E checks precisely that.
    """
    cB, cS0, cS1, cRun = corrections
    corr = pauli_op(label + "II")
    # qubits: [data (n)] [anc1] [anc2]
    psi = np.kron(np.kron(psi_d, T_MAGIC), Y_PLUS)
    psi, p0 = project(psi, label + "ZI", m0)
    if psi is None:
        return None, 0.0
    psi, p1 = project(psi, "I" * n + "XI", m1)
    if psi is None:
        return None, 0.0
    if m1 and cB:
        psi = corr @ psi
    p = p0 * p1
    if m0 and cRun:
        psi, p2 = project(psi, label + "IZ", m2)
        if psi is None:
            return None, 0.0
        psi, p3 = project(psi, "I" * n + "IX", m3)
        if psi is None:
            return None, 0.0
        p *= p2 * p3
        if m2 and cS0:
            psi = corr @ psi
        if m3 and cS1:
            psi = corr @ psi
    return psi, p


def check_t_inject_expanded(n, labels, inputs, corrections=(True, True, True, True)):
    """Does the whole expanded injection equal exp(-iπP/8) — the π/8 rotation — on every branch?"""
    ok, tot_cases, fails, borns = 0, 0, [], []
    for label in labels:
        P = pauli_op(label)
        want_op = rot_exp(P, np.pi / 8)
        for psi_d in inputs:
            want = want_op @ psi_d
            s = 0.0
            for m0, m1 in itertools.product([0, 1], repeat=2):
                # ⚠ when m0 = 0 the inner block does not run, so its outcomes are not free
                # variables — enumerating them anyway would count the same branch four times
                # and inflate the Born sum.  This is the mistake §"test EVERY branch" warns about
                # in the other direction.
                inner = list(itertools.product([0, 1], repeat=2)) if m0 else [(0, 0)]
                for m2, m3 in inner:
                    psi, p = t_inject_expanded(psi_d, n, label, m0, m1, m2, m3, corrections)
                    if psi is None:
                        continue
                    s += p
                    tot_cases += 1
                    got = reduced_pure_block(psi, n, n + 2)
                    if got is not None and up_to_phase(got, want):
                        ok += 1
                    else:
                        fails.append((label, m0, m1, m2, m3))
            borns.append(s)
    return ok, tot_cases, fails, (min(borns) if borns else 0.0), (max(borns) if borns else 0.0)


# ── §F  THE **NEGATIVE** π/8 ROTATION — does `injectTRot` implement T† at all? ────────────────
def t_inject_signed(psi_d, n, label, m0, m1, m2, m3, m4, m5, neg, shape):
    """`shape` selects which emitter is being tested.

    'current'  — what `injectTRot` emits TODAY: `|T>` is prepared whatever the sign, and `r.neg`
                 enters ONLY as the sign of the S-correction, `cond m[0] (frameC ⟨neg,2,P⟩)`.
    'fixed'    — the positive injection (which yields exp(-iπP/8) on every branch) followed by an
                 UNCONDITIONAL S† when `neg`, since exp(-iπP/8)·exp(+iπP/4) = exp(+iπP/8).

    Both S-corrections are expanded into the validated |Y+> gadget, so this also re-tests §C.
    """
    corr = pauli_op(label + "III")           # data ++ anc1 ++ anc2 ++ anc3
    nD = n

    def quarter(psi, p, mm0, mm1, qneg, anc_ix):
        """The §A block on ancilla wire `anc_ix` (0-based among the three ancillas)."""
        tag = ["I", "I", "I"]
        tag[anc_ix] = "Z"
        psi, pa = project(psi, label + "".join(tag), mm0)
        if psi is None:
            return None, 0.0
        tag[anc_ix] = "X"
        psi, pb = project(psi, "I" * nD + "".join(tag), mm1)
        if psi is None:
            return None, 0.0
        if mm0:
            psi = corr @ psi
        if mm1:
            psi = corr @ psi
        if qneg:
            psi = corr @ psi
        return psi, p * pa * pb

    # wires: [data] [anc1 = |T>] [anc2 = |Y+> for the S-correction] [anc3 = |Y+> for the S†]
    psi = np.kron(np.kron(np.kron(psi_d, T_MAGIC), Y_PLUS), Y_PLUS)
    psi, p0 = project(psi, label + "ZII", m0)
    if psi is None:
        return None, 0.0
    psi, p1 = project(psi, "I" * nD + "XII", m1)
    if psi is None:
        return None, 0.0
    if m1:
        psi = corr @ psi
    p = p0 * p1
    if shape == "current":
        # the S-correction carries the SIGN and fires on m[0] only
        if m0:
            psi, p = quarter(psi, p, m2, m3, neg, 1)
    else:
        # positive injection …
        if m0:
            psi, p = quarter(psi, p, m2, m3, False, 1)
        if psi is None:
            return None, 0.0
        # … then an UNCONDITIONAL S† when the rotation is negative
        if neg:
            psi, p = quarter(psi, p, m4, m5, True, 2)
    if psi is None:
        return None, 0.0
    return psi, p


def check_t_inject_signed(n, labels, inputs, neg, shape):
    ok, tot, fails, borns = 0, 0, [], []
    for label in labels:
        P = pauli_op(label)
        want_op = rot_exp(P, -np.pi / 8) if neg else rot_exp(P, np.pi / 8)
        for psi_d in inputs:
            want = want_op @ psi_d
            s = 0.0
            for m0, m1 in itertools.product([0, 1], repeat=2):
                inner = list(itertools.product([0, 1], repeat=2)) if m0 else [(0, 0)]
                for m2, m3 in inner:
                    outer = (list(itertools.product([0, 1], repeat=2))
                             if (neg and shape == "fixed") else [(0, 0)])
                    for m4, m5 in outer:
                        psi, p = t_inject_signed(psi_d, n, label, m0, m1, m2, m3, m4, m5,
                                                 neg, shape)
                        if psi is None:
                            continue
                        s += p
                        tot += 1
                        got = reduced_pure_block(psi, n, n + 3)
                        if got is not None and up_to_phase(got, want):
                            ok += 1
                        else:
                            fails.append((label, m0, m1, m2, m3, m4, m5))
            borns.append(s)
    return ok, tot, fails, (min(borns) if borns else 0.0), (max(borns) if borns else 0.0)


# ── §E  IS THE SITE ACTUALLY FREE WHEN IT IS HANDED BACK? ─────────────────────────────────────
def check_site_is_free(n, labels, inputs):
    """After `measP [anc .x]`, is the ancilla unentangled from the data?

    ⚠ THIS IS THE PRECONDITION FOR REUSING ONE SITE, and it is the thing a two-wire model
    silently assumes.  If it fails, the S-correction gadget must get its OWN site and the
    `anc[0,1)` range in every `ppmRot` is wrong."""
    worst = 0.0
    bad = []
    for label in labels:
        for psi_d in inputs:
            for m0, m1 in itertools.product([0, 1], repeat=2):
                psi = np.kron(psi_d, T_MAGIC)
                psi, p0 = project(psi, label + "Z", m0)
                if psi is None:
                    continue
                psi, p1 = project(psi, "I" * n + "X", m1)
                if psi is None:
                    continue
                # entanglement across the data | ancilla cut
                M = psi.reshape(2 ** n, 2)
                rho = M @ M.conj().T
                evals = np.linalg.eigvalsh(rho)
                defect = abs(evals[-1] - 1.0)
                worst = max(worst, defect)
                if defect > 1e-8:
                    bad.append((label, m0, m1, defect))
    return worst, bad


# ── main ──────────────────────────────────────────────────────────────────────────────────────
def main():
    rng = np.random.default_rng(20260823)
    print("=" * 90)
    print("THE π/4 REPLACEMENT ARM — the three branches §6 of the other validator did NOT cover")
    print("=" * 90)

    verdicts = []

    for n in (1, 2, 3):
        labels = pauli_labels(n, rng, 8)
        inputs = [random_state(n, rng) for _ in range(4)]
        if n == 1:
            inputs += [np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex),
                       np.array([1, 1], dtype=complex) / np.sqrt(2)]

        # §A  neg = False
        ok, tot, fails, blo, bhi, ph = check_quarter_arm(n, labels, inputs, neg=False)
        good = (ok == tot and not fails and abs(blo - 1) < 1e-9 and abs(bhi - 1) < 1e-9)
        verdicts.append(good)
        print(f"\n§A  n = {n} data qubits, {len(labels)} axes, neg = False")
        print(f"    {'OK   ' if good else '⚠ BAD'} {ok}/{tot} branches equal exp(-iπP/4)|ψ⟩   "
              f"Born per input ∈ [{blo:.6f}, {bhi:.6f}] (want 1)")
        if ph:
            print(f"    per-branch phase spread: {max(ph) - min(ph):.4f} rad — ⚠ nonzero is FINE, "
                  f"the branches are classically distinguished by m[0], m[1]")
        if fails:
            print(f"    fails: {fails[:6]}")

        # §B  neg = True
        ok, tot, fails, blo, bhi, _ = check_quarter_arm(n, labels, inputs, neg=True)
        good = (ok == tot and not fails and abs(blo - 1) < 1e-9 and abs(bhi - 1) < 1e-9)
        verdicts.append(good)
        print(f"§B  n = {n}, neg = True  (the claim exp(+iπP/4) ≐ exp(-iπP/4)·P)")
        print(f"    {'OK   ' if good else '⚠ BAD'} {ok}/{tot} branches equal exp(+iπP/4)|ψ⟩   "
              f"Born per input ∈ [{blo:.6f}, {bhi:.6f}] (want 1)")
        if fails:
            print(f"    fails: {fails[:6]}")

    # §C  the T-injection with the S-correction expanded
    print()
    for n in (1, 2):
        labels = pauli_labels(n, rng, 6)
        inputs = [random_state(n, rng) for _ in range(4)]
        ok, tot, fails, blo, bhi = check_t_inject_expanded(n, labels, inputs)
        good = (ok == tot and not fails and abs(blo - 1) < 1e-9 and abs(bhi - 1) < 1e-9)
        verdicts.append(good)
        print(f"§C  n = {n} — T-INJECTION, S-correction EXPANDED, one ancilla site reused")
        print(f"    {'OK   ' if good else '⚠ BAD'} {ok}/{tot} branches equal exp(-iπP/8)|ψ⟩   "
              f"Born per input ∈ [{blo:.6f}, {bhi:.6f}] (want 1)")
        if fails:
            print(f"    fails: {fails[:6]}")

    # §F  the SIGNED π/8 injection — current emitter vs the fix
    print()
    n = 1
    labels = pauli_labels(n, rng, 3)
    inputs = [random_state(n, rng) for _ in range(4)]
    print("§F  the π/8 rotation AT BOTH SIGNS — `injectTRot` prepares |T> either way")
    for neg in (False, True):
        for shape in ("current", "fixed"):
            ok, tot, fails, blo, bhi = check_t_inject_signed(n, labels, inputs, neg, shape)
            good = (ok == tot and abs(blo - 1) < 1e-9 and abs(bhi - 1) < 1e-9)
            tgt = "exp(+iπP/8) = T†" if neg else "exp(-iπP/8) = T"
            print(f"    neg = {str(neg):<5} shape = {shape:<8} "
                  f"{'OK   ' if good else '⚠ WRONG'} {ok}/{tot} branches equal {tgt}   "
                  f"Born ∈ [{blo:.6f}, {bhi:.6f}]")
            # ⚠ ONLY the `fixed` shape is required to pass; `current` is the thing under test.
            if shape == "fixed":
                verdicts.append(good)
            elif neg and good:
                print("      ⚠⚠ the CURRENT shape passed at neg = True — re-read this section, "
                      "the defect claim would be WRONG")

    # §E  the reuse precondition
    print()
    labels = pauli_labels(2, rng, 6)
    inputs = [random_state(2, rng) for _ in range(4)]
    worst, bad = check_site_is_free(2, labels, inputs)
    good = not bad
    verdicts.append(good)
    print(f"§E  is the ancilla site FREE (unentangled) after `measP [anc .x]`?")
    print(f"    {'OK   ' if good else '⚠ BAD'} worst entanglement defect {worst:.2e} over "
          f"{len(labels) * len(inputs) * 4} branches (want 0)")
    print(f"    ⇒ the site may be handed back, so ONE `anc` site serves the injection AND its "
          f"S-correction.")

    # §D  negative controls — each correction dropped in turn
    print()
    n = 2
    labels = pauli_labels(n, rng, 6)
    inputs = [random_state(n, rng) for _ in range(4)]
    controls = []
    for i, nm in enumerate(["cond m[0] frameP", "cond m[1] frameP", "the neg frameP"]):
        corr = [True, True, True]
        corr[i] = False
        ok, tot, fails, _, _, _ = check_quarter_arm(n, labels, inputs,
                                                    neg=(i == 2), corrections=tuple(corr))
        fired = ok < tot
        controls.append(fired)
        print(f"§D  drop {nm:<20} → {ok}/{tot} still pass   "
              f"{'✅ control FIRES' if fired else '⚠ CONTROL DID NOT FIRE'}")
    for i, nm in enumerate(["the byproduct frameP", "inner cond m[2]", "inner cond m[3]",
                            "the whole S-correction"]):
        corr = [True, True, True, True]
        corr[i] = False
        ok, tot, fails, _, _ = check_t_inject_expanded(n, labels, inputs, tuple(corr))
        fired = ok < tot
        controls.append(fired)
        print(f"§D  drop {nm:<20} → {ok}/{tot} still pass   "
              f"{'✅ control FIRES' if fired else '⚠ CONTROL DID NOT FIRE'}")

    print()
    print("=" * 90)
    if all(verdicts) and all(controls):
        print("VERDICT: ✅ ALL PASS — general axis, both signs, nested in T-injection, site reuse "
              "legal,\n         and every negative control fires.")
        return 0
    print("VERDICT: ⚠ FAILED — see the ⚠ lines above.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
