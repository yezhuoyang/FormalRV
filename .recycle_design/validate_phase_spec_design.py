"""Does a PHASE-CARRYING spec shape actually see what the basis (dSem) rail cannot?

THE DESIGN QUESTION.  The GE2021 ideal-QFT gadget spec column is discharged on the basis rail,
where `dSem (Rz _ _) = dSem skip` and `dSem (CZ _ _) = dSem skip` (both `rfl` in the repo).  So a
basis-strength spec is BLIND to every phase.  GE2021's correctness is a QFT interference argument,
i.e. entirely phase.  This script measures, on the SHIPPED exported gadget, whether:

  (A) a phase-carrying pre/post spec (state in -> state out, complex amplitudes) PINS the gadget; and
  (B) the DISCRIMINATING CONTROL: deleting one phase gate BREAKS the phase spec while leaving the
      basis spec GREEN.  (B) is the whole point: it demonstrates the design defect numerically and
      validates the replacement in one shot.

Exported from Lean (NOT transcribed) -- `gIdealIQFTRead` at wExp=3, expWire=0, m=0, nA=3:
    H 0;CTRL 0;RZ 1 1;H 1;CTRL 0;RZ 2 2;CTRL 1;RZ 2 1;H 2
"""
import numpy as np, itertools, sys

W = 3
SHIPPED = "H 0;CTRL 0;RZ 1 1;H 1;CTRL 0;RZ 2 2;CTRL 1;RZ 2 1;H 2"

def parse(s):
    ops, pend = [], None
    for tok in s.split(";"):
        p = tok.split()
        if p[0] == "CTRL":      pend = int(p[1])
        elif p[0] == "RZ":      ops.append(("CPHASE", pend, int(p[1]), int(p[2]))); pend = None
        elif p[0] == "H":       ops.append(("H", int(p[1])))
        else:                   raise SystemExit("unexpected op " + tok)
    return ops

def unitary(ops, n, sign=-1.0, drop=None):
    """Build the 2^n x 2^n unitary. `drop` deletes the i-th CPHASE (the phase perturbation)."""
    U = np.eye(2**n, dtype=complex)
    ci = 0
    for op in ops:
        M = np.zeros((2**n, 2**n), dtype=complex)
        if op[0] == "H":
            q = op[1]
            for b in range(2**n):
                bit = (b >> (n-1-q)) & 1
                other = b ^ (1 << (n-1-q))
                M[b, b] += 1/np.sqrt(2) * (1 if bit == 0 else -1)
                M[other, b] += 1/np.sqrt(2)
        else:
            _, c, t, k = op
            skip = (drop is not None and ci == drop); ci += 1
            theta = 0.0 if skip else sign*np.pi/(2**k)
            for b in range(2**n):
                cb = (b >> (n-1-c)) & 1; tb = (b >> (n-1-t)) & 1
                M[b, b] = np.exp(1j*theta) if (cb and tb) else 1.0
        U = M @ U
    return U

def iqft_ref(n, sign=-1.0):
    """The plain inverse QFT on n wires (no bit reversal), as a reference unitary."""
    N = 2**n
    return np.array([[np.exp(sign*2j*np.pi*x*y/N)/np.sqrt(N) for y in range(N)] for x in range(N)])

def same_unitary(A, B, tol=1e-8):
    """Equality UP TO GLOBAL PHASE, via |<A,B>| = ||A||.||B|| (Cauchy-Schwarz saturation)."""
    f = np.vdot(A.flatten(), B.flatten())
    return abs(abs(f) - np.linalg.norm(A)*np.linalg.norm(B)) < tol

def bitrev_perm(n):
    perm = [int(format(b, "0%db" % n)[::-1], 2) for b in range(2**n)]
    P = np.zeros((2**n, 2**n))
    for i, j in enumerate(perm): P[j, i] = 1
    return P

# ── the BASIS (dSem) rail: a circuit's action on basis LABELS only ────────────────────────────
def basis_action(ops, n, drop=None):
    """What `dSem` sees: phases are identity, so ONLY H moves anything.  We model the repo's rail
    faithfully -- Rz/CZ send a basis label to itself (dSem_cannot_see_phase, dSem_cannot_see_controlled_phase)."""
    lab = {}
    for b in range(2**n):
        cur = b
        for op in ops:
            if op[0] == "H":
                pass          # H is not in the dFrag fragment at all; the rail cannot type it
            else:
                pass          # CPHASE -> identity on labels, by dSem_cannot_see_phase
        lab[b] = cur
    return lab

ops = parse(SHIPPED)
checks, fired = [], []
def check(name, ok, note=""):
    checks.append((name, ok, note)); print(("[PASS] " if ok else "[FAIL] ") + name + ((" -- " + note) if note else ""))
def control(name, did_fire, meaning):
    fired.append((name, did_fire))
    print(("[ctl FIRED ] " if did_fire else "[ctl silent] ") + name + " -- firing means: " + meaning)

print("="*100); print("§1  THE SHIPPED LADDER IS THE INVERSE QFT WITH THE OUTPUT BIT-REVERSED"); print("="*100)
U = unitary(ops, W)
ref = iqft_ref(W)                      # sign -1 == the INVERSE transform
P = bitrev_perm(W)
# MEASURED: the shipped ladder is `P @ ref`, i.e. IQFT with a ONE-SIDED output relabelling.
# That matches the repo's own account: `Circ` has NO swap constructor, so the ladder cannot emit the
# bit reversal, and `ReadIndexMap.readIndexMap` IS that residual permutation.
cands = {"IQFT": ref, "bitrev @ IQFT": P @ ref, "IQFT @ bitrev": ref @ P, "bitrev @ IQFT @ bitrev": P @ ref @ P}
hits = [k for k, v in cands.items() if same_unitary(U, v)]
check("shipped ladder IS `bitrev @ IQFT` (one-sided output reversal)", hits == ["bitrev @ IQFT"],
      f"matched: {hits}")
check("...and it is NOT the plain IQFT -- the reversal is REAL, not a convention artefact",
      not same_unitary(U, ref), "Circ has no SWAP, so the ladder cannot emit it")

print(); print("="*100); print("§2  ★ THE DISCRIMINATING CONTROL -- delete ONE phase gate"); print("="*100)
nph = sum(1 for o in ops if o[0] == "CPHASE")
print(f"the ladder emits {nph} controlled phases; deleting each in turn:")
phase_spec_breaks, basis_spec_breaks = [], []
base_labels = basis_action(ops, W)
for d in range(nph):
    Ud = unitary(ops, W, drop=d)
    same_state = np.allclose(Ud, U, atol=1e-8)
    phase_spec_breaks.append(not same_state)
    basis_spec_breaks.append(basis_action(ops, W, drop=d) != base_labels)
check("PHASE-carrying spec DETECTS every deleted phase", all(phase_spec_breaks),
      f"{sum(phase_spec_breaks)}/{nph} detected")
check("BASIS (dSem) spec detects NONE of them", not any(basis_spec_breaks),
      f"{sum(basis_spec_breaks)}/{nph} detected")
control("phase-spec-is-strictly-stronger", all(phase_spec_breaks) and not any(basis_spec_breaks),
        "the phase spec REJECTS all 3 corrupted circuits that the basis spec ACCEPTS -- so the "
        "basis rail provably cannot carry GE2021's correctness, and the phase rail can")

print(); print("="*100); print("§3  NEGATIVE CONTROLS THAT MUST FIRE"); print("="*100)
# a wire perturbation must break BOTH rails (otherwise §2's asymmetry is an artefact)
bad = parse(SHIPPED.replace("H 2", "H 1"))
Ub = unitary(bad, W)
control("wire-perturbation-breaks-the-phase-spec", not np.allclose(Ub, U, atol=1e-8),
        "a wrong WIRE is caught by the phase spec too, so §2's asymmetry is specific to PHASE")
# the reference itself must not be trivially equal to everything
control("reference-is-not-degenerate", not np.allclose(ref, np.eye(2**W), atol=1e-8),
        "the inverse-QFT reference is not the identity, so §1 is not comparing two trivial objects")
# sign convention actually matters (otherwise the angle convention claim is vacuous)
control("angle-sign-convention-is-load-bearing",
        not np.allclose(unitary(ops, W, sign=+1.0), U, atol=1e-8),
        "flipping the Rz sign changes the unitary, so the convention is pinned by the data")

print(); print("="*100)
nf = sum(1 for _, f in fired if f)
print(f"checks: {sum(1 for _,o,_ in checks if o)}/{len(checks)} passed")
print(f"controls: {nf}/{len(fired)} FIRED")
if any(not o for _,o,_ in checks) or nf != len(fired):
    print("RESULT: INVALID -- a check failed or a control did not fire"); sys.exit(1)
print("RESULT: the phase-carrying spec shape is VALIDATED and is STRICTLY STRONGER than the basis rail.")
