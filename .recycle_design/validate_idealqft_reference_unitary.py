#!/usr/bin/env python3
"""
validate_idealqft_reference_unitary.py
======================================
NUMERICS-BEFORE-PROOF probe: WHICH UNITARY is the shipped GE2021 ideal-QFT read stage?

WHY THIS RUNS BEFORE ANY LEAN IS WRITTEN
----------------------------------------
`IdealQFT/IQFTStageSpec.lean:104-108` (`IQFTStageRealisesInverseQFT`) names

    shiftedIQFT dim expWire nExp := map_qubits (expWire+.) (SQIRPort.IQFT nExp)

as the ideal read's reference unitary.  Two independent reasons to doubt it:

  (a) the shipped ladder is BLOCK-RESPECTING -- its own already-discharged companion spec
      `IQFTStageBlockRespecting` (IQFTStageSpec.lean:138-141, discharged at PinnedSeam:712/:752)
      proves no phase crosses the `nA` boundary, i.e. the stage is IQFT_a (x) IQFT_b, NOT
      IQFT_{a+b};
  (b) `IQFT n = real_QFTinv_layer n = seq (bit_reversal_swaps n) (countdown n)`
      (QFT/IQFTDefinitions.lean:113-118), but `Circ` HAS NO SWAP CONSTRUCTOR (GateLang.lean:142-193)
      and the shipped ladder emits none.

If (a)+(b) hold, the spec is FALSE at the shipped stage and must be repaired BEFORE it is proved --
otherwise the failure becomes invisible.  This script decides the question by exact matrix
construction, and computes the CORRECTION FACTOR the repaired spec must carry.

THE SHIPPED SUBJECT TERM (read off GE2021IdealQFT.lean:145-166, not paraphrased)
-------------------------------------------------------------------------------
    gIdealIQFTRead(wExp, expWire, m, nA):
      forRange i in [0, wExp):
        forRange t in [ (m*wExp / nA)*nA , m*wExp + i ):        <- INTEGER division: the block floor
            cphase (expWire+t) (expWire + (m*wExp+i)) ((m*wExp+i) - t)
        ; H (expWire + (m*wExp+i))

    gIdealIQFT(wExp, expWire, numMults, nA):
      forRange m in [0, numMults): gIdealIQFTRead(wExp, expWire, m, nA)

  so with g := m*wExp + i running ASCENDING over [0, nExp):
      controls t are BELOW the target g, angle index is the GAP (g - t),
      and t is floored at the enclosing nA-block boundary.

REPO CONVENTIONS (cited; do not "fix" without reading the line)
---------------------------------------------------------------
  * `uc_eval (UCom.seq c1 c2) = uc_eval c2 * uc_eval c1`      (UnitarySemantics.lean:407)
        => `seq c1 c2` means "c1 FIRST".  Matrix product: rightmost applies first.
  * `Circ.Rz q k`  =  phase exp(-i*pi/2^k) on |1>              (GateLang.lean:1060)
  * `Circ.cphase a b k = .ctrl a (.Rz b k)`                    (GateLang.lean:204)
  * `inverse_qft_phase_ladder n target` = for j = target+1 .. n-1:
        controlled_Rz (control=j) (target=target) (-(pi/2^(j-target))) ; then H target
                                                               (IQFTDefinitions.lean:89-99)
        => controls ABOVE the target, angle index = j - target.
  * `real_QFTinv_layer n = seq (bit_reversal_swaps n) (countdown n)`,
        `countdown (k+1) = seq (inverse_qft_phase_ladder n k) (countdown k)`, `countdown 0 = SKIP`
                                                               (IQFTDefinitions.lean:110-118)
        => BR FIRST, then targets DESCENDING n-1 .. 0.
  * `bit_reversal_swaps n` swaps wire i <-> n-1-i for 2i+1 < n (IQFTDefinitions.lean:102-108)
  * `twoRegQFT a b = seq (map_qubits id (IQFT a)) (map_qubits (a+.) (IQFT b))`
                                                               (TwoRegisterQFT/Circuit.lean:104-107)
  * `liftedTwoRegQFT a b t = map_qubits id (twoRegQFT a b)`     (CircuitMeasurement.lean:69-70)
  * wire 0 is the MSB of the register (`pad_u` convention, Seam/FaithfulEndToEnd.lean:301)

  * P_phys applies its factors in this order (rightmost first, EHResourceRealCircuitPhys.lean:63-91):
        basis0 -> init gate -> oracle -> colReindex/permState -> flatControlBitReverse -> liftedTwoRegQFT
    where `flatControlBitReverse a b t = map_qubits id (bit_reversal_swaps (a+b))` -- a JOINT
    reversal over the whole control register.

VALIDATING THE VALIDATOR
------------------------
Every positive check is paired with an ATTRIBUTABLE negative control that MUST fail -- one that
fails for the stated reason and not for an unrelated one:

  * NC-A  angle index (g-t)+1 instead of the gap  -> C0/C1 must BREAK  (the "+1 allegation" knob;
          `validate_idealqft_swap.py` already refuted the allegation, so this must break)
  * NC-B  a ladder allowed to CROSS the nA boundary (t floored at 0, not at the block base)
          -> C2 must BREAK, and must break ONLY when both blocks are non-trivial
  * NC-C  per-block vs joint bit reversal are compared as PERMUTATIONS, so C3's inequality is
          attributed to a named wire (exhibited), not to a bulk norm
  * NC-D  C5's correction factor is checked to be a NON-IDENTITY permutation, so "the correction
          is trivial" cannot pass unnoticed

A run in which every check passes is a bug in this script, not evidence.

No dependencies beyond numpy.
"""

import sys
import numpy as np

TOL = 1e-10
FAILURES = []
NEG_CONTROL_MISSES = []


# ------------------------------------------------------------------ reporting

def ok(tag, msg, extra=""):
    print(f"  [PASS] {tag:<6} {msg}" + (f"   {extra}" if extra else ""))


def bad(tag, msg, extra=""):
    FAILURES.append(tag)
    print(f"  [FAIL] {tag:<6} {msg}" + (f"   {extra}" if extra else ""))


def expect_eq(tag, A, B, msg):
    d = float(np.max(np.abs(A - B)))
    (ok if d <= TOL else bad)(tag, msg, f"max|Δ| = {d:.3e}")
    return d <= TOL


def expect_ne(tag, A, B, msg):
    d = float(np.max(np.abs(A - B)))
    if d > TOL:
        ok(tag, msg, f"max|Δ| = {d:.3e}  (differ, as required)")
        return True
    NEG_CONTROL_MISSES.append(tag)
    bad(tag, msg + "  <-- NEGATIVE CONTROL DID NOT FIRE", f"max|Δ| = {d:.3e}")
    return False


def header(title):
    print("\n" + "=" * 86)
    print(title)
    print("=" * 86)


# ------------------------------------------------------- matrix machinery
# wire 0 = MSB.  A basis index x in [0,2^n) has wire q as bit (n-1-q).

def wire_bit(x, n, q):
    return (x >> (n - 1 - q)) & 1


def mat_H_on(n, q):
    N = 2 ** n
    M = np.zeros((N, N), dtype=complex)
    s = 1.0 / np.sqrt(2.0)
    for x in range(N):
        b = wire_bit(x, n, q)
        x0 = x & ~(1 << (n - 1 - q))
        x1 = x | (1 << (n - 1 - q))
        # H|b> = s(|0> + (-1)^b |1>)
        M[x0, x] += s
        M[x1, x] += s * (-1.0 if b == 1 else 1.0)
    return M


def mat_cphase(n, ctrl, targ, k):
    """Coherent controlled phase exp(-i*pi/2^k) on |ctrl=1, targ=1>."""
    N = 2 ** n
    ph = np.exp(-1j * np.pi / (2.0 ** k))
    d = np.ones(N, dtype=complex)
    for x in range(N):
        if wire_bit(x, n, ctrl) == 1 and wire_bit(x, n, targ) == 1:
            d[x] = ph
    return np.diag(d)


def perm_matrix(n, wire_perm):
    """Unitary permuting WIRES: new wire q holds old wire wire_perm[q]."""
    N = 2 ** n
    M = np.zeros((N, N), dtype=complex)
    for x in range(N):
        y = 0
        for q in range(n):
            if wire_bit(x, n, wire_perm[q]):
                y |= 1 << (n - 1 - q)
        M[y, x] = 1.0
    return M


def br_perm(n):
    """bit_reversal_swaps n : wire i <-> n-1-i (a full reversal)."""
    return [n - 1 - i for i in range(n)]


def br_perm_blocked(a, b):
    """Per-block reversal: reverse [0,a) among itself and [a,a+b) among itself."""
    return [a - 1 - i for i in range(a)] + [a + (b - 1 - j) for j in range(b)]


def eye(n):
    return np.eye(2 ** n, dtype=complex)


# --------------------------------------------------- the repo's IQFT, verbatim

def repo_phase_ladder(n, target, angle_offset=0):
    """inverse_qft_phase_ladder n target: controls j > target, angle index (j-target); then H."""
    M = eye(n)
    for j in range(target + 1, n):
        k = (j - target) + angle_offset
        M = mat_cphase(n, j, target, k) @ M          # seq: earlier factor on the right
    M = mat_H_on(n, target) @ M
    return M


def repo_countdown(n, kk=None, angle_offset=0):
    """countdown k = ladder(k-1) ; ladder(k-2) ; ... ; ladder(0)  -- targets DESCENDING."""
    if kk is None:
        kk = n
    M = eye(n)
    for target in range(kk - 1, -1, -1):
        M = repo_phase_ladder(n, target, angle_offset) @ M
    return M


def repo_IQFT(n, angle_offset=0):
    """real_QFTinv_layer n = seq (bit_reversal_swaps n) (countdown n)  -- BR FIRST."""
    return repo_countdown(n, n, angle_offset) @ perm_matrix(n, br_perm(n))


def embed_block(n, base, w, Mw):
    """Place a w-wire operator at wires [base, base+w) inside an n-wire register (wire 0 = MSB)."""
    left = base
    right = n - base - w
    return np.kron(np.kron(np.eye(2 ** left, dtype=complex), Mw),
                   np.eye(2 ** right, dtype=complex))


def repo_twoRegQFT(a, b, angle_offset=0):
    """twoRegQFT a b = seq (map_qubits id (IQFT a)) (map_qubits (a+.) (IQFT b))."""
    n = a + b
    A = embed_block(n, 0, a, repo_IQFT(a, angle_offset))
    B = embed_block(n, a, b, repo_IQFT(b, angle_offset))
    return B @ A                                     # seq: A first


# ----------------------------------------- the shipped Circ ladder, verbatim

def circ_ideal_ladder(wExp, numMults, nA, angle_offset=0, cross_blocks=False):
    """`gIdealIQFT` at expWire = 0 on nExp = numMults*wExp wires.

    cross_blocks=True is NEGATIVE CONTROL NC-B: floor t at 0 instead of the nA-block base,
    i.e. allow phases to reach into the other exponent register."""
    nExp = numMults * wExp
    M = eye(nExp)
    for m in range(numMults):
        block_lo = 0 if cross_blocks else (m * wExp // nA) * nA
        for i in range(wExp):
            g = m * wExp + i
            for t in range(block_lo, g):
                k = (g - t) + angle_offset
                M = mat_cphase(nExp, t, g, k) @ M    # seq: earlier factor on the right
            M = mat_H_on(nExp, g) @ M
    return M


# ------------------------------------------------------------- independent DFT

def iqft_matrix_closed_form(n):
    """IQFT_matrix n y x = (1/sqrt(2^n)) exp(-2*pi*i*x*y/2^n)  (IQFTDef.lean:52).
    Built from the DFT definition -- never from the gates under test."""
    N = 2 ** n
    j = np.arange(N)
    return np.exp(-2j * np.pi * np.outer(j, j) / N) / np.sqrt(N)


# ==================================================================== the checks

def main():
    # GE2021 shipped schedule (fullEnvG): wExp = 2, numMults = 3, nA = 4  => nExp = 6, nB = 2
    WEXP, NUMMULTS, NA = 2, 3, 4
    NEXP = WEXP * NUMMULTS
    NB = NEXP - NA

    header("C0.  CONVENTION PIN -- the repo's own IQFT reproduces the closed-form DFT matrix.\n"
           "     Fixes the sign/index conventions so every later comparison is meaningful.")
    for n in (1, 2, 3, 4):
        expect_eq(f"C0.{n}", repo_IQFT(n), iqft_matrix_closed_form(n),
                  f"repo IQFT({n}) == closed-form IQFT_matrix({n})")
    # NC-A: the gap+1 convention must NOT reproduce it.
    expect_ne("NC-A", repo_IQFT(3, angle_offset=1), iqft_matrix_closed_form(3),
              "NEG CTRL: gap+1 angle index does NOT give the IQFT")

    header("C1.  IS THE SHIPPED LADDER A SINGLE-REGISTER IQFT?  (nA >= nExp, so ONE block.)\n"
           "     Claim under test: ladder = BR ∘ IQFT, i.e. the IQFT with its bit-reversal REMOVED\n"
           "     (`Circ` has no SWAP, so the ladder cannot contain `bit_reversal_swaps`).")
    for (we, nm) in ((1, 3), (2, 2), (1, 4), (2, 3)):
        n = we * nm
        L = circ_ideal_ladder(we, nm, nA=n)              # nA = n  => one block
        BR = perm_matrix(n, br_perm(n))
        expect_eq(f"C1.{n}", L, BR @ repo_IQFT(n),
                  f"n={n}: shipped ladder == BR ∘ IQFT({n})")
    # And it is NOT the bare IQFT -- this is precisely why `shiftedIQFT` is the wrong reference.
    n = 4
    expect_ne("C1.x", circ_ideal_ladder(2, 2, nA=4), repo_IQFT(4),
              "the ladder is NOT `IQFT n` itself (missing bit-reversal)")
    # NC-A again, on the ladder side.
    expect_ne("NC-A2", circ_ideal_ladder(2, 2, nA=4, angle_offset=1),
              perm_matrix(4, br_perm(4)) @ repo_IQFT(4),
              "NEG CTRL: gap+1 breaks the ladder identity")

    header("C2.  THE SHIPPED STAGE IS BLOCK-SPLIT.  At the GE2021 schedule\n"
           f"     (wExp={WEXP}, numMults={NUMMULTS}, nA={NA}) the stage is (BR_a (x) BR_b) ∘ (IQFT_a (x) IQFT_b),\n"
           "     NOT anything on the joint register.")
    L = circ_ideal_ladder(WEXP, NUMMULTS, NA)
    BRblk = perm_matrix(NEXP, br_perm_blocked(NA, NB))
    twoReg = repo_twoRegQFT(NA, NB)
    expect_eq("C2a", L, BRblk @ twoReg,
              f"shipped stage == (BR_{NA} (x) BR_{NB}) ∘ twoRegQFT({NA},{NB})")
    # NC-B: a ladder allowed to cross the block boundary must differ.
    Lx = circ_ideal_ladder(WEXP, NUMMULTS, NA, cross_blocks=True)
    expect_ne("NC-B", Lx, L,
              "NEG CTRL: allowing phases to cross the nA boundary changes the stage")
    # ...and NC-B must NOT fire when there is only one block (attribution check).
    L1 = circ_ideal_ladder(WEXP, NUMMULTS, nA=NEXP)
    L1x = circ_ideal_ladder(WEXP, NUMMULTS, nA=NEXP, cross_blocks=True)
    expect_eq("NC-B'", L1, L1x,
              "ATTRIBUTION: with a single block, the cross-block knob is inert")

    header("C3.  ⚠ THE TWO BIT-REVERSAL CONVENTIONS ARE DIFFERENT OBJECTS.\n"
           "     P_phys uses `flatControlBitReverse = bit_reversal_swaps (a+b)` -- JOINT.\n"
           "     `recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob` uses PER-BLOCK reversals.")
    joint = br_perm(NEXP)
    blocked = br_perm_blocked(NA, NB)
    print(f"     joint  bit_reversal_swaps({NEXP}) wire map : {joint}")
    print(f"     per-block BR_{NA} (x) BR_{NB}    wire map : {blocked}")
    differing = [q for q in range(NEXP) if joint[q] != blocked[q]]
    if differing:
        ok("C3a", f"the two wire maps differ at wires {differing}",
           f"e.g. wire {differing[0]}: joint->{joint[differing[0]]}, per-block->{blocked[differing[0]]}")
    else:
        bad("C3a", "the two wire maps agree -- unexpected")
    expect_ne("C3b", perm_matrix(NEXP, joint), perm_matrix(NEXP, blocked),
              "joint BR != per-block BR as matrices")
    # Attribution: they DO agree when there is only one block.
    expect_eq("C3c", perm_matrix(NEXP, br_perm(NEXP)),
              perm_matrix(NEXP, br_perm_blocked(NEXP, 0)),
              "ATTRIBUTION: with b = 0 the two conventions coincide")

    header("C4.  ⚠ THE SHIPPED STAGE IS **NOT** P_phys's QFT COMBINATION.\n"
           "     P_phys applies  liftedTwoRegQFT ∘ flatControlBitReverse  (joint BR FIRST).\n"
           "     The shipped stage is  (per-block BR) ∘ twoRegQFT  (per-block BR LAST).")
    phys_qft_part = twoReg @ perm_matrix(NEXP, br_perm(NEXP))
    expect_ne("C4a", L, phys_qft_part,
              "shipped stage != liftedTwoRegQFT ∘ flatControlBitReverse")
    # Neither does the naive 'fix' of just dropping the joint BR.
    expect_ne("C4b", L, twoReg,
              "shipped stage != twoRegQFT alone")

    header("C5.  THE CORRECTION FACTOR the repaired spec must carry.\n"
           "     The relation is TWO-SIDED, not one-sided:  the stage puts its per-block reversal\n"
           "     AFTER the transform, P_phys puts a joint reversal BEFORE it.  Since\n"
           "     L = BR_blk ∘ twoReg  and  phys = twoReg ∘ BR_joint,  and BR is self-inverse:\n"
           "         L  =  BR_blk ∘ phys ∘ BR_joint .")
    BRj = perm_matrix(NEXP, br_perm(NEXP))
    expect_eq("C5a", L, BRblk @ phys_qft_part @ BRj,
              "L == BR_perblock ∘ (P_phys QFT part) ∘ BR_joint")
    # A one-sided correction is NOT available -- record that, so nobody states the weld that way.
    X1 = L @ np.conjugate(phys_qft_part).T
    is_perm = True
    for x in range(2 ** NEXP):
        col = X1[:, x]
        nz = np.nonzero(np.abs(col) > 1e-9)[0]
        if len(nz) != 1 or abs(abs(col[nz[0]]) - 1.0) > 1e-9:
            is_perm = False
            break
    if not is_perm:
        ok("C5b", "and NO one-sided wire-permutation correction exists "
                  "(L ∘ phys† is not a basis permutation)")
    else:
        bad("C5b", "a one-sided correction unexpectedly IS a permutation -- re-derive C5")
    # Both reversal factors are load-bearing: dropping either breaks the identity.
    expect_ne("NC-D1", L, phys_qft_part @ BRj,
              "NEG CTRL: dropping the per-block reversal breaks C5a")
    expect_ne("NC-D2", L, BRblk @ phys_qft_part,
              "NEG CTRL: dropping the joint reversal breaks C5a")
    # ...and the correction is not vacuously the identity.
    expect_ne("NC-D3", BRblk @ BRj, eye(NEXP),
              "NEG CTRL: the two reversals do not cancel (a real repair is required)")

    header("C6.  ⚠ THE SHIPPED SPEC REFERENCE IS FALSE AT THE SHIPPED STAGE.\n"
           "     `IQFTStageRealisesInverseQFT` names `shiftedIQFT dim expWire nExp`, i.e.\n"
           "     `map_qubits (expWire+.) (IQFT nExp)` -- the JOINT single-register IQFT.")
    expect_ne("C6a", L, repo_IQFT(NEXP),
              "shipped stage != IQFT(nExp)  ==> `IQFTStageRealisesInverseQFT` is FALSE")
    # Show BOTH reasons are independently sufficient.
    #  (i) block structure alone: even after restoring a joint BR, it is still block-split.
    expect_ne("C6b", perm_matrix(NEXP, br_perm(NEXP)) @ L, repo_IQFT(NEXP),
              "reason (i): block structure alone breaks it (BR-corrected stage still != IQFT)")
    #  (ii) missing SWAPs alone: on a SINGLE block the stage is still BR-off from IQFT.
    expect_ne("C6c", circ_ideal_ladder(2, 3, nA=6), repo_IQFT(6),
              "reason (ii): absent bit-reversal alone breaks it (single-block stage != IQFT)")

    header("C7.  THE REPAIRED REFERENCE IS REACHABLE -- it is P_phys's OWN object, corrected.\n"
           "     Check the proposed `idealReadRef` shape at several block splits.")
    for (a, b) in ((4, 2), (2, 2), (3, 1), (2, 4), (4, 4)):
        n = a + b
        # Build the shipped-shaped ladder for an (a,b) split with wExp = 1 (every wire its own group)
        Lab = eye(n)
        for g in range(n):
            lo = 0 if g < a else a
            for t in range(lo, g):
                Lab = mat_cphase(n, t, g, g - t) @ Lab
            Lab = mat_H_on(n, g) @ Lab
        ref = perm_matrix(n, br_perm_blocked(a, b)) @ repo_twoRegQFT(a, b)
        expect_eq(f"C7.{a}{b}", Lab, ref,
                  f"(a,b)=({a},{b}): block-split ladder == (BR_a (x) BR_b) ∘ twoRegQFT(a,b)")

    header("C8.  ★ THE FORM M7 MUST PROVE — the stage is a TENSOR OF PER-BLOCK CONJUGATIONS.\n"
           "     The repo supplies `uc_eval_map_qubits_IQFT_decomp`:  IQFT = countdown · BR.\n"
           "     Combined with C2a (L = BR_blk · twoRegQFT) that gives, per block,\n"
           "         L_block  =  BR · countdown · BR      (a CONJUGATION, not a one-sided factor)\n"
           "     which is exactly why C5b finds no one-sided correction.")
    # single-block form first
    for n in (3, 4, 6):
        L1b = circ_ideal_ladder(1, n, nA=n)            # wExp=1 => one group per wire, single block
        BRn = perm_matrix(n, br_perm(n))
        cd = repo_countdown(n, n)
        expect_eq(f"C8a.{n}", L1b, BRn @ cd @ BRn,
                  f"n={n}: ladder == BR · countdown · BR  (conjugation)")
    # ...and the block-split stage is the TENSOR of the two conjugations
    cdA = repo_countdown(NA, NA)
    cdB = repo_countdown(NB, NB)
    BRa = perm_matrix(NA, br_perm(NA))
    BRb = perm_matrix(NB, br_perm(NB))
    blockA = BRa @ cdA @ BRa
    blockB = BRb @ cdB @ BRb
    expect_eq("C8b", L, np.kron(blockA, blockB),
              f"shipped stage == (BR·cd·BR)_{NA} ⊗ (BR·cd·BR)_{NB}")
    # attribution: the tensor form is NOT a single joint conjugation
    cdJ = repo_countdown(NEXP, NEXP)
    BRj2 = perm_matrix(NEXP, br_perm(NEXP))
    expect_ne("NC-E", L, BRj2 @ cdJ @ BRj2,
              "NEG CTRL: it is NOT the JOINT conjugation BR·countdown·BR on all 6 wires")
    # and the conjugation is genuinely two-sided: one-sided fails
    expect_ne("NC-F", L, np.kron(cdA @ BRa, cdB @ BRb),
              "NEG CTRL: one-sided (cd·BR) per block is NOT the stage")

    # ------------------------------------------------------------------ verdict
    header("RESULT")
    if NEG_CONTROL_MISSES:
        print(f"  ⚠ NEGATIVE CONTROLS THAT DID NOT FIRE: {NEG_CONTROL_MISSES}")
        print("    A control that cannot fail proves nothing -- treat this run as INVALID.")
    if FAILURES:
        print(f"  FAILURES: {FAILURES}")
        print("\n  ALL CHECKS DID NOT PASS.")
        return 1
    print("  ALL CHECKS PASS.")
    print("""
  FINDINGS FOR THE SPEC REPAIR
  ----------------------------
  1. `IQFTStageRealisesInverseQFT` (IQFTStageSpec.lean:104-108) is FALSE at the shipped stage,
     for TWO INDEPENDENTLY SUFFICIENT reasons (C6b, C6c) -- block structure AND absent SWAPs.
     Do not attempt to prove it; repair the reference.

  2. The shipped stage IS, exactly:
                (BR_a (x) BR_b) ∘ twoRegQFT(a, b)
     at a = nA, b = nExp - nA  (C2a, C7).  That is P_phys's `liftedTwoRegQFT a b t` object
     pre-composed with a PER-BLOCK bit reversal.

  3. It is NOT P_phys's QFT combination `liftedTwoRegQFT ∘ flatControlBitReverse` (C4a), because
     P_phys's `flatControlBitReverse` is a JOINT reversal `bit_reversal_swaps (a+b)` while the
     stage's is PER-BLOCK -- and those are different permutations (C3a/C3b), agreeing only when
     one block is empty (C3c).

  4. The correction is TWO-SIDED and both factors are load-bearing (C5a, NC-D1/D2/D3):
                L  =  BR_perblock ∘ (liftedTwoRegQFT ∘ flatControlBitReverse) ∘ BR_joint
     and NO one-sided wire-permutation correction exists (C5b).  So a weld stated as
     "the stage equals P_phys's QFT factor up to a relabelling" is NOT available.

  5. => define the repaired spec `idealReadRef a b := (BR_a (x) BR_b) ∘ twoRegQFT(a,b)` -- this is
     exactly what the stage IS (C2a, C7), so the Circ side becomes an EQUATION to a hand-written
     unitary.  State the joint-vs-per-block reconciliation of (3)+(4) as its own NAMED obligation
     rather than burying it in the weld.
""")
    return 0


if __name__ == "__main__":
    sys.exit(main())
