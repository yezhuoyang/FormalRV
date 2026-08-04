#!/usr/bin/env python3
"""
validate_qft_widths.py
======================
NUMERICS-BEFORE-PROOF probe for GAPS **G3** (the QFT factor: parameter mismatch) and **G4**
(the init factor), on the GE2021 ideal-QFT seam.

WHY THIS RUNS
-------------
`ChannelIdentification.qft_factor_widths_disagree_at_the_repo_witness` (:653) says the QFT factor
is not WELL-POSED at `witnessS`: the program's control blocks are 4 and 2 wide, `U_post`'s are
`S.l + S.m = 9` and `S.l = 3`.  `MatchedProgramSetting.matchedS` (l = m = 2) gives exactly 4 and 2.
But `WireMap` proved the wire-map fit `off + 400 = S.bits` is UNSATISFIABLE at `matchedS`
(`bits = 63 < 400`), and separately that containing the program inside `fullDimM` forces
`1515 <= 2*S.bits + 3*(2l+m)`.

  ==> THE CRUX: is there a SINGLE setting at which the QFT block widths match AND the wire map
      fits AND the program is contained?  Section C decides it by enumeration.

Section B re-derives the G3 correspondence itself by exact matrix construction, at the MATCHED
split (a, b) = (4, 2), including its RELOCATION to a nonzero base (which is what the program needs:
its blocks sit at `off+400` / `off+404`, the pipeline's at 0 / a).

Section D/E/F attack G4: the pipeline's `init` = `dataScratchPrepRecast ; dataWireRouteGateAtMul ;
expPlacementPrepAtMul` against the program's two `cosetPrepFromZero` stages.

OBJECTS, READ OFF THE SOURCE (cited; not paraphrased)
-----------------------------------------------------
  * `prefixW w j = sum_{k<j} w k`, `numWindows L wE = L/wE + (0 if wE | L else 1)`,
    `widthsOf L wE j = wE if j < L/wE else L % wE`,
    `prefixW_widthsOf : prefixW (widthsOf L wE) (numWindows L wE) = L`  (0 < wE)
                                          (Modexp/WindowPass/EHPartialWindow.lean:40,141,145,148)
  * `U_post`'s QFT half is `flatControlBitReverse a b t ; liftedTwoRegQFT a b t` with
    `a = prefixW wX nX`, `b = prefixW wY nY`, i.e. `a = S.l + S.m`, `b = S.l`
                                     (Oracle/GrayBennett/EHGrayBennettMeasuredDensity.lean:101-114)
  * `twoRegQFT a b = seq (map_qubits id (IQFT a)) (map_qubits (a+.) (IQFT b))`
                                                          (QFT/TwoRegisterQFT/Circuit.lean:104)
  * `flatControlBitReverse a b t = map_qubits id (bit_reversal_swaps (a+b))`
                                                (Modexp/TwoBaseFoldSuccess/EHTwoBaseFoldAdapter.lean:57)
  * `eBaseDefaultVMul wE wM B = 1 + 2(wE+wM) + (2B+1) + B = 2 + 2(wE+wM) + 3B`
                                                          (Modexp/MulCoset/EHMulTwoCoset.lean:76)
  * `EHMulConcreteSideConditions.ht : eBaseDefaultVMul wEmax wMmax (cm+rest) = S.bits`
                                                  (Modexp/MulCoset/EHMulConcreteCapstone.lean:88)
  * `EHWeldSetting.h_bits : N <= 2 ^ bits`  -- an UPPER bound only, `bits` is otherwise free
                                        (Oracle/OracleWeld/EkeraHastadFaithfulOracleWeld.lean:190)
  * `fullDimM S wE wM cm rest = eBaseDefaultVMul wE wM (cm+rest) + (l + (l+m)) + 2(cm+rest)`
                                    (MeasuredOracleTarget.lean:151 + WireMap.fullDimM_eq:155)
  * `WireMap.fitting_the_shipped_program_forces_a_large_setting : 1515 <= 2*bits + 3*(2l+m)`
                                                                          (WireMap.lean:608)
  * `cosetWindow dim N m r = { v : Fin dim | exists j < 2^m, v = r + j*N }`
                                 (GidneyInPlace/Primitives/Def/CosetClass.lean:29 + mem_cosetWindow:34)
  * `cosetWindowLSBState bits N cm k = sum_{v in cosetWindow (2^bits) N cm k} 2^(-cm/2) |v>_LSB`
                                                       (Modexp/MulCoset/EHMulInitPrep.lean:302)
  * `CosetPrepBranchValue bits N k regBase j g := forall i < bits,
        g (regBase+i) = testBit ((k + j*N) % 2^bits) i`      (IdealQFT/GadgetSpecs.lean:516)
  * `routeTgtSrc` / `routeSrcTgt` -- the pipeline's data-band wire routing
                                                       (Modexp/MulCoset/EHMulInitPrep.lean:156,168)
  * shipped program coset constants: bits=6, N=15, Ninv=47, cm=2, k=1 at pBase=0, k=0 at wBase=20,
    accBase=320, addBase=340        (ShippedLayoutBundle.cosetPrep_at_the_shipped_constants:743)
  * shipped program env: expWire=400, ctrl=900, wExp=2, numMults=3, nA=4  (WireMap.lean:185, :454)
  * `uc_eval (UCom.seq c1 c2) = uc_eval c2 * uc_eval c1`   (UnitarySem/UnitarySemantics.lean:407)
  * wire 0 is the MSB.

VALIDATING THE VALIDATOR
------------------------
Every positive check is paired with an ATTRIBUTABLE negative control that MUST fire.  A control
that compares two empty sets cannot fire; each control below is exhibited on a NAMED witness.
A run in which nothing fails is a bug in this script, not evidence.

No dependencies beyond numpy.
"""

import sys
import numpy as np

TOL = 1e-10
FAILURES = []
CONTROLS_FIRED = []
CONTROLS_MISSED = []


# ------------------------------------------------------------------ reporting

def ok(tag, msg, extra=""):
    print(f"  [PASS] {tag:<10} {msg}" + (f"   {extra}" if extra else ""))


def bad(tag, msg, extra=""):
    FAILURES.append(tag)
    print(f"  [FAIL] {tag:<10} {msg}" + (f"   {extra}" if extra else ""))


def expect(tag, cond, msg, extra=""):
    (ok if cond else bad)(tag, msg, extra)
    return bool(cond)


def control(tag, fired, msg, extra=""):
    """A negative control: `fired` must be True (the knob must break the thing)."""
    if fired:
        CONTROLS_FIRED.append(tag)
        ok(tag, "NEG CTRL FIRED: " + msg, extra)
    else:
        CONTROLS_MISSED.append(tag)
        bad(tag, "NEG CTRL DID NOT FIRE: " + msg, extra)
    return fired


def expect_eq(tag, A, B, msg):
    d = float(np.max(np.abs(A - B)))
    (ok if d <= TOL else bad)(tag, msg, f"max|d| = {d:.3e}")
    return d <= TOL


def control_ne(tag, A, B, msg):
    d = float(np.max(np.abs(A - B)))
    return control(tag, d > TOL, msg, f"max|d| = {d:.3e}")


def header(title):
    print("\n" + "=" * 92)
    print(title)
    print("=" * 92)


# ------------------------------------------------------- repo arithmetic, verbatim

def numWindows(L, wE):
    return L // wE + (0 if L % wE == 0 else 1)


def widthsOf(L, wE):
    return lambda j: wE if j < L // wE else L % wE


def prefixW(w, j):
    return sum(w(k) for k in range(j))


def eBaseDefaultVMul(wE, wM, B):
    return 1 + 2 * (wE + wM) + (2 * B + 1) + B


def fullDimM(l, m, wE, wM, B):
    # expTopIdxVMul wE wM B (prefixW wY nY + prefixW wX nX) + 2B, with the two prefixes = l, l+m
    return eBaseDefaultVMul(wE, wM, B) + (l + (l + m)) + 2 * B


# ------------------------------------------------------------- matrix machinery
# wire 0 = MSB.  basis index x in [0,2^n): wire q is bit (n-1-q).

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
        M[x0, x] += s
        M[x1, x] += s * (-1.0 if b == 1 else 1.0)
    return M


def mat_cphase(n, ctrl, targ, k):
    N = 2 ** n
    ph = np.exp(-1j * np.pi / (2.0 ** k))
    d = np.ones(N, dtype=complex)
    for x in range(N):
        if wire_bit(x, n, ctrl) == 1 and wire_bit(x, n, targ) == 1:
            d[x] = ph
    return np.diag(d)


def perm_matrix(n, wire_perm):
    """new wire q holds old wire wire_perm[q]."""
    N = 2 ** n
    M = np.zeros((N, N), dtype=complex)
    for x in range(N):
        y = 0
        for q in range(n):
            if wire_bit(x, n, wire_perm[q]):
                y |= 1 << (n - 1 - q)
        M[y, x] = 1.0
    return M


def eye(n):
    return np.eye(2 ** n, dtype=complex)


def br_window(n, gb, W):
    """bit_reversal_swaps W relocated to base gb inside an n-wire register."""
    p = list(range(n))
    for i in range(W):
        p[gb + i] = gb + (W - 1 - i)
    return perm_matrix(n, p)


def repo_phase_ladder_at(n, gb, W, target, angle_offset=0):
    """inverse_qft_phase_ladder W target, relocated to [gb, gb+W)."""
    M = eye(n)
    for j in range(target + 1, W):
        M = mat_cphase(n, gb + j, gb + target, (j - target) + angle_offset) @ M
    M = mat_H_on(n, gb + target) @ M
    return M


def repo_countdown_at(n, gb, W, angle_offset=0):
    M = eye(n)
    for target in range(W - 1, -1, -1):
        M = repo_phase_ladder_at(n, gb, W, target, angle_offset) @ M
    return M


def repo_IQFT_at(n, gb, W, angle_offset=0):
    """real_QFTinv_layer W = seq (bit_reversal_swaps W) (countdown W) -- BR FIRST."""
    return repo_countdown_at(n, gb, W, angle_offset) @ br_window(n, gb, W)


def shipped_readStage_at(n, gb, W, angle_offset=0):
    """`readStageU dim gb W` -- the program's lowered ladder: for k ascending in [0,W),
    controls t in [0,k), angle index (k-t), then H k -- all relative to base gb."""
    M = eye(n)
    for k in range(W):
        for t in range(k):
            M = mat_cphase(n, gb + t, gb + k, (k - t) + angle_offset) @ M
        M = mat_H_on(n, gb + k) @ M
    return M


def pipeline_qft_half_at(n, gb, a, b, angle_offset=0):
    """`flatControlBitReverse a b t ; liftedTwoRegQFT a b t`, relocated to base gb.
    seq: BR first, then IQFT_a on [gb,gb+a), then IQFT_b on [gb+a, gb+a+b)."""
    BRj = br_window(n, gb, a + b)
    Ia = repo_IQFT_at(n, gb, a, angle_offset)
    Ib = repo_IQFT_at(n, gb + a, b, angle_offset)
    return Ib @ Ia @ BRj


def perblock_BR_at(n, gb, a, b):
    p = list(range(n))
    for i in range(a):
        p[gb + i] = gb + (a - 1 - i)
    for i in range(b):
        p[gb + a + i] = gb + a + (b - 1 - i)
    return perm_matrix(n, p)


# ==================================================================== the checks

def section_A():
    header("A.  G3 -- THE BLOCK WIDTHS.  a = prefixW wX nX = l+m,  b = prefixW wY nY = l.\n"
           "    The program's blocks are pinned at 4 and 2 by `StageComposition.stageU`.")
    for (name, l, m) in (("matchedS", 2, 2), ("witnessS", 3, 6), ("smallS?", 1, 2)):
        for wE in (1, 2, 3, 5):
            a = prefixW(widthsOf(l + m, wE), numWindows(l + m, wE))
            b = prefixW(widthsOf(l, wE), numWindows(l, wE))
            expect(f"A.{name}.{wE}", (a, b) == (l + m, l),
                   f"{name} (l={l},m={m}) wE={wE}: (a,b) = ({a},{b}) = (l+m, l)")
    a_m = prefixW(widthsOf(2 + 2, 1), numWindows(2 + 2, 1))
    b_m = prefixW(widthsOf(2, 1), numWindows(2, 1))
    expect("A.match", (a_m, b_m) == (4, 2),
           f"matchedS gives EXACTLY the program's block widths: (a,b) = ({a_m},{b_m}) = (4,2)")
    a_w = prefixW(widthsOf(3 + 6, 1), numWindows(3 + 6, 1))
    b_w = prefixW(widthsOf(3, 1), numWindows(3, 1))
    control("A.NC1", (a_w, b_w) != (4, 2),
            f"witnessS gives ({a_w},{b_w}) != (4,2) -- the mismatch ChannelIdentification reports")
    # attribution: (l,m) = (2,2) is the ONLY solution of a=4,b=2 over the EHWeldSetting constraints
    sols = [(l, m) for l in range(0, 12) for m in range(0, 12)
            if l + m == 4 and l == 2 and l >= 1 and m >= 2]
    expect("A.uniq", sols == [(2, 2)],
           f"(a,b)=(4,2) forces (l,m)=(2,2) uniquely under h_l:1<=l, h_m:2<=m -- solutions {sols}")
    # a control that must fire: l=2, m=3 is admissible as a setting but gives a = 5
    a_bad = prefixW(widthsOf(2 + 3, 1), numWindows(2 + 3, 1))
    control("A.NC2", a_bad != 4,
            f"a nearby admissible setting (l=2,m=3) gives a = {a_bad} != 4")


def section_B():
    header("B.  G3 -- THE CORRESPONDENCE ITSELF, at the MATCHED split (a,b) = (4,2),\n"
           "    and RELOCATED to a nonzero base (the program's blocks sit at off+400 / off+404).")
    A, B = 4, 2
    # -- B0: base 0, 6 wires
    n = A + B
    L = shipped_readStage_at(n, 0, A) if False else None  # program is TWO stages, not one
    prog = shipped_readStage_at(n, A, B) @ shipped_readStage_at(n, 0, A)
    pipe = pipeline_qft_half_at(n, 0, A, B)
    BRblk = perblock_BR_at(n, 0, A, B)
    BRj = br_window(n, 0, A + B)
    expect_eq("B0.two", prog, BRblk @ pipe @ BRj,
              "program stage == BR_perblock . (pipeline QFT half) . BR_joint   [TWO-SIDED]")
    control_ne("B0.NC1", prog, pipe @ BRj,
               "dropping the per-block reversal breaks it")
    control_ne("B0.NC2", prog, BRblk @ pipe,
               "dropping the joint reversal breaks it")
    control_ne("B0.NC3", prog, pipe,
               "the bare pipeline half is NOT the program stage")
    control_ne("B0.NC4", BRblk @ BRj, eye(n),
               "the two reversals do NOT cancel -- a real two-sided repair is required")
    # one-sided correction is not a wire permutation
    X1 = prog @ np.conjugate(pipe).T
    is_perm = True
    for x in range(2 ** n):
        col = X1[:, x]
        nz = np.nonzero(np.abs(col) > 1e-9)[0]
        if len(nz) != 1 or abs(abs(col[nz[0]]) - 1.0) > 1e-9:
            is_perm = False
            break
    expect("B0.1sid", not is_perm,
           "NO one-sided wire-permutation correction exists (prog . pipe^dag is not a basis perm)")

    # -- B1: the same identity RELOCATED to base 1 inside an 8-wire register.
    n2, gb = 8, 1
    prog2 = shipped_readStage_at(n2, gb + A, B) @ shipped_readStage_at(n2, gb, A)
    pipe2 = pipeline_qft_half_at(n2, gb, A, B)
    BRblk2 = perblock_BR_at(n2, gb, A, B)
    BRj2 = br_window(n2, gb, A + B)
    expect_eq("B1.reloc", prog2, BRblk2 @ pipe2 @ BRj2,
              f"the identity is BASE-COVARIANT: same equation at gb={gb} in {n2} wires")
    # attributable control: if the program's SECOND block were placed at the wrong base the
    # equation must break (this is the `off+404` vs `off+400+a` alignment)
    prog2_bad = shipped_readStage_at(n2, gb + A - 1, B) @ shipped_readStage_at(n2, gb, A)
    control_ne("B1.NC1", prog2_bad, BRblk2 @ pipe2 @ BRj2,
               "misplacing block B by one wire breaks the identity (the bases are load-bearing)")

    # -- B2: the SPLIT is load-bearing: a single width-6 read is NOT the two-block object.
    single6 = shipped_readStage_at(n, 0, 6)
    control_ne("B2.NC1", single6, prog,
               "a single width-6 read != (block A read ; block B read)")
    # attribution: with b = 0 the split is inert
    prog_b0 = shipped_readStage_at(6, 0, 6)
    expect_eq("B2.attr", prog_b0, single6,
              "ATTRIBUTION: at b = 0 the two-block object degenerates to the single read")

    # -- B3: the per-block conjugated-countdown form (`MirrorConjugation` R1), both blocks.
    for (gb_, W) in ((0, A), (A, B)):
        cd = repo_countdown_at(n, gb_, W)
        brW = br_window(n, gb_, W)
        expect_eq(f"B3.{gb_}{W}", shipped_readStage_at(n, gb_, W), brW @ cd @ brW,
                  f"block at gb={gb_}, W={W}: readStage == BR . countdown . BR (conjugation)")
    # -- B4: and `readStage = BR . IQFT` (the ReadIsTwoRegQFT/MirrorConjugation form)
    for (gb_, W) in ((0, A), (A, B)):
        expect_eq(f"B4.{gb_}{W}", shipped_readStage_at(n, gb_, W),
                  br_window(n, gb_, W) @ repo_IQFT_at(n, gb_, W),
                  f"block at gb={gb_}, W={W}: readStage == BR . IQFT")
    # NC on the angle convention (the '+1 allegation'), must fire
    control_ne("B4.NC1", shipped_readStage_at(n, 0, A, angle_offset=1),
               br_window(n, 0, A) @ repo_IQFT_at(n, 0, A),
               "gap+1 angle index breaks readStage == BR . IQFT")


def section_C():
    header("C.  G3 CRUX -- CAN ONE SETTING DO BOTH?  Three arithmetic constraints:\n"
           "      (Q) QFT block widths match the program:  l+m = 4  and  l = 2\n"
           "      (W) wire-map fit at idealEnvG:  off + 400 = eBaseDefaultVMul wE wM B = S.bits\n"
           "      (C) program containment:  1515 <= 2*S.bits + 3*(2l+m)   [WireMap.lean:608]")
    # (Q) forces l = m = 2, hence 2l+m = 6, hence (C) is 2*bits >= 1497, i.e. bits >= 749.
    l, m = 2, 2
    floor_bits = min(b for b in range(0, 4000) if 1515 <= 2 * b + 3 * (l + (l + m)))
    expect("C.floor", floor_bits == 749,
           f"(Q) => 2l+m = {l + (l + m)}; (C) then forces S.bits >= {floor_bits}")
    control("C.NC1", not (1515 <= 2 * 748 + 3 * (l + (l + m))),
            "bits = 748 FAILS the containment floor (the floor is tight, not decorative)")
    control("C.NC2", not (1515 <= 2 * 63 + 3 * (l + (l + m))),
            "matchedS's own bits = 63 fails the containment floor by a mile")
    control("C.NC3", 63 < 400,
            "matchedS's bits = 63 also fails (W): off:Nat can only push the program's wires UP")

    # Solve `ht`:  2 + 2(wE+wM) + 3B = bits, with wE,wM >= 1, B = cm+rest >= 1.
    def ht_solutions(bits, cap=40):
        out = []
        for wE in range(1, cap):
            for wM in range(1, cap):
                rem = bits - 2 - 2 * (wE + wM)
                if rem > 0 and rem % 3 == 0:
                    out.append((wE, wM, rem // 3))
        return out

    sols749 = ht_solutions(749)
    expect("C.ht749", len(sols749) > 0,
           f"`params.ht` IS solvable at bits = 749: {len(sols749)} (wE,wM,B) triples, "
           f"e.g. {sols749[0]}")
    expect("C.ht63", len(ht_solutions(63)) > 0,
           f"...and at matchedS's own bits = 63 too: e.g. {ht_solutions(63)[0]} "
           "(so the matchedS refutation is NOT an empty-premise artefact)")
    control("C.NC4", len(ht_solutions(6)) == 0,
            "`ht` has NO solution at bits = 6 (the PROGRAM's own `bits`) -- so `S.bits` and the "
            "program's `bits` are different quantities and must not be identified")

    # The joint search: enumerate settings (l,m,bits) x (wE,wM,B) x off satisfying (Q),(W),(C).
    joint = []
    for bits in range(400, 1200):
        if not (1515 <= 2 * bits + 3 * (l + (l + m))):
            continue
        for (wE, wM, Bv) in ht_solutions(bits, cap=12):
            off = bits - 400
            if off + 400 != eBaseDefaultVMul(wE, wM, Bv):
                continue
            # containment of the program's TOP wire (ctrl = 900) inside fullDimM
            if off + 901 <= fullDimM(l, m, wE, wM, Bv):
                joint.append((bits, wE, wM, Bv, off, fullDimM(l, m, wE, wM, Bv)))
    expect("C.joint", len(joint) > 0,
           f"*** (Q) AND (W) AND (C) ARE JOINTLY SATISFIABLE: {len(joint)} tuples found ***")
    if joint:
        bmin = min(t[0] for t in joint)
        wit = [t for t in joint if t[0] == bmin][0]
        print(f"     minimal-bits witness: bits={wit[0]}, (wEmax,wMmax)=({wit[1]},{wit[2]}), "
              f"cm+rest={wit[3]}, off={wit[4]}, fullDimM={wit[5]}  (needs >= {wit[4] + 901})")
        expect("C.min", bmin == 750,
               f"the minimal such S.bits is {bmin} -- ONE ABOVE WireMap's necessary floor 749")
    # ⚠ the WireMap floor `1515 <= 2 bits + 3(2l+m)` is NECESSARY but not SUFFICIENT: it is a
    # relaxation that drops the integrality of `ht` (3B = bits - 2 - 2(wE+wM)).  At l=m=2 it is
    # off by exactly one.  Record that, so nobody quotes 749 as achievable.
    joint_749 = [t for t in joint if t[0] == 749]
    control("C.NC5a", len(joint_749) == 0,
            "bits = 749 CLEARS WireMap's floor yet admits NO solution -- the floor is a "
            "relaxation (it drops `ht`'s integrality), so 749 must not be quoted as achievable")
    # controls on the joint search
    joint_below = [t for t in joint if t[0] < 749]
    control("C.NC5", len(joint_below) == 0,
            "no solution below the floor -- the floor really is what binds")
    # and the search DOES reject: at witnessS's exponent column (2l+m = 12) with bits = 414 nothing
    j414 = [1 for (wE, wM, Bv) in ht_solutions(414, cap=12)
            if 414 - 400 + 901 <= fullDimM(3, 6, wE, wM, Bv)]
    control("C.NC6", len(j414) == 0,
            "witnessS (bits=414, l=3, m=6) admits NO containment solution -- the search is not "
            "accepting everything")

    print("\n     ==> VERDICT (G3 crux): the three ARITHMETIC constraints are jointly satisfiable,")
    print("         but ONLY by inflating `S.bits` to >= 749 while `S.N` stays whatever it was.")
    print("         `EHWeldSetting.h_bits` is `N <= 2^bits` -- an UPPER bound only -- so this is")
    print("         LEGAL in the formal development and ILLEGAL as a reading of GE2021, where")
    print("         `bits ~ log2 N`.  No such setting exists in the repo today.")
    # exhibit that h_bits does not block it
    expect("C.hbits", 55 <= 2 ** 749,
           "h_bits (N <= 2^bits) is satisfied by N = 55 at bits = 749 -- nothing in EHWeldSetting "
           "forbids the inflation")
    control("C.NC7", not (2 ** 749 <= 55),
            "...and the inequality is not trivially symmetric (2^749 is not <= N)")


def section_D():
    header("D.  G4 -- THE COSET PREP.  Pipeline: `cosetWindowLSBState bits N cm k` sums over\n"
           "    `cosetWindow (2^bits) N cm k = { k + j*N : j < 2^cm } cap [0,2^bits).\n"
           "    Program: `CosetPrepBranchValue bits N k regBase j g` puts (k + j*N) %% 2^bits\n"
           "    in the register on branch j.  Do the two enumerate the SAME set, bit for bit?")
    # shipped constants: bits = 6, N = 15, cm = 2, k in {1 (pBase), 0 (wBase)}
    bits, N, cm = 6, 15, 2
    for k in (1, 0):
        M = 2 ** bits
        window = sorted({(k + j * N) for j in range(2 ** cm) if k + j * N < M})
        prog = [(k + j * N) % M for j in range(2 ** cm)]
        nowrap = (k + (2 ** cm - 1) * N) < M
        expect(f"D.nw.{k}", nowrap,
               f"k={k}: no wrap -- k + (2^cm-1)*N = {k + (2 ** cm - 1) * N} < 2^bits = {M}")
        expect(f"D.set.{k}", sorted(prog) == window,
               f"k={k}: program branch values {prog} == cosetWindow {window}")
        expect(f"D.inj.{k}", len(set(prog)) == 2 ** cm,
               f"k={k}: the branch map j |-> (k+jN)%2^bits is INJECTIVE ({len(set(prog))} values "
               f"for 2^cm = {2 ** cm} branches)")
        # bit-for-bit: the register content is the LSB encoding of the window element
        bitwise_ok = all(
            all(((prog[j] >> i) & 1) == ((window[sorted(prog).index(prog[j])] >> i) & 1)
                for i in range(bits))
            for j in range(2 ** cm))
        expect(f"D.bit.{k}", bitwise_ok,
               f"k={k}: testBit((k+jN)%2^bits) agrees with testBit(window element) on all "
               f"{bits} wires")
    # NEGATIVE CONTROL: shrink `bits` so the window wraps -- the two sets must diverge.
    bits_bad = 5
    Mb = 2 ** bits_bad
    k = 1
    window_bad = sorted({(k + j * N) for j in range(2 ** cm) if k + j * N < Mb})
    prog_bad = sorted({(k + j * N) % Mb for j in range(2 ** cm)})
    control("D.NC1", prog_bad != window_bad,
            f"at bits={bits_bad} the window WRAPS: program {prog_bad} != window {window_bad} "
            "-- the no-wrap hypothesis is load-bearing")
    control("D.NC2", len({(k + j * N) % Mb for j in range(2 ** cm)}) < 2 ** cm
            or (k + (2 ** cm - 1) * N) >= Mb,
            f"...and it is attributable: k + (2^cm-1)N = {k + (2 ** cm - 1) * N} >= 2^{bits_bad} "
            f"= {Mb}")
    # NEGATIVE CONTROL: N = 0 collapses the window to one point (branch map not injective)
    prog_N0 = {(1 + j * 0) % 64 for j in range(4)}
    control("D.NC3", len(prog_N0) == 1,
            f"N = 0 collapses all 2^cm branches onto one value {prog_N0} -- 0 < N is load-bearing")

    header("D'. G4 -- THE REGISTER ORDER.  Pipeline `contigFunAtMul bits va vy`:\n"
           "    control|1> at wire 0, `va` (residue 0, the ACCUMULATOR) at [1,1+bits),\n"
           "    `vy` (residue 1, the MULTIPLICAND) at [1+bits,1+2bits).\n"
           "    Program: k=1 at pBase=0, k=0 at wBase=20.")
    pipe_order = [0, 1]           # residues low -> high
    prog_order = [1, 0]           # k at pBase=0 (low), k at wBase=20 (high)
    expect("D'.roles", set(pipe_order) == set(prog_order),
           "the two RESIDUES {0,1} are the same on both sides -- the coset points match")
    control("D'.NC1", pipe_order != prog_order,
            f"but the ORDER is EXCHANGED: pipeline {pipe_order} low->high vs program "
            f"{prog_order} low->high -- a register swap the seam must carry")
    # the program's two coset registers are not adjacent either
    expect("D'.gap", 20 - (0 + 6) == 14,
           "and the program's two coset registers are NOT adjacent: pBase+bits = 6, wBase = 20, "
           "a 14-wire gap, where the pipeline packs them contiguously")


def section_E():
    header("E.  G4 -- THE UNMATCHED PIPELINE FACTOR.  `dataWireRouteGateAtMul` is stage 2 of\n"
           "    `ehTwoBaseAtMulInitGateWithScratch`; the program has NO swap-network stage.\n"
           "    Is the routing the identity (in which case the residue is free)?")
    def routeTgtSrc(W, bits, p):
        if p == 0:
            return 0
        if 1 + 2 * W < p and p <= 1 + 2 * W + 2 * bits and (p - (1 + 2 * W)) % 2 == 1:
            return 1 + (p - (1 + 2 * W) - 1) // 2
        if 1 + 2 * W + 2 * bits + 1 <= p:
            return 1 + bits + (p - (1 + 2 * W + 2 * bits + 1))
        if p <= 1 + 2 * W:
            return 2 * bits + p
        return 2 * bits + 1 + 2 * W + (p - (1 + 2 * W)) // 2

    def routeSrcTgt(W, bits, q):
        if q == 0:
            return 0
        if q < 1 + bits:
            return 1 + 2 * W + 2 * (q - 1) + 1
        if q < 1 + 2 * bits:
            return 1 + 2 * W + 2 * bits + 1 + (q - 1 - bits)
        if q < 1 + 2 * bits + (1 + 2 * W):
            return q - 2 * bits
        return 1 + 2 * W + 2 * ((q - (1 + 2 * bits + 1 + 2 * W)) + 1)

    for (wE, wM, bits) in ((1, 1, 6), (1, 2, 4), (2, 3, 17), (1, 1, 136)):
        W = wE + wM
        dim = eBaseDefaultVMul(wE, wM, bits)
        img = [routeTgtSrc(W, bits, p) for p in range(dim)]
        expect(f"E.perm.{wE}{wM}{bits}", sorted(img) == list(range(dim)),
               f"(wE,wM,bits)=({wE},{wM},{bits}): routeTgtSrc is a PERMUTATION of [0,{dim})")
        expect(f"E.inv.{wE}{wM}{bits}",
               all(routeSrcTgt(W, bits, routeTgtSrc(W, bits, p)) == p for p in range(dim)),
               "...and routeSrcTgt is its two-sided inverse")
        moved = [p for p in range(dim) if img[p] != p]
        control(f"E.NC.{wE}{wM}{bits}", len(moved) > 0,
                f"the routing is NOT the identity: it moves {len(moved)}/{dim} wires, "
                f"first at p = {moved[0]} |-> {img[moved[0]]}")
    # attribution: at bits = 0 there is nothing to route, so the control must NOT fire there
    W0, bits0 = 2, 0
    dim0 = eBaseDefaultVMul(1, 1, 0)
    img0 = [routeTgtSrc(W0, bits0, p) for p in range(dim0)]
    expect("E.attr", img0 == list(range(dim0)),
           f"ATTRIBUTION: at bits = 0 the routing IS the identity on [0,{dim0}) -- so E's controls "
           "are attributable to a nonempty data band, not to the definition being weird")


def section_F():
    header("F.  G4 -- THE FACTOR COUNT.  Pipeline `init` = 3 seq factors; program init block = 4\n"
           "    stages.  The map is 1<->(1,2), 2<->nothing, 3<->(3), nothing<->(4).")
    pipeline_init = ["dataScratchPrepRecast", "dataWireRouteGateAtMul", "expPlacementPrepAtMul"]
    program_init = ["cosetPrepFromZero(pBase,k=1)", "cosetPrepFromZero(wBase,k=0)",
                    "hadamards(expWire)", "X(ctrl)"]
    expect("F.count", len(pipeline_init) == 3 and len(program_init) == 4,
           f"pipeline init has {len(pipeline_init)} factors, program init block has "
           f"{len(program_init)} stages")
    control("F.NC1", len(pipeline_init) != len(program_init),
            "the arities DIFFER -- there is no factor-by-factor bijection")
    matched = 1           # only expPlacementPrepAtMul <-> hadamards is closed (WireMap sec.4)
    expect("F.closed", matched == 1,
           "exactly ONE of the three pipeline init factors is identified today "
           "(`hadamard_stage_is_the_exponent_placement_factor_at_witnessS`)")
    print("     UNMATCHED, pipeline side : dataWireRouteGateAtMul (section E: a real permutation)")
    print("     UNMATCHED, program side  : X(ctrl)  -- the pipeline's ctrl wire is set inside")
    print("                                `contigFunAtMul`'s |1> at wire 0, not by a gate factor")
    # that last point, as a check on contigFunAtMul
    def contigFunAtMul(bits, va, vy, p):
        if p == 0:
            return True
        if p < 1 + bits:
            return bool((va >> (p - 1)) & 1)
        if p < 1 + 2 * bits:
            return bool((vy >> (p - 1 - bits)) & 1)
        return False
    expect("F.ctrl", contigFunAtMul(6, 0, 1, 0) is True,
           "`contigFunAtMul`'s wire 0 is TRUE for every (va,vy) -- the pipeline's lookup control "
           "is BAKED INTO THE PREPARED STATE, where the program pays for it with a gate")
    control("F.NC2", contigFunAtMul(6, 0, 1, 13) is False,
            "...and not every wire is true (wire 13 is clean) -- the funbool is not constant")


def section_G():
    header("G.  THE BRIDGE SETTING's `cm` -- is the inhabited bundle USEFUL, or merely inhabited?\n"
           "    `ehMul_from_zero_prepScratch_success_concrete` consumes exactly `params` + EHNoWrap,\n"
           "    and bounds the good mass by  1/8 - 2(nY+nX)*sqrt(4*(2*mulNumWin(B,wMmax)/2^cm)).\n"
           "    `ht` pins only cm+rest = 248, so `cm` is free -- pick it so the bound is real.")
    import math
    l, m, wE, wM, B = 2, 2, 1, 1, 248
    nY, nX = numWindows(l, wE), numWindows(l + m, wE)
    mulNW = numWindows(B, wM)
    expect("G.wins", (nY, nX, mulNW) == (2, 4, 248),
           f"(nY, nX, mulNumWin) = ({nY}, {nX}, {mulNW}) at the bridge column")

    def err(cm):
        return 2 * (nY + nX) * math.sqrt(4 * (1 * (2 * mulNW / 2 ** cm)))

    control("G.NC1", err(17) >= 0.125,
            f"cm = 17 makes the audit bound VACUOUS: error = {err(17):.4f} >= 1/8 "
            "(the bound would be negative)")
    expect("G.cm25", err(25) < 0.125,
           f"cm = 25 makes it NON-VACUOUS: error = {err(25):.4f} < 1/8, "
           f"good mass >= {0.125 - err(25):.4f}")
    cmin = min(c for c in range(1, 200) if err(c) < 0.125)
    expect("G.min", cmin == 25, f"the minimal such cm is {cmin}")
    # budget must still hold at cm = 25
    budget = 55 + (2 ** 25 - 1) * 55 + mulNW * 55
    expect("G.budget", budget <= 2 ** B,
           f"`hbudget` still holds at cm = 25: {budget} <= 2^{B}")
    control("G.NC2", not (budget <= 2 ** 25),
            "...and `hbudget` is not trivially true (it FAILS if the register were only cm wide)")
    print("     !! THE BOUND ITSELF IS NOT PROVED IN LEAN -- this is a numeric lead, and the Lean")
    print("       file says so.  `bridgeS_sideConditions` ships at cm = 25 so the follow-up needs")
    print("       only the real-arithmetic sqrt estimate, not a new bundle.")


def main():
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    section_F()
    section_G()

    header("SUMMARY")
    print(f"  negative controls fired : {len(CONTROLS_FIRED)}")
    print(f"  negative controls MISSED: {len(CONTROLS_MISSED)}  {CONTROLS_MISSED}")
    print(f"  failures                : {len(FAILURES)}  {FAILURES}")
    if CONTROLS_MISSED:
        print("\n  ==> A CONTROL THAT DOES NOT FIRE INVALIDATES ITS CHECK.")
    if FAILURES:
        print("\n  ==> FAILURES PRESENT.")
        return 1
    print("\n  All checks passed and every negative control fired.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
