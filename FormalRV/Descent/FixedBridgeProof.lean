/-
  FormalRV.Descent.FixedBridgeProof
  ─────────────────────────────────
  **THE BRIDGE, CLOSED — FOR A PROGRAM WHOSE SWAP CASCADE SITS ON THE QFT's *INPUT* SIDE.**

  ## ANSWER, UP FRONT

  * The phase-marginal bridge is now a **THEOREM** (§5, `frame_phase_marginal_bridge`), with no
    residual hypothesis, and the success bound of §6 (`frameSuccessProb_ge_kappa`) is
    **UNCONDITIONAL** — no bridge hypothesis, no `and` with a pre-existing bound, and the compiled
    `PPMProg` `exactShorPPMFrame` is the subject of the statement.
  * The reason it closes is §4's `frameBracket_eq_verifiedOp`: the compiled bracket of the fixed
    program **EQUALS** `FamBridgeProof.verifiedOp` on the nose — no `WidthTransport.bitRevResidual`
    is inserted anywhere, so `FamBridgeProof.SwapCascadeResidual` has nothing left to ask for.
  * ⚠⚠ **IT DOES NOT CLOSE FOR `ExactShorPPMFixed.exactShorPPMFixed`, AND THAT IS A CORRECTION,
    NOT A CAVEAT.**  That program appends the cascade AFTER the ladder; §7 proves the conjugated
    stage-3 factor is then `scalar • (bitRevResidual · QFTinv · bitRevResidual)`.  The RIGHT-hand
    (input-side) factor — the one `FamBridgeProof.no_scalar_repairs_the_insertion` refutes — is
    UNCHANGED; appending only adds a second factor on the LEFT, which permutes the outcome LABELS.
    That second factor is not harmless either, since `SQIRPort.r_found` is not bit-reversal
    invariant: measured, appending moves the good-set mass from `0.2500` to `0.5873`, not to `1`.
    The cascade has to go **BEFORE** the ladder
    (`frameRots m = bitRevCascadeRots m ++ exactIQFTRots m`).  §0 measures both orders; §B has the
    numbers.

  ## §A. WHY THE ORDER IS THE OPPOSITE OF THE PREVIOUS RUNG'S

  Two different equations are at stake and they want opposite orders.

  * At ambient width exactly `m`, `ExactQFTFull.exactIQFTFull_denote` asks for
    `denoteSeq m ? = scalar • uc_eval (QFTinv m)` — a matrix in the rotation IR's **LSB** frame set
    equal to a SQIR object, which lives in the **MSB** frame.  `exactIQFT_denote` gives
    `denoteSeq m (exactIQFTRots m) = c • (revPerm m * uc_eval (QFTinv m))`, whose `revPerm` is on
    the LEFT, so a left multiplication kills it: **append**.
  * The PROGRAM never uses that equation.  Its stage operator
    `denoteSeq W Q * applyMat W g * hLayerMat W (k+1)` is compared with the verified
    `uc_eval (QFTinv) * uc_eval (shorOracleStage) * uc_eval (npar_H)` **factor by factor after
    conjugation by `revPerm W`** (`FamWidthTransport.revPerm_conj_mul3`,
    `stage_triple_transport`).  The relevant equation is therefore
    `revPerm W * denoteSeq W ? * revPerm W = scalar • uc_eval (QFTinv (k+1))`, and the repo's own
    `FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT` says the swap-free ladder gives
    `c⁻¹ • (uc_eval (QFTinv mm) * bitRevResidual mm anc)` — `bitRevResidual` on the **RIGHT**, i.e.
    on the QFT's INPUT.  Killing a RIGHT factor needs a right multiplication, which in list terms
    (`denoteSeq n (rs ++ ss) = denoteSeq n ss * denoteSeq n rs`) is a **PREPEND**.

  Conjugation by `revPerm` moves the reversal from the output side to the input side, and that is the
  whole of the discrepancy.  Both statements are true; only one of them is the program's.

  ## §B. THE ACCEPTANCE TEST — measured, all four orders, before AND after

  Float model of the `(N, a, m) = (15, 7, 4)` phase marginal (`ord = 4`, good set `{0,4,8,12}`),
  `#guard`ed in §0.3 and independently reproduced by a full state-vector simulation of the actual
  compiled program (the repo's own ladder, the repo's own `revIndex` oracle, the repo's own
  `r_found` reading — i.e. `phaseMarg` scored at `bitReverseVal (k+1) x`):

      stage-3 list                              support   mass{0,4,8,12}
      ideal  uc_eval (QFTinv 4)                     4         1.0000
      exactIQFTRots 4                (the defect)  13         0.2500     ← the lead's signature
      exactIQFTRots 4 ++ cascade     (APPEND)      13         0.5873     ← `ExactShorPPMFixed`
      cascade ++ exactIQFTRots 4     (PREPEND)       4         1.0000     ← this file

  At `(N, a, m) = (15, 2, 8)`: defect support 193 mass 0.2500; APPEND support 193 mass 0.5765;
  PREPEND support 4 mass 1.0000.  Pointwise over `(N,a,m)` ∈ {(15,7,4), (15,2,4), (15,7,5),
  (15,2,6), (21,2,5), (21,4,5), (35,3,5)} the PREPEND distribution equals the ideal one to
  `max|dP| = 0` while APPEND never does.

  ⚠ `(21,4,5)` is a NEGATIVE CONTROL worth recording: there the DEFECTIVE program ALSO matches the
  ideal exactly (`max|dP| = 0`).  I do not claim to know why, and the point does not depend on
  knowing: a single parameter pair can pass by accident, which is why the table is a sweep and why
  the Lean-side evidence is the closed form of §3, not the table.

  ## §C. HOW THE REPAIR IS EXPRESSED — and why it is not a second program layer

  Prepending the cascade to the inverse-QFT list is *the same list* as appending it to the ORACLE
  list, because `gateRots (.seq g h) = gateRots g ++ gateRots h` and
  `qpeRotsOver k oracle Q = (hLayerRots k).map ofRot ++ (oracle.map ofRot ++ Q)`.  So the fixed
  program is written as `ExactShorPPM.exactShorPPM` at the gate
  `famOracleGate ⨾ bitRevG (k+1) ((k+1)/2)`, and §1's `exactShorPPMFrame_eq_shorPPMOver` proves
  (by `List.append_assoc`) that this IS
  `ExactShorPPMFixed.shorPPMOver … (bitRevCascadeRots (k+1) ++ exactIQFTRots (k+1))`.

  That is not a trick to dodge work: it is what makes the ENTIRE pre-existing Born layer —
  `PPMBorn.exactShorPPM_phase_marginal`, `PPMSuccess.ppmAcceptWeight_eq`,
  `PPMSuccess.ppmSuccess_denominator` — apply to the fixed program by INSTANTIATION, since every one
  of them is already parametric in the oracle gate `g` and needs nothing of it but `opsOK` and
  `width ≤ n`.  No Born theorem is restated here.

  ## §D. HONEST SCOPE — what is NOT claimed

  * The clean-control-ancilla hypothesis is **IRREMOVABLE** and is discharged here only for the one
    input `FamInputStateRev.famInitStateRev` (via `famInitStateRev_clean`).  A bridge for an
    arbitrary `ψ` would still carry it, exactly as `FamBridgeProof`'s does.
  * The capstone's number theory is `SuccessBound.compilerOracle_success_bound_relaxed` reached
    through `WholeProgramExact.exactPPMShor_succeeds_relaxed`, so it inherits `BasicSettingRelaxed`,
    `VerifiedCircuitSizing` and `a * ainv % N = 1` as hypotheses on the PARAMETERS.  Those are the
    paper's own arithmetic side conditions, not a bridge; the RELAXED setting is used precisely
    because the strict one forces `2 ^ bits = 2 * N` (no odd modulus).
  * `Gate`-IR faithfulness of the multiplier itself (`ShorCapstone` §D.6) is untouched, and
    magic-state synthesis for rotation depth `≥ 4` remains the named contract `ExactQFTInPPM` §C
    records.  The repair is Clifford, so it changes neither.
  * §0's tables are a FLOAT MODEL: they validate WHICH matrix is the target.  That the fixed list
    reaches it is §3's `revPerm_conj_denoteSeq_frameRots`, a theorem.
  * No pre-existing module is edited; `FormalRV.lean` is untouched.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide` in any parameter-binding theorem.
-/
import FormalRV.Descent.FamBridgeProof
import FormalRV.Descent.ExactShorPPMFixed
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000

namespace FormalRV.Descent.FixedBridgeProof

open FormalRV.Framework FormalRV.PauliRotation FormalRV.BQAlgo FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq denoteSeq_append denoteSeq_ofRot_map)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots exactIQFTPhase exactIQFTPhase_ne_zero
  rungPhase ladderPhaseOf foldl_phase_seed exactLadderPhase exactCountdownPhase)
open FormalRV.Descent.ExactQFTFull (bitRevCascadeRots exactIQFTRotsFull opsOK_cascade width_cascade
  denoteSeq_bitRevCascadeRots gphase_ne_zero)
open FormalRV.Descent.BitRevDict (bitRevG)
open FormalRV.Descent.Dictionary (revPerm revFin revFin_val revPerm_mul_self)
open FormalRV.Descent.WidthTransport (bitRevResidual bitRevResidual_mul_self kronSq_smul_left
  denoteSeq_width_transport)
open FormalRV.Descent.FamWidthTransport (famAnc stageScalar CleanAncSupported actMat FixesAbove
  ReadsBelow SectorPreserving)
open FormalRV.Descent.PPMSuccessFam (famWidth famOracleGate famBody ctrlAct)
open FormalRV.Descent.PPMSuccess (phaseMarg)
open FormalRV.Descent.BitRevCancel (highMarg)
open FormalRV.Descent.PPMBorn (nrm2 stateFactor stateFactor_pos bornTotalPPM)
open FormalRV.Descent.ExactShorPPMFixed (qpeRotsOver shorPPMOver)
open FormalRV.Shor.ShiftBaseCom (kronSq)
open FormalRV.Resource
open Matrix

/-! ## §0. NUMERIC VALIDATION FIRST — the ORDER, measured before anything is proved.

Per the repo's standing rule, and specifically because the previous rung shipped the opposite order:
the four candidate stage-3 factors are modelled and scored BEFORE §3 proves anything about them. -/

/-! ### §0.1 The list-order convention, pinned decidably (not read off a docstring).

`RotN.denoteSeq n (rs ++ ss) = denoteSeq n ss * denoteSeq n rs`, so the FIRST list element is
applied FIRST and sits RIGHTMOST in the matrix product.  On a NON-COMMUTING gate pair the two
orders give different Boolean answers, which pins the direction. -/
#guard Gate.applyNat (.seq (.X 0) (.CX 0 1)) (fun _ => false) 1 == true
#guard Gate.applyNat (.seq (.CX 0 1) (.X 0)) (fun _ => false) 1 == false
#guard gateRots (.seq (.X 0) (.CX 0 1)) == gateRots (.X 0) ++ gateRots (.CX 0 1)
#guard gateRots (.seq (.X 0) (.CX 0 1)) != gateRots (.seq (.CX 0 1) (.X 0))

/-! ### §0.2 THE FOUR MODELS.

Float model of the `m = 4`, `N = 15`, `a = 7` QPE phase marginal (`ord = 4`).  The pre-measurement
state is `(1/4) Σ_{x<16} |x⟩|7^x mod 15⟩` with `x` the reading in which the oracle's accumulated
power is `x` (this is what `revIndex` buys, and it is why `revIndex` must be KEPT).  The phase
register is then hit by `U[y,x] = (1/16)·ω^{ρ(y)·γ(x)}`, `ω = e^{-2πi/16}`, and the marginal is
`p(y) = Σ_w |Σ_{x : 7^x = w} U[y,x]|²`.

A ROW relabel is `ρ = bitReverseVal 4` (an OUTCOME relabelling); a COLUMN relabel is
`γ = bitReverseVal 4` (an INPUT-side reversal, the harmful one).  The four stage-3 factors are:

    ideal / PREPEND  `revPerm · L · revPerm` = `invDFT`      (ρ, γ) = (id,   id  )
    the defect       `L`                     = `invDFT·rev`  (ρ, γ) = (id,   brev)
    APPEND           `rev · L`               = `rev·invDFT·rev` (ρ, γ) = (brev, brev)
    output-only      —                                       (ρ, γ) = (brev, id  )

⚠ The previous rung's table identified the DEFECT with the `(brev, id)` row (support 4, mass 0.25).
That row is not the compiled program's: the compiled program is `(id, brev)`, support 13 — which is
exactly the signature the lead measured independently.  The `(brev, brev)` row, which is what
APPENDING actually produces, was not modelled there at all.  It is modelled here. -/

private def piF : Float := 3.14159265358979323846

/-- `ω^t = e^{-2πi t/16}` as a `(re, im)` pair. -/
private def w16 (t : Nat) : Float × Float :=
  let a : Float := -2.0 * piF * ((t % 16).toFloat) / 16.0
  (Float.cos a, Float.sin a)

/-- `7^x mod 15` — the modexp orbit, period 4. -/
private def orb (x : Nat) : Nat := 7 ^ x % 15

private def ampSum (rho gam : Nat → Nat) (y w : Nat) : Float × Float :=
  ((List.range 16).filter (fun x => orb x == w)).foldl
    (fun acc x => (acc.1 + (w16 (rho y * gam x)).1, acc.2 + (w16 (rho y * gam x)).2)) (0.0, 0.0)

private def probY (rho gam : Nat → Nat) (y : Nat) : Float :=
  (((List.range 15).map (fun w =>
      let c := ampSum rho gam y w; c.1 * c.1 + c.2 * c.2)).foldl (· + ·) 0.0) / 256.0

private def supportOf (rho gam : Nat → Nat) : Nat :=
  ((List.range 16).filter (fun y => probY rho gam y > 1e-9)).length

private def massGood (rho gam : Nat → Nat) : Float :=
  ([0, 4, 8, 12] : List Nat).foldl (fun acc y => acc + probY rho gam y) 0.0

private def totalMass (rho gam : Nat → Nat) : Float :=
  ((List.range 16).map (probY rho gam)).foldl (· + ·) 0.0

private def massBand (rho gam : Nat → Nat) (o : Nat) : Float :=
  ([0, 4, 8, 12] : List Nat).foldl (fun acc y => acc + probY rho gam (y + o)) 0.0

private def idN : Nat → Nat := fun x => x
private def brev4 : Nat → Nat := FormalRV.Framework.bitReverseVal 4

/-! ### §0.3 THE TABLE.  All four models are normalised, so "lost mass" is meaningful. -/
#guard (totalMass idN idN - 1.0).abs < 1e-9
#guard (totalMass idN brev4 - 1.0).abs < 1e-9
#guard (totalMass brev4 brev4 - 1.0).abs < 1e-9
#guard (totalMass brev4 idN - 1.0).abs < 1e-9

/-! **IDEAL, and PREPEND (this file): PEAKED.** -/
#guard supportOf idN idN == 4
#guard (massGood idN idN - 1.0).abs < 1e-9

/-! **THE DEFECT** (`exactIQFTRots` alone) — input-side, the lead's measured signature. -/
#guard supportOf idN brev4 == 13
#guard (massGood idN brev4 - 0.25).abs < 1e-9

/-! **APPEND** (`ExactShorPPMFixed`) — STILL 13 outcomes, and the mass is NOT restored. -/
#guard supportOf brev4 brev4 == 13
#guard (massGood brev4 brev4 - 0.587272).abs < 1e-5
#guard massGood brev4 brev4 < 0.6

/-! …and it is not the `(brev, id)` output-only relabel either, which is the row the previous rung
identified the compiled program with.  Distinguishing the two is the whole point of the support
column: `(brev, id)` keeps support 4, the real defect does not. -/
#guard supportOf brev4 idN == 4
#guard (massGood brev4 idN - 0.25).abs < 1e-9
#guard supportOf idN brev4 != supportOf brev4 idN

/-! **NEGATIVE CONTROLS on the good set.**  The adjacent bands carry no mass in the ideal/PREPEND
model, so `massGood = 1` is a claim about the RIGHT outcomes; a right total on a wrong band cannot
pass. -/
#guard massBand idN idN 1 < 1e-9
#guard massBand idN idN 2 < 1e-9
#guard massBand idN idN 3 < 1e-9
/-! …and both broken models put mass exactly where the ideal one has zeros. -/
#guard massBand idN brev4 1 > 0.2
#guard massBand brev4 brev4 1 > 0.03

/-! ### §0.4 The two candidate lists are genuinely different objects. -/
#guard bitRevCascadeRots 4 ++ exactIQFTRots 4 != exactIQFTRotsFull 4
#guard (bitRevCascadeRots 4 ++ exactIQFTRots 4).take 18 == bitRevCascadeRots 4
#guard (exactIQFTRotsFull 4).take 18 != bitRevCascadeRots 4
#guard (bitRevCascadeRots 4 ++ exactIQFTRots 4).length == (exactIQFTRotsFull 4).length

/-! ## §1. THE OBJECTS. -/

/-- **THE FIXED INVERSE-QFT LIST.**  The bit-reversal SWAP cascade **BEFORE** the swap-free exact
ladder — applied FIRST, hence rightmost in the matrix product, hence on the QFT's INPUT side, which
is the side `FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT` puts the residual on. -/
def frameRots (m : Nat) : List RotN := bitRevCascadeRots m ++ exactIQFTRots m

/-- The cascade as a `Gate` (`BitRevDict.bitRevG`, `3` CNOTs per SWAP, `m/2` SWAPs). -/
def cascadeGate (m : Nat) : Gate := bitRevG m (m / 2)

/-- **THE FRAMED ORACLE GATE.**  `PPMSuccessFam.famOracleGate` — unchanged, `revIndex` and all —
followed by the cascade.  §1.2 proves that composing the cascade onto the ORACLE is the same
rotation list as prepending it to the inverse-QFT stage. -/
def framedOracleGate (k bits N a ainv : Nat) : Gate :=
  Gate.seq (famOracleGate k bits N a ainv) (cascadeGate (k + 1))

/-- **★★★ THE FIXED FAMILY PROGRAM.**  `ExactShorPPM.exactShorPPM` at the framed gate, on the SAME
register `famWidth k bits N a ainv` as `PPMSuccessFam.exactShorPPMFam`. -/
noncomputable def exactShorPPMFrame (k bits N a ainv anc : Nat) : PPMProg :=
  exactShorPPM (famWidth k bits N a ainv) k (k + 1) anc (framedOracleGate k bits N a ainv)

/-! ### §1.1 Side conditions of the fixed list and the framed gate. -/

theorem cascade_axisOK (n m : Nat) (hmpos : 0 < m) (hm : m ≤ n) :
    ∀ r ∈ bitRevCascadeRots m, AxisOK n r :=
  ExactShorPPM.gateRots_axisOK (bitRevG m (m / 2)) (opsOK_cascade m hmpos) n
    (le_trans (width_cascade m hmpos) hm)

theorem frameRots_axisOK (n m : Nat) (hm : m ≤ n) (hmpos : 0 < m) :
    ∀ r ∈ frameRots m, AxisOK n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact cascade_axisOK n m hmpos hm r h
  · exact ExactShorPPM.exactIQFTRots_axisOK n m hm r h

theorem opsOK_seq (g h : Gate) : opsOK (Gate.seq g h) = (opsOK g && opsOK h) := rfl

theorem framedOracleGate_opsOK (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (framedOracleGate k bits N a ainv) = true := by
  have h1 := FormalRV.Descent.PPMSuccessFam.famOracleGate_opsOK k bits N a ainv
    hbits hN_pos hN hN2
  have h2 : opsOK (cascadeGate (k + 1)) = true := opsOK_cascade (k + 1) (Nat.succ_pos k)
  unfold framedOracleGate
  rw [opsOK_seq, h1, h2]
  rfl

theorem framedOracleGate_width_le (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    FormalRV.Resource.width (framedOracleGate k bits N a ainv) ≤ famWidth k bits N a ainv := by
  have h1 := FormalRV.Descent.PPMSuccessFam.famOracleGate_width_le k bits N a ainv
    hbits hN_pos hN hN2
  have h2 : FormalRV.Resource.width (cascadeGate (k + 1)) ≤ k + 1 :=
    width_cascade (k + 1) (Nat.succ_pos k)
  have h3 : k + 1 ≤ famWidth k bits N a ainv :=
    FormalRV.Descent.PPMSuccessFam.phase_le_famWidth k bits N a ainv
  show max (FormalRV.Resource.width (famOracleGate k bits N a ainv))
      (FormalRV.Resource.width (cascadeGate (k + 1))) ≤ _
  omega

/-! ### §1.2 ★★★ THE ANCHOR: THE REPAIR IS A STAGE-3 **PREPEND**.

`gateRots (.seq g h) = gateRots g ++ gateRots h` (`rfl`) and
`qpeRotsOver k oracle Q = (hLayerRots k).map ofRot ++ (oracle.map ofRot ++ Q)`, so composing the
cascade onto the ORACLE gate produces LITERALLY the list one gets by prepending the cascade to the
inverse-QFT stage.  This is what lets the pre-existing Born layer apply verbatim (§D). -/

theorem qpeRots_framed_eq_over (k : Nat) (g : Gate) :
    exactQpeRotsN (k + 1) (gateRots (Gate.seq g (cascadeGate (k + 1))))
      = qpeRotsOver (k + 1) (gateRots g) (frameRots (k + 1)) := by
  show (hLayerRots (k + 1)).map ofRot
        ++ ((gateRots g ++ gateRots (cascadeGate (k + 1))).map ofRot ++ exactIQFTRots (k + 1))
      = (hLayerRots (k + 1)).map ofRot
        ++ ((gateRots g).map ofRot
              ++ ((gateRots (cascadeGate (k + 1))).map ofRot ++ exactIQFTRots (k + 1)))
  rw [List.map_append, List.append_assoc]

/-- …and therefore the compiled `PPMProg` at the framed gate IS
`ExactShorPPMFixed.shorPPMOver` at the PREPENDED stage-3 list. -/
theorem exactShorPPMFrame_eq_shorPPMOver (k bits N a ainv anc : Nat) :
    exactShorPPMFrame k bits N a ainv anc
      = shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc (famOracleGate k bits N a ainv)
          (frameRots (k + 1)) := by
  show lowerFlatN (famWidth k bits N a ainv) 0
        (exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv)))
      ++ Prims.measurePhasePPM anc
          (PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0
            (exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv))))) (k + 1)
    = _
  rw [show framedOracleGate k bits N a ainv
        = Gate.seq (famOracleGate k bits N a ainv) (cascadeGate (k + 1)) from rfl,
      qpeRots_framed_eq_over k (famOracleGate k bits N a ainv)]
  rfl

/-- **THE ORACLE IS THE SAME OBJECT** — the repair adds `cascadeGate (k+1)` and changes nothing
else, at the same register width.  (`rfl`, stated so no reader takes it on trust.) -/
theorem framedOracleGate_extends_famOracleGate (k bits N a ainv : Nat) :
    framedOracleGate k bits N a ainv
      = Gate.seq (famOracleGate k bits N a ainv) (bitRevG (k + 1) ((k + 1) / 2)) := rfl

/-! ### §1.3 Well-formedness and the per-branch denotation — by INSTANTIATION. -/

theorem exactShorPPMFrame_wf (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (exactShorPPMFrame k bits N a ainv anc) = true :=
  exactShorPPM_wf (famWidth k bits N a ainv) k (k + 1) anc
    (FormalRV.Descent.PPMSuccessFam.phase_le_famWidth k bits N a ainv) _
    (framedOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (framedOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)

/-! ## §2. THE SCALARS.  The bridge is an EQUALITY, so the prefactors must multiply to `1`.

`PPMSuccess.ppmAcceptWeight_eq` carries the prefactor
`normSq (gphase g · ((−i)·(√2/2))^(k+1))` and §3's transport produces `stageScalar (k+1)`.  Their
product is `1`, and that is a fact about `|exactIQFTPhase m|` which the repo proves nowhere — only
`exactIQFTPhase_ne_zero`.  §2 supplies it, by the same induction skeleton as the `_ne_zero` chain. -/

theorem normSq_phaseC (θ : ℝ) : Complex.normSq (phaseC θ) = 1 := by
  rw [phaseC_eq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Every `Gate`'s tracked global phase is a unit. -/
theorem normSq_gphase : ∀ g : Gate, Complex.normSq (gphase g) = 1 := by
  intro g
  induction g with
  | I => simp [gphase]
  | X q =>
      show Complex.normSq (-Complex.I) = 1
      simp [Complex.normSq_apply]
  | CX c t => exact normSq_phaseC _
  | CCX a b t =>
      show Complex.normSq (-(phaseC (-(Real.pi / 8)))) = 1
      rw [Complex.normSq_neg]
      exact normSq_phaseC _
  | seq g h ihg ihh =>
      show Complex.normSq (gphase g * gphase h) = 1
      rw [Complex.normSq_mul, ihg, ihh, mul_one]

theorem normSq_rungPhase (t k : Nat) : Complex.normSq (rungPhase t k) = 1 :=
  normSq_phaseC _

theorem normSq_ladderPhaseOf (t : Nat) :
    ∀ l : List Nat, Complex.normSq (ladderPhaseOf t l) = 1 := by
  intro l
  induction l with
  | nil => simp [ladderPhaseOf]
  | cons x xs ih =>
      show Complex.normSq (xs.foldl (fun (z : ℂ) k => rungPhase t k * z)
        (rungPhase t x * 1)) = 1
      rw [foldl_phase_seed t xs (rungPhase t x * 1), Complex.normSq_mul, ih, Complex.normSq_mul,
        normSq_rungPhase]
      simp

private theorem normSq_sqrt2_half : Complex.normSq (((Real.sqrt 2 / 2 : ℝ) : ℂ)) = 1 / 2 := by
  rw [Complex.normSq_ofReal]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [h]

private theorem normSq_sqrt2_half' : Complex.normSq ((Real.sqrt 2 / 2 : ℂ)) = 1 / 2 := by
  rw [show (Real.sqrt 2 / 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact normSq_sqrt2_half

theorem normSq_exactLadderPhase (n t : Nat) :
    Complex.normSq (exactLadderPhase n t) = 1 / 2 := by
  show Complex.normSq (((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ))
    * ladderPhaseOf t (List.range' (t + 1) (n - (t + 1)))) = 1 / 2
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_ladderPhaseOf, normSq_sqrt2_half, mul_one]
  simp [Complex.normSq_apply]

theorem normSq_exactCountdownPhase (n : Nat) :
    ∀ k, Complex.normSq (exactCountdownPhase n k) = (1 / 2 : ℝ) ^ k := by
  intro k
  induction k with
  | zero => simp [exactCountdownPhase]
  | succ i ih =>
      show Complex.normSq (exactCountdownPhase n i * exactLadderPhase n i) = _
      rw [Complex.normSq_mul, ih, normSq_exactLadderPhase, pow_succ]

/-- **★★ THE MODULUS OF THE LADDER'S SCALAR.**  `|exactIQFTPhase m|² = 2^(−m)` — one factor of
`√2/2` per Hadamard, and nothing else.  Not in the repo before: `ExactQFTInPPM` proves only
`exactIQFTPhase_ne_zero`, and `ExactQFTFull` §C explicitly records that unit-modulus is NOT
proved. -/
theorem normSq_exactIQFTPhase (m : Nat) :
    Complex.normSq (exactIQFTPhase m) = (1 / 2 : ℝ) ^ m :=
  normSq_exactCountdownPhase m m

/-- `|stageScalar m|² = 2^m`. -/
theorem normSq_stageScalar (m : Nat) : Complex.normSq (stageScalar m) = (2 : ℝ) ^ m := by
  have hp : Complex.normSq ((Real.sqrt 2 / 2 : ℂ) ^ m) = (1 / 2 : ℝ) ^ m := by
    rw [map_pow, normSq_sqrt2_half']
  have h3 : Complex.normSq ((((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ ^ m) = (2 : ℝ) ^ m := by
    rw [map_pow, map_inv₀, normSq_sqrt2_half]
    norm_num
  show Complex.normSq ((((Real.sqrt 2 / 2 : ℂ)) ^ m / exactIQFTPhase m)⁻¹
      * ((((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ ^ m)) = _
  rw [Complex.normSq_mul, h3, map_inv₀, map_div₀, hp, normSq_exactIQFTPhase,
    div_self (by positivity : (1 / 2 : ℝ) ^ m ≠ 0), inv_one, one_mul]

/-- **★★★ THE PREFACTOR IDENTITY.**  `normSq (gphase g · ((−i)(√2/2))^m) · normSq (stageScalar m)
= 1`, for EVERY gate `g` and every `m`.  This is what makes §5's bridge an EQUALITY of two
probability distributions rather than a proportionality. -/
theorem prefactor_stageScalar_eq_one (g : Gate) (m : Nat) :
    Complex.normSq (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ m)
        * Complex.normSq (stageScalar m) = 1 := by
  rw [Complex.normSq_mul, normSq_gphase, one_mul, map_pow, Complex.normSq_mul,
    normSq_sqrt2_half, normSq_stageScalar,
    show Complex.normSq (-Complex.I) = 1 from by simp [Complex.normSq_apply], one_mul,
    ← mul_pow]
  norm_num

/-! ## §3. ★★★★★ THE WIDTH TRANSPORT OF THE FIXED FACTOR — AND WHY NO RESIDUAL SURVIVES.

`FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT` reads

    revPerm (mm+anc) · denoteSeq (mm+anc) (exactIQFTRots mm) · revPerm (mm+anc)
      = c⁻¹ • ( uc_eval (QFTinv mm) · bitRevResidual mm anc )

— the residual on the RIGHT, i.e. on the QFT's INPUT.  §3.2 proves the cascade, transported and
conjugated, is EXACTLY `bitRevResidual mm anc` (times its own `gphase`), and the two annihilate by
`WidthTransport.bitRevResidual_mul_self`.  That is the whole of the repair. -/

/-! ### §3.1 The fixed list's factorisation and its side conditions. -/

/-- The fixed list's denotation: the cascade's `Gate` matrix multiplied in ON THE RIGHT of the
ladder — i.e. acting FIRST, on the QFT's input. -/
theorem denoteSeq_frameRots (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    denoteSeq n (frameRots m)
      = gphase (bitRevG m (m / 2))
        • (denoteSeq n (exactIQFTRots m) * applyMat n (bitRevG m (m / 2))) := by
  show denoteSeq n (bitRevCascadeRots m ++ exactIQFTRots m) = _
  rw [denoteSeq_append,
      show bitRevCascadeRots m = (gateRots (bitRevG m (m / 2))).map ofRot from rfl,
      denoteSeq_ofRot_map,
      gateRots_denote_applyNat n (bitRevG m (m / 2)) (opsOK_cascade m hm)
        (le_trans (width_cascade m hm) hmn),
      Matrix.mul_smul]

theorem cascade_axis_le (mm W : Nat) (hmpos : 0 < mm) (h : mm ≤ W) :
    ∀ s ∈ bitRevCascadeRots mm, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ W :=
  fun s hs => ⟨(cascade_axisOK W mm hmpos h s hs).1, (cascade_axisOK W mm hmpos h s hs).2.1⟩

theorem frameRots_axis_le (mm W : Nat) (hmpos : 0 < mm) (h : mm ≤ W) :
    ∀ s ∈ frameRots mm, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ W :=
  fun s hs => ⟨(frameRots_axisOK W mm h hmpos s hs).1, (frameRots_axisOK W mm h hmpos s hs).2.1⟩

/-! ### §3.2 ★★★ THE CASCADE, TRANSPORTED AND CONJUGATED, **IS** `bitRevResidual`. -/

/-- **★★★ THE MISSING RUNG.**  At ambient width `mm + anc`, the rotation-IR cascade for the LOW `mm`
wires, conjugated into the MSB frame, is EXACTLY `WidthTransport.bitRevResidual mm anc` (times the
cascade's own `gphase`).  `ExactShorPPMFixed` §2.3 flagged that the cascade is NOT `revPerm n` at
`n > mm` and left the width lift open; this is the lift, and it lands on the residual on the nose
because `denoteSeq_width_transport` puts the width-`mm` object into `kronSq _ 1` — which is what
`bitRevResidual` is. -/
theorem revPerm_conj_denoteSeq_cascade (mm anc : Nat) (hm : 0 < mm) :
    revPerm (mm + anc) * denoteSeq (mm + anc) (bitRevCascadeRots mm) * revPerm (mm + anc)
      = gphase (bitRevG mm (mm / 2)) • bitRevResidual mm anc := by
  rw [denoteSeq_width_transport mm anc (bitRevCascadeRots mm)
        (cascade_axis_le mm mm hm le_rfl),
      denoteSeq_bitRevCascadeRots mm hm, Matrix.mul_smul, Matrix.smul_mul,
      revPerm_mul_self, Matrix.one_mul, kronSq_smul_left]
  rfl

/-- The one scalar the fixed factor carries. -/
noncomputable def frameScalar (m : Nat) : ℂ :=
  gphase (bitRevG m (m / 2)) * (((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m))⁻¹

/-- **★★★★★ THE FIXED FACTOR AT THE FULL WIDTH: `scalar • uc_eval (QFTinv mm)`, WITH NO
`bitRevResidual` ON EITHER SIDE.**

Contrast `FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT`, whose right-hand side is
`c⁻¹ • (uc_eval (QFTinv mm) * bitRevResidual mm anc)`, and §7's `revPerm_conj_denoteSeq_appended`,
whose right-hand side is `scalar • (bitRevResidual · uc_eval (QFTinv mm) · bitRevResidual)`.  This is
the only one of the three from which no residual can be extracted. -/
theorem revPerm_conj_denoteSeq_frameRots (mm anc : Nat) (hm : 0 < mm) :
    revPerm (mm + anc) * denoteSeq (mm + anc) (frameRots mm) * revPerm (mm + anc)
      = frameScalar mm
        • (uc_eval (BaseUCom.QFTinv mm : BaseUCom (mm + anc)) : Square (mm + anc)) := by
  show revPerm (mm + anc) * denoteSeq (mm + anc) (bitRevCascadeRots mm ++ exactIQFTRots mm)
      * revPerm (mm + anc) = _
  rw [denoteSeq_append, FamWidthTransport.revPerm_conj_mul,
      FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT mm anc hm,
      revPerm_conj_denoteSeq_cascade mm anc hm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, bitRevResidual_mul_self, Matrix.mul_one, frameScalar]
  congr 1
  ring

/-! ### §3.3 The three-factor transport, over an ABSTRACT rotation list.

`FamWidthTransport.stage_triple_transport` names `exactIQFTRots mm` in its statement.  Its proof
uses nothing about that list beyond the axis side condition, so it is restated here over a parameter
`rs` — the same generalisation `ExactShorPPMFixed` §1 made one level up. -/

theorem stage_triple_transport_over (W A mm : Nat) (hW : 0 < W) (hmm : mm ≤ W)
    (rs : List RotN)
    (hrs : ∀ s ∈ rs, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ W)
    (F : (Nat → Bool) → (Nat → Bool)) (hab : FamWidthTransport.FixesAbove W F)
    (hlo : FamWidthTransport.ReadsBelow W F) :
    revPerm (W + A)
        * (denoteSeq (W + A) rs * FamWidthTransport.actMat (W + A) F * hLayerMat (W + A) mm)
        * revPerm (W + A)
      = kronSq (revPerm W * (denoteSeq W rs * FamWidthTransport.actMat W F * hLayerMat W mm)
                  * revPerm W) (1 : Square A) := by
  rw [FamWidthTransport.revPerm_conj_mul3, FamWidthTransport.revPerm_conj_mul3,
      denoteSeq_width_transport W A rs hrs,
      FamWidthTransport.actMat_width_transport W A F hab hlo,
      FamWidthTransport.hLayerMat_width_transport W A mm hW hmm,
      FormalRV.Shor.ShiftBaseCom.kronSq_mul, FormalRV.Shor.ShiftBaseCom.kronSq_mul,
      Matrix.one_mul, Matrix.one_mul]

/-- **★★★★ THE COMPOSED TRANSPORT AT THE FIXED FACTOR.**  Same shape as
`FamWidthTransport.stage_triple_transport_sqir`, and the middle slot is the same reference stage —
but the first slot is `uc_eval (QFTinv mm)` ALONE. -/
theorem frame_stage_transport_sqir (mm anc A : Nat) (hm : 0 < mm)
    (F : (Nat → Bool) → (Nat → Bool)) (hab : FamWidthTransport.FixesAbove (mm + anc) F)
    (hlo : FamWidthTransport.ReadsBelow (mm + anc) F) :
    revPerm ((mm + anc) + A)
        * (denoteSeq ((mm + anc) + A) (frameRots mm)
            * FamWidthTransport.actMat ((mm + anc) + A) F * hLayerMat ((mm + anc) + A) mm)
        * revPerm ((mm + anc) + A)
      = (gphase (bitRevG mm (mm / 2)) * stageScalar mm)
        • kronSq ((uc_eval (BaseUCom.QFTinv mm : BaseUCom (mm + anc)) : Square (mm + anc))
              * (revPerm (mm + anc) * FamWidthTransport.actMat (mm + anc) F * revPerm (mm + anc))
              * (uc_eval (BaseUCom.npar_H mm : BaseUCom (mm + anc)) : Square (mm + anc)))
            (1 : Square A) := by
  rw [stage_triple_transport_over (mm + anc) A mm (by omega) (Nat.le_add_right mm anc)
        (frameRots mm) (frameRots_axis_le mm (mm + anc) hm (Nat.le_add_right mm anc)) F hab hlo,
      FamWidthTransport.revPerm_conj_mul3, revPerm_conj_denoteSeq_frameRots mm anc hm,
      FormalRV.Descent.PPMBridgeResiduals.hLayerMat_eq_uc_eval_npar_H (mm + anc) (by omega) mm
        (Nat.le_add_right mm anc),
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, kronSq_smul_left]
  congr 1
  show frameScalar mm * (((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ ^ mm
      = gphase (bitRevG mm (mm / 2)) * stageScalar mm
  unfold frameScalar stageScalar
  ring

/-! ## §4. ★★★★★ THE COMPILED BRACKET **IS** THE VERIFIED OPERATOR.

`FamBridgeProof.famBracket_eq_verifiedOp_of_residual_one` proves that the compiled bracket equals
`FamBridgeProof.verifiedOp` as soon as the residual is the identity — and
`WidthTransport.bitRevResidual_ne_one` refutes that antecedent for the DEFECTIVE program.  For the
fixed program the residual never appears: §3's transport hands `uc_eval (QFTinv (k+1))` directly, so
the bracket is `verifiedOp` with no hypothesis at all. -/

/-! ### §4.1 The framed stage at the Shor family.

The `gphase` of the cascade CANCELS: §3 contributes `gphase · stageScalar` and the factorisation of
`applyMat` contributes `gphase⁻¹`.  So the fixed program's stage scalar is *exactly*
`FamWidthTransport.stageScalar (k+1)` — the same constant the defective chain carries.  The repair is
free in the scalar as well as in the T-count. -/

theorem frame_stage_conj_sqir (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
        * (denoteSeq ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
              (exactIQFTRots (k + 1))
            * applyMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (bitRevG (k + 1) ((k + 1) / 2))
            * actMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
            * hLayerMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (k + 1))
        * revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
      = stageScalar (k + 1)
        • kronSq ((uc_eval (BaseUCom.QFTinv (k + 1)
                  : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
              * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
                    (bits + sqir_modmult_rev_anc bits)
                    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
              * (uc_eval (BaseUCom.npar_H (k + 1)
                  : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits)))))
            (1 : Square (famAnc k bits N a ainv)) := by
  have hle : k + 1
      ≤ (k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv := by omega
  have hfac : denoteSeq ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
        (exactIQFTRots (k + 1))
      * applyMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
          (bitRevG (k + 1) ((k + 1) / 2))
      * actMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
          (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
      * hLayerMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv) (k + 1)
      = (gphase (bitRevG (k + 1) ((k + 1) / 2)))⁻¹
        • (denoteSeq ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
              (frameRots (k + 1))
            * actMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
            * hLayerMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (k + 1)) := by
    rw [denoteSeq_frameRots _ (k + 1) (Nat.succ_pos k) hle, Matrix.smul_mul, Matrix.smul_mul,
        smul_smul, inv_mul_cancel₀ (gphase_ne_zero _), one_smul]
  rw [FamWidthTransport.uc_eval_shorOracleStage_eq_revPerm_conj_actMat k bits N a ainv
        hbits hN_pos hN hN2, hfac, Matrix.mul_smul, Matrix.smul_mul,
      frame_stage_transport_sqir (k + 1) (bits + sqir_modmult_rev_anc bits)
        (famAnc k bits N a ainv) (Nat.succ_pos k) _
        (FamWidthTransport.famAct_fixesAbove k bits N a ainv hbits hN_pos hN hN2)
        (FamWidthTransport.famAct_readsBelow k bits N a ainv hbits hN_pos hN hN2),
      smul_smul, inv_mul_cancel_left₀ (gphase_ne_zero _)]

/-- **★★★★★ (b1b) FOR THE FIXED PROGRAM.**  On every clean-control-ancilla state, the compiled
stage of `exactShorPPMFrame` — `denoteSeq · applyMat (framedOracleGate …) · hLayerMat`, the literal
operator `PPMSuccess.ppmAcceptWeight_eq` hands back — acts as the verified Shor program's THREE
factors padded by the identity on the `ctrlAnc` block, times `stageScalar (k+1)`.  **No
`bitRevResidual`.** -/
theorem frame_stage_mulVec_sqir (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)) → ℂ)
    (hψ : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ) :
    (denoteSeq ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
          (exactIQFTRots (k + 1))
        * applyMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
            (framedOracleGate k bits N a ainv)
        * hLayerMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
            (k + 1)).mulVec ψ
      = (revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
          * (stageScalar (k + 1)
              • kronSq ((uc_eval (BaseUCom.QFTinv (k + 1)
                        : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
                    * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
                          (bits + sqir_modmult_rev_anc bits)
                          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
                    * (uc_eval (BaseUCom.npar_H (k + 1)
                        : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits)))))
                  (1 : Square (famAnc k bits N a ainv)))
          * revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits)
              + famAnc k bits N a ainv)).mulVec ψ := by
  have hwid : FormalRV.Resource.width (famOracleGate k bits N a ainv)
      ≤ (k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv := by
    have h1 := FormalRV.Descent.PPMSuccessFam.famOracleGate_width_le k bits N a ainv
      hbits hN_pos hN hN2
    have h2 := FamWidthTransport.famWidth_eq k bits N a ainv
    have h3 : FormalRV.Descent.RealOracleInstance.realWidth k bits
        = (k + 1) + (bits + sqir_modmult_rev_anc bits) :=
      FamWidthTransport.realWidth_split k bits
    omega
  rw [show framedOracleGate k bits N a ainv
        = Gate.seq (famOracleGate k bits N a ainv) (bitRevG (k + 1) ((k + 1) / 2)) from rfl,
      applyMat_seq _ (famOracleGate k bits N a ainv) (bitRevG (k + 1) ((k + 1) / 2)) hwid,
      ← Matrix.mul_assoc,
      FamWidthTransport.mulVec_triple_famOracle_eq_actMat
        ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
        k bits N a ainv hbits hN_pos hN hN2 _ _
        (FamWidthTransport.sectorPreserving_hLayerMat
          (FormalRV.Descent.RealOracleInstance.realWidth k bits) _ (k + 1)
          (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
          (le_trans (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
            (Nat.le_add_right _ _)))
        ψ hψ,
      ← frame_stage_conj_sqir k bits N a ainv hbits hN_pos hN hN2,
      FormalRV.Descent.Dictionary.revPerm_conj_conj]

/-! ### §4.2 THE BRACKET, IDENTIFIED. -/

/-- **★★★★★ THE COMPILED BRACKET OF THE FIXED PROGRAM *IS* `FamBridgeProof.verifiedOp`.**

No insertion, no hypothesis.  Compare `FamBridgeProof.famBracket_eq_verifiedOp_of_residual_one`,
which needs `bitRevResidual (k+1) (bits+anc) = 1` — refuted by
`WidthTransport.bitRevResidual_ne_one` for `2 ≤ k+1`. -/
theorem frameBracket_eq_verifiedOp (k bits N a ainv : Nat) :
    (uc_eval (BaseUCom.QFTinv (k + 1)
          : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
        * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
              (bits + sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
        * (uc_eval (BaseUCom.npar_H (k + 1)
            : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
      = FamBridgeProof.verifiedOp k bits N a ainv :=
  (FamBridgeProof.verifiedOp_eq k bits N a ainv).symm

/-! ### §4.3 THE LEFT-HAND SIDE OF THE BRIDGE, FULLY REDUCED — no residual left over.

Verbatim the script of `FamBridgeProof.lhs_reduction`, with §4.1 in place of
`FamWidthTransport.fam_stage_mulVec_sqir` and §4.2 in place of `famBracket_def`.  Every width, frame,
padding, LOW↔HIGH-convention and Born step is `FamBridgeProof`'s own and is reused, not restated. -/

theorem frame_lhs_reduction (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (w : Fin (2 ^ (k + 1))) :
    phaseMarg (k + 1) (w : Nat)
        ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
            * applyMat (famWidth k bits N a ainv) (framedOracleGate k bits N a ainv)
            * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec
          (FamInputStateRev.famInitStateRev k bits N a ainv))
      = Complex.normSq (stageScalar (k + 1))
        * highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) w)
            ((FamBridgeProof.verifiedOp k bits N a ainv).mulVec
              (FamInputState.shorInitReal k bits)) := by
  have hclean : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (FamInputStateRev.famInitStateRev k bits N a ainv) := by
    intro y q hq hqt
    by_contra hne
    rw [FamInputStateRev.famInitStateRev_clean k bits N a ainv y hne q hq] at hqt
    exact Bool.noConfusion hqt
  refine FamWidthBridge.transport_to_famWidth_clean
    (P := fun W ψ =>
      (∀ i : Fin (2 ^ W), ψ i = FamInputStateRev.famInitAtRev k bits (i : Nat)) →
      phaseMarg (k + 1) (w : Nat)
          ((denoteSeq W (exactIQFTRots (k + 1))
            * applyMat W (framedOracleGate k bits N a ainv)
            * hLayerMat W (k + 1)).mulVec ψ)
        = Complex.normSq (stageScalar (k + 1))
          * highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) w)
              ((FamBridgeProof.verifiedOp k bits N a ainv).mulVec
                (FamInputState.shorInitReal k bits)))
    k bits N a ainv _ hclean ?_ (fun _ => rfl)
  intro ψ hcl hval
  rw [frame_stage_mulVec_sqir k bits N a ainv hbits hN_pos hN hN2 ψ hcl,
      frameBracket_eq_verifiedOp k bits N a ainv, Matrix.mul_assoc,
      KronRebracket.phaseMarg_revPerm_resplit (k + 1) (bits + sqir_modmult_rev_anc bits)
        (famAnc k bits N a ainv) _ ψ w,
      KronRebracket.scast_mul, KronRebracket.scast_smul, KronRebracket.scast_revPerm,
      ← Matrix.mulVec_mulVec]
  have hpad : (revPerm ((k + 1)
        + ((bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv))).mulVec
      (fun j => ψ ((KronRebracket.wcast (Nat.add_assoc (k + 1) (bits + sqir_modmult_rev_anc bits)
          (famAnc k bits N a ainv))).symm j))
      = FamBridgeProof.padAt (k + 1) (bits + sqir_modmult_rev_anc bits) (famAnc k bits N a ainv)
          (FamInputState.shorInitReal k bits) := by
    funext i
    refine FamBridgeProof.revPerm_mulVec_eq_padVec_at _ _ _
      (Nat.add_assoc (k + 1) (bits + sqir_modmult_rev_anc bits)
        (famAnc k bits N a ainv)).symm
      (FamInputState.shorInitReal k bits) _ (fun j => by rw [hval]; rfl) i _ rfl
  rw [hpad, Matrix.smul_mulVec, FamBridgeProof.scast_kronSq_pad_mulVec,
      FamBridgeProof.highMarg_smul, FamBridgeProof.highMarg_padAt]

/-! ## §5. ★★★★★ THE PHASE-MARGINAL BRIDGE, AS A THEOREM.

Same shape as `PPMSuccessFam.FamPhaseMarginalBridge` — same prefactor, same `phaseMarg`, same
`prob_partial_meas`, same verified operator, same outcome relabelling `bitReverseVal (k+1) x` — but
with the FRAMED oracle gate in the compiled stage, and with **no residual hypothesis**.

`FamBridgeProof.bridge_iff_residual` reduced the defective bridge to `SwapCascadeResidual`, and
`FamBridgeProof.no_scalar_repairs_the_insertion` refuted that.  Here there is nothing to reduce to:
§4.3 lands directly on the verified operator, and §2's `prefactor_stageScalar_eq_one` closes the
scalar. -/

theorem frame_phase_marginal_bridge (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    ∀ x : Nat, x < 2 ^ (k + 1) →
      Complex.normSq
          (gphase (framedOracleGate k bits N a ainv)
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        * phaseMarg (k + 1) x
            ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                * applyMat (famWidth k bits N a ainv) (framedOracleGate k bits N a ainv)
                * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec
              (FamInputStateRev.famInitStateRev k bits N a ainv))
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) (bitReverseVal (k + 1) x))
          (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
            (sqir_modmult_rev_anc bits) (FamBridgeProof.verifiedOp k bits N a ainv)) := by
  intro x hx
  rw [frame_lhs_reduction k bits N a ainv hbits hN_pos hN hN2 ⟨x, hx⟩, ← mul_assoc,
      prefactor_stageScalar_eq_one (framedOracleGate k bits N a ainv) (k + 1), one_mul,
      ← revFin_val (k + 1) ⟨x, hx⟩,
      FamBridgeProof.rhs_reduction k bits ⟨x, hx⟩ (FamBridgeProof.verifiedOp k bits N a ainv)]

/-- **THE BRIDGE, IN `PPMSuccessFam`'s OWN SPELLING.**  `FamBridgeProof.verifiedOp` unfolds to
exactly the `WholeProgramExact.shorProgramOp …` term that
`PPMSuccessFam.FamPhaseMarginalBridge` and `WholeProgramExact.exactPPMShor_succeeds_relaxed` use, so
§5's theorem is about that operator and not a look-alike (`rfl`). -/
theorem verifiedOp_is_shorProgramOp (k bits N a ainv : Nat) :
    FamBridgeProof.verifiedOp k bits N a ainv
      = FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
          (bits + sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
          (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
            • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1)))) := rfl

/-! ## §6. ★★★★★ THE CAPSTONE — UNCONDITIONAL.

`PPMSuccess.ppmAcceptWeight`, `ppmSuccessProb`, `ppmAcceptWeight_eq` and `ppmSuccess_denominator`
are already parametric in the oracle gate and need nothing of it but `opsOK` and `width ≤ n`
(`PPMSuccessFam` §6's own words: "Nothing in `PPMBorn` or in `PPMSuccess` §1–§5 knows anything about
the oracle beyond `opsOK` and `width ≤ n`").  So the Born layer transfers to the fixed program by
INSTANTIATION at `framedOracleGate`; nothing is restated. -/

/-- The fixed program's accepting Born weight — `PPMSuccess.ppmAcceptWeight` at the framed gate on
the family register. -/
noncomputable abbrev frameAcceptWeight (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
    (framedOracleGate k bits N a ainv) ψ

/-- The fixed program's success probability: accepting Born weight over total Born weight. -/
noncomputable abbrev frameSuccessProb (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  FormalRV.Descent.PPMSuccess.ppmSuccessProb a r N (famWidth k bits N a ainv) k anc
    (framedOracleGate k bits N a ainv) ψ

/-- **ANCHOR (`rfl`) — THE PROGRAM IS THE SUBJECT.**  The `PPMProg` whose two Born weights
`frameSuccessProb` is the ratio of IS `exactShorPPMFrame`.  (The analogue of
`FamBridgeProof.exactShorPPM_at_fam_is_exactShorPPMFam`.) -/
theorem exactShorPPM_at_frame_is_exactShorPPMFrame (k bits N a ainv anc : Nat) :
    exactShorPPM (famWidth k bits N a ainv) k (k + 1) anc (framedOracleGate k bits N a ainv)
      = exactShorPPMFrame k bits N a ainv anc := rfl

theorem frameAcceptWeight_eq (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameAcceptWeight a ainv r N bits k anc ψ
      = stateFactor
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv))))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv))))
        * ∑ x ∈ Finset.range (2 ^ (k + 1)),
            FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) x) (k + 1) r a N
              * (Complex.normSq
                    (gphase (framedOracleGate k bits N a ainv)
                      * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
                  * phaseMarg (k + 1) x
                      ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                          * applyMat (famWidth k bits N a ainv)
                              (framedOracleGate k bits N a ainv)
                          * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)) :=
  FormalRV.Descent.PPMSuccess.ppmAcceptWeight_eq a r N (famWidth k bits N a ainv) k anc _
    (framedOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (framedOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (FormalRV.Descent.PPMSuccessFam.phase_le_famWidth k bits N a ainv) ψ

/-- **★★★★ THE FIXED PROGRAM'S SUCCESS PROBABILITY IS THE VERIFIED PROGRAM'S — no hypothesis.**
The analogue of `PPMSuccessFam.famSuccessProb_eq_probSuccessOfOp` with `hbridge` DISCHARGED by §5.
The `stateFactor` ancilla dressing cancels between numerator and denominator. -/
theorem frameSuccessProb_eq_probSuccessOfOp (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    frameSuccessProb a ainv r N bits k anc (FamInputStateRev.famInitStateRev k bits N a ainv)
      = FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
          (sqir_modmult_rev_anc bits) (FamBridgeProof.verifiedOp k bits N a ainv) := by
  have hψ : nrm2 (FamInputStateRev.famInitStateRev k bits N a ainv) = 1 :=
    FamInputStateRev.nrm2_famInitStateRev k bits N a ainv hbits
  have hSFpos : 0 < stateFactor
      (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv))))
      (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv)))) :=
    stateFactor_pos _ _
  have hkey : ∑ x ∈ Finset.range (2 ^ (k + 1)),
        FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) x) (k + 1) r a N
          * (Complex.normSq
                (gphase (framedOracleGate k bits N a ainv)
                  * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
              * phaseMarg (k + 1) x
                  ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                      * applyMat (famWidth k bits N a ainv) (framedOracleGate k bits N a ainv)
                      * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec
                    (FamInputStateRev.famInitStateRev k bits N a ainv)))
      = FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
          (sqir_modmult_rev_anc bits) (FamBridgeProof.verifiedOp k bits N a ainv) := by
    rw [FormalRV.Descent.WholeProgramExact.probSuccessOfOp,
      ← FormalRV.Descent.PPMSuccessFam.sum_range_bitReverseVal (k + 1)
        (fun z => FormalRV.SQIRPort.r_found z (k + 1) r a N
          * FormalRV.SQIRPort.prob_partial_meas
              (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) z)
              (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
                (sqir_modmult_rev_anc bits) (FamBridgeProof.verifiedOp k bits N a ainv)))]
    exact Finset.sum_congr rfl (fun x hx => by
      rw [frame_phase_marginal_bridge k bits N a ainv hbits hN_pos hN hN2 x
        (Finset.mem_range.mp hx)])
  rw [show frameSuccessProb a ainv r N bits k anc
        (FamInputStateRev.famInitStateRev k bits N a ainv)
      = FormalRV.Descent.PPMSuccess.ppmSuccessProb a r N (famWidth k bits N a ainv) k anc
          (framedOracleGate k bits N a ainv)
          (FamInputStateRev.famInitStateRev k bits N a ainv) from rfl,
    FormalRV.Descent.PPMSuccess.ppmSuccessProb,
    show FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
        (framedOracleGate k bits N a ainv)
        (FamInputStateRev.famInitStateRev k bits N a ainv) = _ from
      frameAcceptWeight_eq a ainv r N bits k anc hbits hN_pos hN hN2 _,
    FormalRV.Descent.PPMSuccess.ppmSuccess_denominator (famWidth k bits N a ainv) k anc _ _,
    hψ, mul_one, hkey, mul_div_cancel_left₀ _ (ne_of_gt hSFpos)]

/-- **★★★★★ THE CAPSTONE, UNCONDITIONAL.**

The success probability of the compiled `PPMProg` `exactShorPPMFrame k bits N a ainv anc` — its
accepting Born weight over its total Born weight, BOTH computed from its own `progDenote` branch
operators (`PPMSuccess.ppmAcceptWeight` / `PPMBorn.bornTotalPPM`, anchored to the program by
`exactShorPPM_at_frame_is_exactShorPPMFrame`) — is `≥ κ/(log₂ N)⁴` at the frame-correct input.

**NO bridge hypothesis.**  §5 discharges it as a theorem.  The remaining hypotheses are the four
multiplier preconditions and the paper's own three arithmetic side conditions, routed through
`SuccessBound.compilerOracle_success_bound_relaxed` via
`WholeProgramExact.exactPPMShor_succeeds_relaxed` — the RELAXED setting, which admits odd `N`
(the strict one forces `2 ^ bits = 2 * N`).

⚠ The input is `FamInputStateRev.famInitStateRev`, and that is not cosmetic: the clean-ancilla side
condition (§D) is discharged for THIS state via `famInitStateRev_clean`. -/
theorem frameSuccessProb_ge_kappa (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    frameSuccessProb a ainv r N bits k anc (FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [frameSuccessProb_eq_probSuccessOfOp a ainv r N bits k anc hbits hN_pos hN hN2]
  exact FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_relaxed a ainv r N (k + 1) bits
    (Nat.succ_pos k) h_basic_r h_sizing h_inv

/-- **★★★★★ THE CAPSTONE WITH THE `PPMProg` LITERALLY IN THE STATEMENT.**  Identical content to
`frameSuccessProb_ge_kappa`, written with the ratio spelled out so that `exactShorPPMFrame` appears
as the subject rather than behind an abbreviation: the numerator is the program's accepting Born
weight and the denominator is `PPMBorn.bornTotalPPM` OF `exactShorPPMFrame` on the same input. -/
theorem exactShorPPMFrame_succeeds (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
          (framedOracleGate k bits N a ainv)
          (FamInputStateRev.famInitStateRev k bits N a ainv)
        / bornTotalPPM
            (FormalRV.Descent.PPMSuccess.ppmWidth (famWidth k bits N a ainv) k
              (framedOracleGate k bits N a ainv))
            (exactShorPPMFrame k bits N a ainv anc)
            (FormalRV.Descent.PPMSuccess.ppmInState (famWidth k bits N a ainv) k
              (framedOracleGate k bits N a ainv)
              (FamInputStateRev.famInitStateRev k bits N a ainv))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  frameSuccessProb_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2 h_basic_r h_sizing h_inv

/-- **THE BRIDGE, WITH `PPMSuccessFam`'s RIGHT-HAND SIDE SPELLED OUT.**  `frame_phase_marginal_bridge`
with `FamBridgeProof.verifiedOp` expanded, so that the diff against
`PPMSuccessFam.FamPhaseMarginalBridge` is purely mechanical: the ONLY differences are the two
occurrences of `framedOracleGate` where that `Prop` has `famOracleGate`, and the fact that this is a
theorem rather than a `def … : Prop`. -/
theorem frame_phase_marginal_bridge_verbatim (k bits N a ainv : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    ∀ x : Nat, x < 2 ^ (k + 1) →
      Complex.normSq
          (gphase (framedOracleGate k bits N a ainv)
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        * phaseMarg (k + 1) x
            ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                * applyMat (famWidth k bits N a ainv) (framedOracleGate k bits N a ainv)
                * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec
              (FamInputStateRev.famInitStateRev k bits N a ainv))
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) (bitReverseVal (k + 1) x))
          (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
            (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
              (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
              (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
                • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1)))))) :=
  frame_phase_marginal_bridge k bits N a ainv hbits hN_pos hN hN2

/-- **THE CONJUNCTION, ON ONE OBJECT.**  The same `PPMProg` is well formed AND meets the bound.
(Both conjuncts depend on the same `(k, bits, N, a, ainv, anc)`; there is no free parameter linking
them.) -/
theorem exactShorPPMFrame_wf_and_succeeds (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    PPMProg.wf (exactShorPPMFrame k bits N a ainv anc) = true
    ∧ frameSuccessProb a ainv r N bits k anc (FamInputStateRev.famInitStateRev k bits N a ainv)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  ⟨exactShorPPMFrame_wf k bits N a ainv anc hbits hN_pos hN hN2,
   frameSuccessProb_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2 h_basic_r h_sizing h_inv⟩

/-! ### §6.1 ★ NON-VACUITY — a joint witness at an ODD modulus.

`#verify_clean` cannot see vacuity, and this repo has shipped an axiom-clean capstone whose
hypotheses were jointly contradictory.  So the seven hypotheses of §6 are exhibited as
SIMULTANEOUSLY SATISFIABLE at `(a, ainv, r, N, bits, k) = (2, 8, 4, 15, 5, 7)` — `N = 15` ODD,
`m = k+1 = 8` phase bits — using the repo's own `N = 15` arithmetic witnesses. -/

theorem witness15_hypotheses_hold :
    (1 ≤ 5) ∧ (0 < 15) ∧ (15 ≤ 2 ^ 5) ∧ (2 * 15 ≤ 2 ^ 5)
    ∧ FormalRV.BQAlgo.BasicSettingRelaxed 2 4 15 (7 + 1) 5
    ∧ FormalRV.BQAlgo.VerifiedCircuitSizing 15 5
    ∧ 2 * 8 % 15 = 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
   FormalRV.Shor.ProgramAdapters.witness15_basic,
   FormalRV.Shor.ProgramAdapters.witness15_sizing,
   FormalRV.Shor.ProgramAdapters.witness15_inv⟩

/-- **★★★ THE `N = 15` INSTANCE OF THE CAPSTONE.**  Odd modulus, eight phase bits, the real
controlled cascade of `PPMSuccessFam.famOracleGate` — plus the repair.  Unconditional. -/
theorem frameSuccessProb_at_15 (anc : Nat) :
    frameSuccessProb 2 8 4 15 5 7 anc (FamInputStateRev.famInitStateRev 7 5 15 2 8)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  frameSuccessProb_ge_kappa 2 8 4 15 5 7 anc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-! ## §6b. ★★★★★ THE CAPSTONE WITH ITS HYPOTHESES MINIMISED — 7 down to 3

§6's `frameSuccessProb_ge_kappa` takes SEVEN hypotheses.  Four of them are redundant, and a capstone
that advertises redundant hypotheses reads as far more conditional than it is.

**Where the redundancy is.**  `VerifiedCircuitSizing` is *definitionally* the conjunction of three
hypotheses the theorem already takes (`Shor/VerifiedShor/RelaxedSetting.lean:25-26`):

    VerifiedCircuitSizing N bits  =  1 ≤ bits ∧ N ≤ 2 ^ bits ∧ 2 * N ≤ 2 ^ bits

so `h_sizing` is literally `⟨hbits, hN, hN2⟩`.  And `BasicSettingRelaxed` (`:17-21`) already contains

    (0 < a ∧ a < N)  ∧  Order a r N  ∧  (N² < 2^m ∧ 2^m ≤ 2N²)  ∧  N < 2 ^ bits

whose first conjunct gives `0 < N` (from `0 < a < N`) and whose last gives `N ≤ 2 ^ bits` and, with
`0 < N`, forces `1 ≤ bits` — since `bits = 0` would need `N < 2^0 = 1`.

⇒ **Only `h_basic_r`, `hN2` and `h_inv` are independent.**  `hN2` is genuinely extra: `BasicSettingRelaxed`
bounds `N < 2^bits`, never `2N ≤ 2^bits`.  `h_inv` pins the SPECIFIC `ainv` the statement quantifies over
(its EXISTENCE follows from `Order a r N`, but not its identity).

★ This is a strengthening of the THEOREM, not a refactor of its proof: the same conclusion now rests on
three hypotheses instead of seven, so any future consumer has three things to discharge. -/

/-- ★★ `bits = 0` is impossible once `N` is positive and bounded by `2 ^ bits`. -/
theorem one_le_bits_of_lt_two_pow {N bits : Nat} (hN_pos : 0 < N) (h : N < 2 ^ bits) :
    1 ≤ bits := by
  rcases Nat.eq_zero_or_pos bits with hb | hb
  · subst hb
    simp only [pow_zero] at h
    omega
  · exact hb

/-- ★★★ THE FOUR REDUNDANT HYPOTHESES, RECOVERED FROM `BasicSettingRelaxed` ALONE (plus `hN2` for the
sizing record).  Stated separately so the redundancy is on the record rather than buried in a proof. -/
theorem sizing_of_basicRelaxed {a r N m bits : Nat}
    (h : FormalRV.BQAlgo.BasicSettingRelaxed a r N m bits)
    (hN2 : 2 * N ≤ 2 ^ bits) :
    0 < N ∧ N ≤ 2 ^ bits ∧ 1 ≤ bits ∧ FormalRV.BQAlgo.VerifiedCircuitSizing N bits := by
  obtain ⟨⟨ha_pos, ha_lt⟩, _, _, hNb⟩ := h
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le a) ha_lt
  have hbits : 1 ≤ bits := one_le_bits_of_lt_two_pow hN_pos hNb
  exact ⟨hN_pos, le_of_lt hNb, hbits, ⟨hbits, le_of_lt hNb, hN2⟩⟩

/-- **★★★★★ THE CAPSTONE ON THREE HYPOTHESES.**  Same conclusion as `frameSuccessProb_ge_kappa`, with
`hbits`, `hN_pos`, `hN` and `h_sizing` all discharged from `h_basic_r` and `hN2`.

The three that remain are irreducible in kind:
  * `h_basic_r` — the order/period setting: `a` has multiplicative order `r` mod `N`, and the phase
    register is sized `N² < 2^(k+1) ≤ 2N²`.  This is Shor's precondition.
  * `hN2` — `2N ≤ 2^bits`, the multiplier's own headroom.  NOT implied by `BasicSettingRelaxed`.
  * `h_inv` — that the supplied `ainv` really is `a`'s inverse mod `N`. -/
theorem frameSuccessProb_ge_kappa_minimal (a ainv r N bits k anc : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1) :
    frameSuccessProb a ainv r N bits k anc (FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  obtain ⟨hN_pos, hN, hbits, h_sizing⟩ := sizing_of_basicRelaxed h_basic_r hN2
  exact frameSuccessProb_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2
    h_basic_r h_sizing h_inv

/-- ★★★★ …and the `PPMProg`-in-the-statement form on the same three hypotheses, so the minimisation
reaches the version where `exactShorPPMFrame` is the visible subject rather than an abbreviation. -/
theorem exactShorPPMFrame_succeeds_minimal (a ainv r N bits k anc : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1) :
    FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
          (framedOracleGate k bits N a ainv)
          (FamInputStateRev.famInitStateRev k bits N a ainv)
        / bornTotalPPM
            (FormalRV.Descent.PPMSuccess.ppmWidth (famWidth k bits N a ainv) k
              (framedOracleGate k bits N a ainv))
            (exactShorPPMFrame k bits N a ainv anc)
            (FormalRV.Descent.PPMSuccess.ppmInState (famWidth k bits N a ainv) k
              (framedOracleGate k bits N a ainv)
              (FamInputStateRev.famInitStateRev k bits N a ainv))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  frameSuccessProb_ge_kappa_minimal a ainv r N bits k anc h_basic_r hN2 h_inv

/-- ★★★★★ THE MINIMISATION IS NOT VACUOUS: the three surviving hypotheses are jointly satisfiable at
the `N = 15` witness, and the `N = 15` capstone follows from them ALONE.  Compare
`witness15_hypotheses_hold`, which had to exhibit seven. -/
theorem witness15_three_hypotheses :
    FormalRV.BQAlgo.BasicSettingRelaxed 2 4 15 (7 + 1) 5
    ∧ 2 * 15 ≤ 2 ^ 5
    ∧ 2 * 8 % 15 = 1 :=
  ⟨FormalRV.Shor.ProgramAdapters.witness15_basic, by norm_num,
   FormalRV.Shor.ProgramAdapters.witness15_inv⟩

/-- ★★★ …and the `N = 15` instance, re-derived through the three-hypothesis route.  Identical
conclusion to `frameSuccessProb_at_15`, reached without `witness15_sizing`. -/
theorem frameSuccessProb_at_15_minimal (anc : Nat) :
    frameSuccessProb 2 8 4 15 5 7 anc (FamInputStateRev.famInitStateRev 7 5 15 2 8)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  frameSuccessProb_ge_kappa_minimal 2 8 4 15 5 7 anc
    FormalRV.Shor.ProgramAdapters.witness15_basic (by norm_num)
    FormalRV.Shor.ProgramAdapters.witness15_inv


/-! ## §7. ⚠ WHAT THE APPENDED ORDER DOES INSTEAD — the correction, as theorems.

`ExactShorPPMFixed.exactShorPPMFixed` is `shorPPMOver … (ExactQFTFull.exactIQFTRotsFull (k+1))`,
i.e. the cascade AFTER the ladder.  §7 computes its conjugated stage-3 factor in closed form.  The
input-side residual is still there; appending only adds a second, outcome-side one. -/

theorem exactShorPPMFixed_stage3 (k bits N a ainv anc : Nat) :
    ExactShorPPMFixed.exactShorPPMFixed k bits N a ainv anc
      = shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc (famOracleGate k bits N a ainv)
          (exactIQFTRotsFull (k + 1)) := rfl

/-- **⚠ THE APPENDED FACTOR, IN CLOSED FORM: `scalar • (B · QFTinv · B)`.**  `B` is
`WidthTransport.bitRevResidual`, which `bitRevResidual_ne_one` proves is not the identity for
`2 ≤ mm`.  The RIGHT-hand `B` is the input-side reversal — the one
`FamBridgeProof.no_scalar_repairs_the_insertion` refutes — and it is UNCHANGED by appending; the
LEFT-hand one is new, and it permutes the outcome labels, which `SQIRPort.r_found` does not
tolerate either (§B). -/
theorem revPerm_conj_denoteSeq_appended (mm anc : Nat) (hm : 0 < mm) :
    revPerm (mm + anc) * denoteSeq (mm + anc) (exactIQFTRotsFull mm) * revPerm (mm + anc)
      = frameScalar mm
        • (bitRevResidual mm anc
            * (uc_eval (BaseUCom.QFTinv mm : BaseUCom (mm + anc)) : Square (mm + anc))
            * bitRevResidual mm anc) := by
  show revPerm (mm + anc) * denoteSeq (mm + anc) (exactIQFTRots mm ++ bitRevCascadeRots mm)
      * revPerm (mm + anc) = _
  unfold frameScalar
  rw [denoteSeq_append, FamWidthTransport.revPerm_conj_mul,
      FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT mm anc hm,
      revPerm_conj_denoteSeq_cascade mm anc hm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc]

/-- **⚠ THE APPENDED FACTOR IS THE FIXED FACTOR CONJUGATED BY THE RESIDUAL.**  So appending and
prepending are NOT two spellings of one repair: they differ by a genuine similarity transform, and
only the prepended one is `scalar • uc_eval (QFTinv mm)`. -/
theorem appended_eq_residual_conj_frameRots (mm anc : Nat) (hm : 0 < mm) :
    revPerm (mm + anc) * denoteSeq (mm + anc) (exactIQFTRotsFull mm) * revPerm (mm + anc)
      = bitRevResidual mm anc
          * (revPerm (mm + anc) * denoteSeq (mm + anc) (frameRots mm) * revPerm (mm + anc))
          * bitRevResidual mm anc := by
  rw [revPerm_conj_denoteSeq_appended mm anc hm, revPerm_conj_denoteSeq_frameRots mm anc hm,
      Matrix.mul_smul, Matrix.smul_mul]

/-- **THE RESIDUAL THE APPENDED ORDER KEEPS IS NOT THE IDENTITY** — on the record, at the bridge's
own widths.  (`WidthTransport.bitRevResidual_ne_one`, restated at `mm = k+1`.) -/
theorem appended_residual_ne_one (k bits : Nat) (hk : 1 ≤ k) :
    bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
      ≠ (1 : Square ((k + 1) + (bits + sqir_modmult_rev_anc bits))) :=
  FormalRV.Descent.WidthTransport.bitRevResidual_ne_one (k + 1)
    (bits + sqir_modmult_rev_anc bits) (by omega)

/-! ## §8. Gates. -/

#verify_clean FormalRV.Descent.FixedBridgeProof.cascade_axisOK
#verify_clean FormalRV.Descent.FixedBridgeProof.frameRots_axisOK
#verify_clean FormalRV.Descent.FixedBridgeProof.opsOK_seq
#verify_clean FormalRV.Descent.FixedBridgeProof.framedOracleGate_opsOK
#verify_clean FormalRV.Descent.FixedBridgeProof.framedOracleGate_width_le
#verify_clean FormalRV.Descent.FixedBridgeProof.qpeRots_framed_eq_over
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_eq_shorPPMOver
#verify_clean FormalRV.Descent.FixedBridgeProof.framedOracleGate_extends_famOracleGate
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_wf
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_phaseC
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_gphase
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_rungPhase
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_ladderPhaseOf
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_exactLadderPhase
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_exactCountdownPhase
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_exactIQFTPhase
#verify_clean FormalRV.Descent.FixedBridgeProof.normSq_stageScalar
#verify_clean FormalRV.Descent.FixedBridgeProof.prefactor_stageScalar_eq_one
#verify_clean FormalRV.Descent.FixedBridgeProof.denoteSeq_frameRots
#verify_clean FormalRV.Descent.FixedBridgeProof.cascade_axis_le
#verify_clean FormalRV.Descent.FixedBridgeProof.frameRots_axis_le
#verify_clean FormalRV.Descent.FixedBridgeProof.revPerm_conj_denoteSeq_cascade
#verify_clean FormalRV.Descent.FixedBridgeProof.revPerm_conj_denoteSeq_frameRots
#verify_clean FormalRV.Descent.FixedBridgeProof.stage_triple_transport_over
#verify_clean FormalRV.Descent.FixedBridgeProof.frame_stage_transport_sqir
#verify_clean FormalRV.Descent.FixedBridgeProof.frame_stage_conj_sqir
#verify_clean FormalRV.Descent.FixedBridgeProof.frame_stage_mulVec_sqir
#verify_clean FormalRV.Descent.FixedBridgeProof.frameBracket_eq_verifiedOp
#verify_clean FormalRV.Descent.FixedBridgeProof.frame_lhs_reduction
#verify_clean FormalRV.Descent.FixedBridgeProof.frame_phase_marginal_bridge
#verify_clean FormalRV.Descent.FixedBridgeProof.verifiedOp_is_shorProgramOp
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPM_at_frame_is_exactShorPPMFrame
#verify_clean FormalRV.Descent.FixedBridgeProof.frameAcceptWeight_eq
#verify_clean FormalRV.Descent.FixedBridgeProof.frameSuccessProb_eq_probSuccessOfOp
#verify_clean FormalRV.Descent.FixedBridgeProof.frameSuccessProb_ge_kappa
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_succeeds
#verify_clean FormalRV.Descent.FixedBridgeProof.frame_phase_marginal_bridge_verbatim
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_wf_and_succeeds
#verify_clean FormalRV.Descent.FixedBridgeProof.witness15_hypotheses_hold
#verify_clean FormalRV.Descent.FixedBridgeProof.frameSuccessProb_at_15
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPMFixed_stage3
#verify_clean FormalRV.Descent.FixedBridgeProof.revPerm_conj_denoteSeq_appended
#verify_clean FormalRV.Descent.FixedBridgeProof.appended_eq_residual_conj_frameRots
#verify_clean FormalRV.Descent.FixedBridgeProof.appended_residual_ne_one

end FormalRV.Descent.FixedBridgeProof
#verify_clean FormalRV.Descent.FixedBridgeProof.one_le_bits_of_lt_two_pow
#verify_clean FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed
#verify_clean FormalRV.Descent.FixedBridgeProof.frameSuccessProb_ge_kappa_minimal
#verify_clean FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_succeeds_minimal
#verify_clean FormalRV.Descent.FixedBridgeProof.witness15_three_hypotheses
#verify_clean FormalRV.Descent.FixedBridgeProof.frameSuccessProb_at_15_minimal
