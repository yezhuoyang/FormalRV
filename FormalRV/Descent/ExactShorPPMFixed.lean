/-
  FormalRV.Descent.ExactShorPPMFixed
  ──────────────────────────────────
  **THE FAMILY PPM PROGRAM WITH THE BIT-REVERSAL DEFECT REMOVED — AND THE GENERIC LAYER THAT
  MADE IT A ONE-LINE INSTANTIATION.**

  ## §A THE DEFECT THIS FILE REPAIRS

  `PPMSuccessFam.exactShorPPMFam` compiles its inverse-QFT stage from
  `ExactQFTInPPM.exactIQFTRots (k+1)` — the SWAP-FREE Hadamard + controlled-phase ladder.  Its
  denotation carries one uncancelled bit reversal:

      ExactQFTInPPM.exactIQFT_denote :
        denoteSeq m (exactIQFTRots m)
          = (exactIQFTPhase m / (√2/2)^m) • (revPerm m * uc_eval (BaseUCom.QFTinv m))
                                            ^^^^^^^^^^

  while the program's stage-2 oracle (`PPMSuccessFam.famBody`, via `SQIRPort.revIndex`) uses the
  index convention calibrated for the FULL inverse QFT — the one `QPE_var_lsb` and hence
  `SuccessBound.compilerOracle_success_bound_relaxed` are stated over.  Swap-free QFT with
  full-QFT oracle ordering = an uncompensated bit reversal.

  The repair chosen by the owner is to keep `revIndex` (so the compiled program keeps matching the
  VERIFIED object) and to make the compiled inverse QFT the FULL one:
  `ExactQFTFull.exactIQFTRotsFull m = exactIQFTRots m ++ bitRevCascadeRots m`, whose headline
  `ExactQFTFull.exactIQFTFull_denote` has NO `revPerm` on either side.  This file transplants that
  list into the family program.

  ## §B WHAT IS HERE

  * §1 **THE GENERIC LAYER.**  `ExactShorPPM`'s §6–§8 chain is stated over an ABSTRACT
    measurement-basis rotation list `Q : List RotN`: `qpeRotsOver`, `shorPPMOver`, and the five
    theorems `qpeRotsOver_axisOK` / `denoteSeq_qpeRotsOver` / `shorPPMOver_wf` /
    `shorQPEOver_then_sweep` / `shorProgramOver_realizes_exactly`.  This generalisation WAS needed:
    `ExactShorPPM.exactQpeRotsN` hardwires `exactIQFTRots k` in its definition, so
    `exactShorProgram_compiles_and_realizes_exactly` cannot be instantiated at the fixed list
    (§1.6 records the faithfulness check — at `Q = exactIQFTRots (k+1)` the generic objects are
    `rfl`-equal to the pre-existing ones, and the generic capstone re-proves the pre-existing one).
  * §2 the fixed rotation sequence `exactQpeRotsFixed` and the fixed program `exactShorPPMFixed`
    (a genuine `PPMProg` obtained through `lowerFlatN`, reusing `PPMSuccessFam.famOracleGate`
    UNCHANGED — the oracle keeps `revIndex`), plus the exact relation to the defective list.
  * §3 `exactShorPPMFixed_wf`, parametric, nothing `decide`d — the analogue of
    `PPMSuccessFam.exactShorPPMFam_wf`.
  * §4 `exactShorPPMFixed_realizes_exactly`, the analogue of
    `FamRealizes.exactShorPPMFam_realizes_exactly`, with `denoteSeq _ (exactIQFTRotsFull (k+1))`
    in the measurement-basis slot in place of `denoteSeq _ (exactIQFTRots (k+1))`.
  * §5 the resource columns (`cwidth`, `countMagicT`) and the exact cost of the repair.

  ## §C HONEST SCOPE — READ BEFORE CITING ANYTHING BELOW

  * **This is COMPILER correctness, not a probability.**  §4 is the per-branch, un-normalised
    denotation of a `PPMProg`, exactly as `FamRealizes` is.  No Born layer over PPM branches exists
    in this repo, so no success probability is derived from this program here.
  * **The `revPerm`-free headline `ExactQFTFull.exactIQFTFull_denote` holds at ambient width `= m`
    only.**  The family program runs at `n = famWidth k bits N a ainv ≫ k+1`, and at `n > m` the
    cascade denotes `applyMat n (bitRevG m (m/2))` — the reversal of the LOW `m` wires, which is
    NOT `revPerm n`.  §2.3 (`denoteSeq_exactIQFTRotsFull_at_width`) states exactly that, at every
    `n ≥ m`, and nothing here claims the width lift.  Lifting `exactIQFTFull_denote` from width `m`
    to width `n` is `WidthTransport`'s named gap and is NOT closed here.
  * Therefore: **this file removes the defect from the compiled LIST and from the program built on
    it; it does NOT close `PPMSuccessFam.FamPhaseMarginalBridge`, and it does NOT declare residual
    (b4) discharged.**  What changed is that the program no longer OMITS the swap cascade: the
    compiled measurement-basis list is the FULL inverse QFT at its own width `k+1`, so no residual
    can arise from the omission.  Whether that kills `WidthTransport.bitRevResidual` inside the
    bridge depends on the width transport, i.e. on residual (b1b), which is untouched here — so
    (b4) is entangled with (b1b) and neither is claimed closed.  (b2) H layer normalisation and
    (b3) input frame are untouched, and the assembly of the bridge is still absent.
  * The clean-control-ancilla hypothesis of `PPMSuccessFam` is inherited unchanged.
  * `famWidth` remains wildly pessimistic (`ctrlAnc` never reuses an ancilla); no resource number
    may be read off §5's `cwidth`.
  * No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem.

  ## §D THE ACCEPTANCE TEST (numerics)

  Re-measured in `numpy` for this file, and already transcribed as `#guard`s at the list level in
  `ExactQFTFull` §1.3 (not duplicated here); §2.5 below adds the PROGRAM-level guards that are new.


  Phase marginal of `IQFTfactor · (Σ_x |x⟩|a^x mod N⟩)`, at `(N, a, m) = (15, 7, 4)`, `ord a = 4`,
  good outcomes `{0, 4, 8, 12}`:

  | measurement-basis factor | support | mass on `{0,4,8,12}` |
  |---|---|---|
  | `uc_eval (QFTinv m)` (ideal)                       | 4  | **1.0000** |
  | `revPerm m * QFTinv m` = the shipped swap-free ladder | 4  | 0.2500 |
  | `QFTinv m * revPerm m` = input-side placement      | 13 | 0.2500 |
  | **`exactIQFTRotsFull` (THE FIX)**                  | 4  | **1.0000** |

  At `(15, 2, 8)`: swap-free 4 / 0.2500, input-side 193 / 0.2500, fixed 4 / **1.0000**.  The fixed
  row coincides with the ideal row because `exactIQFTFull_denote` proves the fixed list denotes a
  nonzero scalar times `uc_eval (QFTinv m)`, and a global scalar cannot move a marginal's support;
  the Born reading of the table is a Float-model statement about WHICH matrix is the target, not a
  theorem (the scalar is proved nonzero, not proved unit-modulus).
-/
import FormalRV.Descent.ExactQFTFull
import FormalRV.Descent.FamRealizes
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.ExactShorPPMFixed

open FormalRV.Framework FormalRV.PauliRotation FormalRV.BQAlgo FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.PPMSuccessFam FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq denoteSeq_append denoteSeq_ofRot_map)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.ExactQFTFull (exactIQFTRotsFull bitRevCascadeRots opsOK_cascade width_cascade
  exactIQFTRotsFull_axisOK magicDepth_bitRevCascadeRots_le length_bitRevCascadeRots)
open FormalRV.Descent.BitRevDict (swapG bitRevG)
open FormalRV.Resource
open Matrix

/-! ## §1. THE GENERIC LAYER — `ExactShorPPM` §6–§8 over an ABSTRACT measurement-basis list.

`ExactShorPPM.exactQpeRotsN k oracle = (hLayerRots k).map ofRot ++ (oracle.map ofRot
++ exactIQFTRots k)` names `exactIQFTRots k` in the DEFINITION, so its whole downstream chain —
`exactQpeRotsN_axisOK`, `denoteSeq_exactQpeRotsN`, `exactShorPPM`, `exactShorPPM_wf`,
`exactShorQPE_then_sweep`, `exactShorProgram_compiles_and_realizes_exactly` — is unavailable for any
other stage-3 list.  **The generalisation reported below was therefore necessary, not stylistic.**

Nothing in those six proofs uses a single property of `exactIQFTRots` beyond `AxisOK`: the H layer
and the oracle are carried by `denoteSeq_ofRot_map`, the sequencing by `RotN.denoteSeq_append`, and
the lowering by the fully-generic `ExactShorPPM.lowerFlatN_denote` / `lowerFlatN_wf`.  So the six
statements below are the originals with `exactIQFTRots k` replaced by a parameter `Q`, and their
proofs are the originals verbatim. -/

/-- **THE QPE ROTATION SEQUENCE OVER AN ABSTRACT MEASUREMENT-BASIS LIST.**  Stage 1 (`hLayerRots`)
and stage 2 (the oracle) embedded by `ofRot`; stage 3 is the parameter `Q`.

`qpeRotsOver k oracle (exactIQFTRots k) = ExactShorPPM.exactQpeRotsN k oracle` by `rfl`
(§1.6). -/
def qpeRotsOver (k : Nat) (oracle : List Rot) (Q : List RotN) : List RotN :=
  (hLayerRots k).map ofRot ++ (oracle.map ofRot ++ Q)

/-! ### §1.1 Side conditions. -/

/-- **THE SIDE CONDITIONS, PARAMETRICALLY, OVER ANY `Q`.**  `ExactShorPPM.exactQpeRotsN_axisOK` with
its third arm supplied by the caller instead of being `exactIQFTRots`'.  Nothing is `decide`d. -/
theorem qpeRotsOver_axisOK (k n : Nat) (hk : k + 1 ≤ n) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (Q : List RotN)
    (hQ : ∀ r ∈ Q, AxisOK n r) :
    ∀ r ∈ qpeRotsOver (k + 1) (gateRots g) Q, AxisOK n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hLayer_axisOK (k + 1) n hk r h
  · rcases List.mem_append.mp h with h' | h'
    · exact gateRots_axisOK g hops n hw r h'
    · exact hQ r h'

/-! ### §1.2 The closed form. -/

/-- **THE QPE CLOSED FORM OVER ANY `Q`.**  `ExactShorPPM.denoteSeq_exactQpeRotsN` with the third
factor left abstract.  No error term: nothing is approximated, `denoteSeq_append` and
`denoteSeq_ofRot_map` carry the H layer and the oracle across verbatim. -/
theorem denoteSeq_qpeRotsOver (n k : Nat) (g : FormalRV.Framework.Gate) (Q : List RotN)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n) :
    denoteSeq n (qpeRotsOver (k + 1) (gateRots g) Q)
      = (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        • (denoteSeq n Q * applyMat n g * hLayerMat n (k + 1)) := by
  show denoteSeq n ((hLayerRots (k + 1)).map ofRot ++ ((gateRots g).map ofRot ++ Q)) = _
  rw [denoteSeq_append, denoteSeq_append, denoteSeq_ofRot_map, denoteSeq_ofRot_map,
      gateRots_denote_applyNat n g hops hw, hLayer_denote n (k + 1) hk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-! ### §1.3 The program. -/

/-- **THE COMPILED SHOR/QPE PROGRAM OVER ANY MEASUREMENT-BASIS LIST.**  `ExactShorPPM.exactShorPPM`
with stage 3 abstract: stages 1–3 lowered by `lowerFlatN`, then stage 4's measure-and-reset sweep at
the slot base the prefix leaves behind. -/
def shorPPMOver (n k m anc : Nat) (g : FormalRV.Framework.Gate) (Q : List RotN) : PPMProg :=
  lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q)
    ++ Prims.measurePhasePPM anc
         (PPMProg.cwidth (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q))) m

/-- **WELL FORMED AT EVERY WIDTH, OVER ANY `Q` WHOSE ROTATIONS ARE `AxisOK`.**  Nothing `decide`d. -/
theorem shorPPMOver_wf (n k m anc : Nat) (hk : k + 1 ≤ n) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (Q : List RotN)
    (hQ : ∀ r ∈ Q, AxisOK n r) :
    PPMProg.wf (shorPPMOver n k m anc g Q) = true :=
  MeasureStage.wf_append_sweep _
    (lowerFlatN_wf _ n (fun r hr => (qpeRotsOver_axisOK k n hk g hops hw Q hQ r hr).toRotOKN))
    anc m

/-! ### §1.4 The unitary stages, then the sweep. -/

/-- The analogue of `ExactShorPPM.exactShorQPE_then_sweep` over any `Q`; the composition lemma
`MeasureStage.progDenote_append_sweep_mulVec` is generic in the prefix program and is reused
unchanged, as is `ExactShorPPM.lowerFlatN_denote`. -/
theorem shorQPEOver_then_sweep (n k m : Nat) (g : FormalRV.Framework.Gate) (Q : List RotN)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (hQ : ∀ r ∈ Q, AxisOK n r)
    (anc : Nat) (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))) ω outs
        (lowerFlatN n outs.length (qpeRotsOver (k + 1) (gateRots g) Q)
          ++ Prims.measurePhasePPM anc
              (MeasureStage.afterTrace ω outs
                (lowerFlatN n outs.length (qpeRotsOver (k + 1) (gateRots g) Q))).length m)).mulVec
      (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))
        (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q)) n ψ)
    = (branchScalarN ω (qpeRotsOver (k + 1) (gateRots g) Q) outs.length
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))) ω
          (MeasureStage.afterTrace ω outs
            (lowerFlatN n outs.length (qpeRotsOver (k + 1) (gateRots g) Q)))
          (Prims.measurePhasePPM anc
            (MeasureStage.afterTrace ω outs
              (lowerFlatN n outs.length (qpeRotsOver (k + 1) (gateRots g) Q))).length m)).mulVec
        (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))
          (ancOutAmpsN ω (qpeRotsOver (k + 1) (gateRots g) Q) outs.length) n
          ((denoteSeq n Q * applyMat n g * hLayerMat n (k + 1)).mulVec ψ)) := by
  have hax := qpeRotsOver_axisOK k n hk g hops hw Q hQ
  rw [MeasureStage.progDenote_append_sweep_mulVec,
      lowerFlatN_denote (qpeRotsOver (k + 1) (gateRots g) Q) n ψ ω outs
        (fun r hr => (hax r hr).1) (fun r hr => (hax r hr).2.1)
        (fun r hr => (hax r hr).2.2.2),
      denoteSeq_qpeRotsOver n k g Q hops hw hk,
      smul_mulVec, stateOver_smul, smul_smul, Matrix.mulVec_smul]

/-! ### §1.5 The generic per-branch capstone. -/

/-- **★★★ THE GENERIC PER-BRANCH CAPSTONE.**  On every measurement branch `ω`, the compiled PPM
program of all four stages — H layer, oracle, the ABSTRACT measurement-basis stage `Q`, phase-register
sweep — applied to `ψ ⊗ ancillas` equals an explicit branch scalar times the stage-4 operator applied
to `(denoteSeq n Q · applyMat n g · hLayerMat n (k+1)) · ψ`, with the ancilla register in its
collapsed configuration.

Instantiating at `Q = exactIQFTRots (k+1)` reproves
`ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly` (§1.6); instantiating at
`Q = ExactQFTFull.exactIQFTRotsFull (k+1)` gives §4, the point of this file.

⚠ Honest scope inherited verbatim from the original: PER-BRANCH and un-normalised (no Born sum, no
probability), and `g` is a `Gate` parameter — the `applyNat`-faithfulness of the stage-2 compilation
is `ShorCapstone` §D.6's named gap and is neither used nor closed here. -/
theorem shorProgramOver_realizes_exactly
    (n k m anc : Nat) (g : FormalRV.Framework.Gate) (Q : List RotN)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (hQ : ∀ r ∈ Q, AxisOK n r)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))) ω []
        (shorPPMOver n k m anc g Q)).mulVec
      (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))
        (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q)) n ψ)
    = (branchScalarN ω (qpeRotsOver (k + 1) (gateRots g) Q) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q)))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q))) m)).mulVec
        (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))
          (ancOutAmpsN ω (qpeRotsOver (k + 1) (gateRots g) Q) 0) n
          ((denoteSeq n Q * applyMat n g * hLayerMat n (k + 1)).mulVec ψ)) := by
  have h := shorQPEOver_then_sweep n k m g Q hops hw hk hQ anc ω [] ψ
  rw [MeasureStage.afterTrace_length] at h
  simpa only [List.length_nil, Nat.zero_add, shorPPMOver] using h

/-! ### §1.6 FAITHFULNESS OF THE GENERALISATION — the pre-existing objects are the `Q =
`exactIQFTRots`` instance, on the nose.

These are the negative controls on §1: if the generic layer had drifted from `ExactShorPPM`'s, the
`rfl`s below would fail and the last theorem would not typecheck against the pre-existing
statement. -/

theorem qpeRotsOver_exactIQFTRots (k : Nat) (oracle : List Rot) :
    qpeRotsOver k oracle (exactIQFTRots k) = exactQpeRotsN k oracle := rfl

theorem shorPPMOver_exactIQFTRots (n k m anc : Nat) (g : FormalRV.Framework.Gate) :
    shorPPMOver n k m anc g (exactIQFTRots (k + 1)) = exactShorPPM n k m anc g := rfl

/-- **THE GENERIC CAPSTONE SUBSUMES THE PRE-EXISTING ONE.**  Its statement at
`Q = exactIQFTRots (k+1)` IS `ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly`, proved
here from §1.5 alone — so §1 is a strict generalisation and not a parallel development. -/
theorem shorProgramOver_subsumes_exact
    (n k m anc : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω []
        (exactShorPPM n k m anc g)).mulVec
      (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
        (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ)
    = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots g)) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m)).mulVec
        (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
          (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots g)) 0) n
          ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
              * hLayerMat n (k + 1)).mulVec ψ)) :=
  shorProgramOver_realizes_exactly n k m anc g (exactIQFTRots (k + 1)) hops hw hk
    (exactIQFTRots_axisOK n (k + 1) hk) ω ψ

/-! ## §2. THE FIXED OBJECTS. -/

/-- **THE FIXED QPE ROTATION SEQUENCE.**  `ExactShorPPM.exactQpeRotsN` with stage 3 replaced by the
FULL exact inverse QFT `ExactQFTFull.exactIQFTRotsFull k` — the swap-free ladder followed by the
bit-reversal swap cascade the ladder deliberately omits.  Stages 1 and 2 are untouched: in
particular the oracle list is whatever the caller passes, and §2.4 instantiates it at
`PPMSuccessFam.famOracleGate`, whose `revIndex` convention is kept. -/
def exactQpeRotsFixed (k : Nat) (oracle : List Rot) : List RotN :=
  qpeRotsOver k oracle (exactIQFTRotsFull k)

/-- The fixed list is the DEFECTIVE list with the swap cascade appended AT THE END — the order that
cancels a LEFT `revPerm` (`ExactQFTFull` §1, measured before it was proved).  Pure
`List.append_assoc`: `A ++ (B ++ (C ++ D)) = (A ++ (B ++ C)) ++ D`. -/
theorem exactQpeRotsFixed_eq_append (k : Nat) (oracle : List Rot) :
    exactQpeRotsFixed k oracle = exactQpeRotsN k oracle ++ bitRevCascadeRots k := by
  simp only [exactQpeRotsFixed, qpeRotsOver, exactQpeRotsN, exactIQFTRotsFull, List.append_assoc]

/-! ### §2.2 The side conditions of the fixed stage 3. -/

theorem exactQpeRotsFixed_axisOK (k n : Nat) (hk : k + 1 ≤ n) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    ∀ r ∈ exactQpeRotsFixed (k + 1) (gateRots g), AxisOK n r :=
  qpeRotsOver_axisOK k n hk g hops hw _ (exactIQFTRotsFull_axisOK n (k + 1) hk (Nat.succ_pos k))

/-! ### §2.3 ⚠ THE FIXED STAGE-3 FACTOR AT AMBIENT WIDTH `n > m` — the honest statement.

`ExactQFTFull.exactIQFTFull_denote` is a width-`m` theorem: at ambient width `m` the cascade denotes
`revPerm m` and cancels the ladder's `revPerm m` outright.  The family program runs at
`n = famWidth … ≫ m`, and there the cascade denotes `applyMat n (bitRevG m (m/2))`, the reversal of
the LOW `m` wires — NOT `revPerm n`.  The theorem below is what is actually true at every `n ≥ m`,
and it is all this file claims about the factor.  Lifting the width-`m` headline to width `n` is
`WidthTransport`'s named gap (§C). -/

/-- **THE FIXED STAGE-3 FACTOR, AT ANY AMBIENT WIDTH `n ≥ m`.**  Appending the cascade multiplies the
defective factor ON THE LEFT by the cascade's own Boolean permutation matrix at width `n`, times one
global phase.  At `n = m` this specialises to `ExactQFTFull.exactIQFTFull_denote_eq_cascade_mul`,
whose right factor is then `revPerm m`; at `n > m` it is NOT `revPerm n` and no such claim is
made. -/
theorem denoteSeq_exactIQFTRotsFull_at_width (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    denoteSeq n (exactIQFTRotsFull m)
      = gphase (bitRevG m (m / 2))
        • (applyMat n (bitRevG m (m / 2)) * denoteSeq n (exactIQFTRots m)) := by
  show denoteSeq n (exactIQFTRots m ++ bitRevCascadeRots m) = _
  rw [denoteSeq_append,
      show bitRevCascadeRots m = (gateRots (bitRevG m (m / 2))).map ofRot from rfl,
      denoteSeq_ofRot_map,
      gateRots_denote_applyNat n (bitRevG m (m / 2)) (opsOK_cascade m hm)
        (le_trans (width_cascade m hm) hmn),
      Matrix.smul_mul]

/-! ### §2.4 THE FIXED PROGRAM. -/

/-- **★★★ THE FIXED FAMILY PROGRAM.**  `PPMSuccessFam.exactShorPPMFam` with its inverse-QFT stage
replaced by the FULL exact inverse QFT.  A genuine `PPMProg`, built through `lowerFlatN` exactly as
the original is, on the same register `famWidth k bits N a ainv`, with the SAME oracle gate
`PPMSuccessFam.famOracleGate k bits N a ainv` — unchanged, `revIndex` and all. -/
noncomputable def exactShorPPMFixed (k bits N a ainv anc : Nat) : PPMProg :=
  shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc (famOracleGate k bits N a ainv)
    (exactIQFTRotsFull (k + 1))

/-- The fixed program's stage-1–3 prefix is LITERALLY the lowering of `exactQpeRotsFixed`, and its
stage-3 segment is LITERALLY `ExactQFTFull.exactIQFTRotsFull (k+1)`.  `rfl`, so that the syntactic
joint is inspectable rather than asserted (the analogue of
`ExactShorPPM.exactShorPPM_qft_segment`). -/
theorem exactShorPPMFixed_qft_segment (k bits N a ainv anc : Nat) :
    exactShorPPMFixed k bits N a ainv anc
      = lowerFlatN (famWidth k bits N a ainv) 0
            ((hLayerRots (k + 1)).map ofRot
              ++ ((gateRots (famOracleGate k bits N a ainv)).map ofRot
                    ++ exactIQFTRotsFull (k + 1)))
          ++ Prims.measurePhasePPM anc
              (PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0
                ((hLayerRots (k + 1)).map ofRot
                  ++ ((gateRots (famOracleGate k bits N a ainv)).map ofRot
                        ++ exactIQFTRotsFull (k + 1))))) (k + 1) := rfl

/-- **THE ORACLE IS THE SAME OBJECT.**  The fixed program and `PPMSuccessFam.exactShorPPMFam` are
built from the identical oracle gate at the identical width — the repair touches stage 3 only.  (Both
sides are `rfl`-transparent; this states the shared sub-object explicitly so that no reader has to
take "the oracle is unchanged" on trust.) -/
theorem exactShorPPMFixed_oracle_is_famOracleGate (k bits N a ainv anc : Nat) :
    exactShorPPMFixed k bits N a ainv anc
      = shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc (famOracleGate k bits N a ainv)
          (exactIQFTRotsFull (k + 1))
    ∧ exactShorPPMFam k bits N a ainv anc
      = shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc (famOracleGate k bits N a ainv)
          (exactIQFTRots (k + 1)) :=
  ⟨rfl, rfl⟩

/-! ### §2.5 VALIDATION OF THE PROGRAM-LEVEL OBJECTS, AT TOY SIZE.

The Float acceptance table of §D is a statement about the stage-3 MATRIX and its guards live in
`ExactQFTFull` §1.3.  What is new here is the PROGRAM, so these guards measure the program: the
ORDER of the transplant, the well-formedness of the compiled object, and the exact price.  They run
at toy `(n, k)`; the family instance is not `#eval`-able (`famWidth 7 5 15 2 8` overflows the
elaborator, `FamRealizes.lean:140`). -/

/-! **THE ORDER, AT THE PROGRAM'S OWN LIST.**  The cascade lands at the END of the QPE sequence —
the placement that cancels a LEFT `revPerm` — and the PREPENDED variant is a genuinely different
list, so `exactQpeRotsFixed_eq_append` is not an identity that would hold either way. -/
#guard (exactQpeRotsFixed 4 ([] : List Rot)).drop (exactQpeRotsN 4 ([] : List Rot)).length
        == bitRevCascadeRots 4
#guard qpeRotsOver 4 ([] : List Rot) (bitRevCascadeRots 4 ++ exactIQFTRots 4)
        != exactQpeRotsFixed 4 ([] : List Rot)
/-! NEGATIVE CONTROL: the fixed list does NOT begin with the cascade. -/
#guard (exactQpeRotsFixed 4 ([] : List Rot)).take 18 != bitRevCascadeRots 4
/-! …and the transplant is not a no-op: it lengthens the sequence. -/
#guard (exactQpeRotsFixed 4 ([] : List Rot)).length
        == (exactQpeRotsN 4 ([] : List Rot)).length + 18
#guard (exactQpeRotsFixed 8 ([] : List Rot)).length
        == (exactQpeRotsN 8 ([] : List Rot)).length + 36

/-! **THE COMPILED PROGRAM IS WELL FORMED** at a toy `(n, k, m, anc)`, for the fixed list and for the
defective one alike — so §3's parametric theorem is not passing on a vacuous `PPMProg`. -/
#guard PPMProg.wf (shorPPMOver 3 1 2 0 Gate.I (exactIQFTRotsFull 2)) == true
#guard PPMProg.wf (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRotsFull 8)) == true

/-! **THE PRICE OF THE REPAIR, MEASURED.**  `countMagicT` and `magicDepth` are UNCHANGED (the cascade
is Clifford); the `cwidth` grows by exactly `2` outcome slots per cascade rotation, i.e.
`2 · 9 · ⌊m/2⌋`.  These are the numbers §5 proves. -/
#guard countMagicT (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRotsFull 8))
        == countMagicT (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8))
#guard countMagicT (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRotsFull 8)) == 91
#guard magicDepth (exactQpeRotsFixed 8 ([] : List Rot))
        == magicDepth (exactQpeRotsN 8 ([] : List Rot))
#guard PPMProg.cwidth (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRotsFull 8)) == 706
#guard PPMProg.cwidth (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) == 634
#guard 706 == 634 + 2 * (9 * (8 / 2))
#guard PPMProg.cwidth (shorPPMOver 3 1 2 0 Gate.I (exactIQFTRotsFull 2))
        == PPMProg.cwidth (shorPPMOver 3 1 2 0 Gate.I (exactIQFTRots 2)) + 2 * (9 * (2 / 2))
/-! NEGATIVE CONTROL on the price: the `T` count is NOT unchanged for a non-Clifford insertion, so
"unchanged" above is a property of the cascade and not of `countMagicT` being blind. -/
private def cczProbeRots : List RotN := (gateRots (Gate.CCX 0 1 2)).map ofRot
#guard countMagicT (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8 ++ cczProbeRots))
        != countMagicT (shorPPMOver 9 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8))

/-! ## §3. WELL-FORMEDNESS — parametric, nothing `decide`d. -/

/-- **★★★ THE FIXED FAMILY PROGRAM IS WELL FORMED.**  Every outcome slot binds in order, every
selector and correction reads an already-bound slot, every emitted Pauli product is canonical and
nonempty — at every parameter tuple satisfying the multiplier's four preconditions.  Matches
`PPMSuccessFam.exactShorPPMFam_wf` hypothesis for hypothesis; the two Gate-IR guards are
`PPMSuccessFam`'s own parametric ones, reused unchanged, and the new stage-3 arm is
`ExactQFTFull.exactIQFTRotsFull_axisOK`.  Nothing here is `decide`d (at `N = 15` the cascade carries
≈3200 control ancillas, so `decide` is not an option anyway). -/
theorem exactShorPPMFixed_wf (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (exactShorPPMFixed k bits N a ainv anc) = true :=
  shorPPMOver_wf (famWidth k bits N a ainv) k (k + 1) anc (phase_le_famWidth k bits N a ainv) _
    (famOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (famOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (exactIQFTRotsFull (k + 1))
    (exactIQFTRotsFull_axisOK (famWidth k bits N a ainv) (k + 1)
      (phase_le_famWidth k bits N a ainv) (Nat.succ_pos k))

/-! ## §4. ★★★★ THE PER-BRANCH DENOTATION OF THE FIXED PROGRAM. -/

/-- **★★★★ THE FIXED PROGRAM'S EXACT PER-BRANCH DENOTATION.**  The analogue of
`FamRealizes.exactShorPPMFam_realizes_exactly` for the repaired program: on EVERY measurement branch
`ω`, the compiled PPM program of all four stages — H layer, the `k+1` CONTROLLED POWERS
(`famOracleGate`, `revIndex` unchanged), the **FULL exact inverse QFT** and the phase-register sweep
— applied to `ψ ⊗ ancillas` equals an explicit branch scalar times the stage-4 operator applied to

    (denoteSeq n (exactIQFTRotsFull (k+1)) · applyMat n (famOracleGate …) · hLayerMat n (k+1)) · ψ

with the ancilla register collapsed, where `n = famWidth k bits N a ainv`.

**The ONLY difference from `FamRealizes.exactShorPPMFam_realizes_exactly` is that the
measurement-basis factor is `exactIQFTRotsFull (k+1)` instead of `exactIQFTRots (k+1)`** — i.e. the
list whose width-`(k+1)` denotation is `scalar • uc_eval (BaseUCom.QFTinv (k+1))` with NO `revPerm`
(`ExactQFTFull.exactIQFTFull_denote`) instead of the list that carries one.  Every stage is EXACT:
no band parameter, no `iqftMat`, no `ε` anywhere in the statement or the hypotheses.

⚠ §C: this is per-branch and un-normalised; the `revPerm`-free identification of the stage-3 factor
holds at ambient width `k+1`, and the width-`famWidth` lift is `WidthTransport`'s named gap. -/
theorem exactShorPPMFixed_realizes_exactly (k bits N a ainv anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ω : Nat → Bool) (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    (progDenote (ampsWidth (famWidth k bits N a ainv)
          (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))) ω []
        (exactShorPPMFixed k bits N a ainv anc)).mulVec
      (stateOver
        (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))
        (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))
        (famWidth k bits N a ainv) ψ)
    = (branchScalarN ω
          (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0
        * (gphase (famOracleGate k bits N a ainv)
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth (famWidth k bits N a ainv)
            (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))) ω
            (MeasureStage.afterTrace ω []
              (lowerFlatN (famWidth k bits N a ainv) 0
                (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv)))))
            (Prims.measurePhasePPM anc
              (PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0
                (exactQpeRotsFixed (k + 1)
                  (gateRots (famOracleGate k bits N a ainv))))) (k + 1))).mulVec
          (stateOver
            (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (ancOutAmpsN ω
              (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0)
            (famWidth k bits N a ainv)
            ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRotsFull (k + 1))
                * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
                * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)) :=
  shorProgramOver_realizes_exactly (famWidth k bits N a ainv) k (k + 1) anc
    (famOracleGate k bits N a ainv) (exactIQFTRotsFull (k + 1))
    (famOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (famOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (phase_le_famWidth k bits N a ainv)
    (exactIQFTRotsFull_axisOK (famWidth k bits N a ainv) (k + 1)
      (phase_le_famWidth k bits N a ainv) (Nat.succ_pos k)) ω ψ

/-- **★★★★ THE CONJUNCTION, IN ONE STATEMENT** — the analogue of
`FamRealizes.exactShorPPMFam_wf_and_realizes`.  ONE `PPMProg` that is well formed AND has the exact
per-branch denotation with the FULL inverse QFT.  Both conjuncts depend on the same
`(k, bits, N, a, ainv, anc)`; there is no free parameter linking them. -/
theorem exactShorPPMFixed_wf_and_realizes (k bits N a ainv anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (exactShorPPMFixed k bits N a ainv anc) = true
    ∧ ∀ (ω : Nat → Bool) (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ),
        (progDenote (ampsWidth (famWidth k bits N a ainv)
              (ancAmpsN (exactQpeRotsFixed (k + 1)
                (gateRots (famOracleGate k bits N a ainv))))) ω []
            (exactShorPPMFixed k bits N a ainv anc)).mulVec
          (stateOver
            (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (ancAmpsN (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (famWidth k bits N a ainv) ψ)
        = (branchScalarN ω
              (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0
            * (gphase (famOracleGate k bits N a ainv)
                * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
          • (progDenote (ampsWidth (famWidth k bits N a ainv)
                (ancAmpsN (exactQpeRotsFixed (k + 1)
                  (gateRots (famOracleGate k bits N a ainv))))) ω
                (MeasureStage.afterTrace ω []
                  (lowerFlatN (famWidth k bits N a ainv) 0
                    (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv)))))
                (Prims.measurePhasePPM anc
                  (PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0
                    (exactQpeRotsFixed (k + 1)
                      (gateRots (famOracleGate k bits N a ainv))))) (k + 1))).mulVec
              (stateOver
                (ancAmpsN (exactQpeRotsFixed (k + 1)
                  (gateRots (famOracleGate k bits N a ainv))))
                (ancOutAmpsN ω
                  (exactQpeRotsFixed (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0)
                (famWidth k bits N a ainv)
                ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRotsFull (k + 1))
                    * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
                    * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)) :=
  ⟨exactShorPPMFixed_wf k bits N a ainv anc hbits hN_pos hN hN2,
   fun ω ψ => exactShorPPMFixed_realizes_exactly k bits N a ainv anc hbits hN_pos hN hN2 ω ψ⟩

/-! ## §5. THE COST OF THE REPAIR. -/

/-- The generic slot column: two outcome slots per teleport block plus one per swept phase wire. -/
theorem shorPPMOver_cwidth (n k m anc : Nat) (g : FormalRV.Framework.Gate) (Q : List RotN) :
    PPMProg.cwidth (shorPPMOver n k m anc g Q)
      = ((qpeRotsOver (k + 1) (gateRots g) Q).map rotSlotsN).sum + m := by
  show PPMProg.cwidth (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q)
      ++ Prims.measurePhasePPM _ _ m) = _
  rw [MeasureStage.append_sweep_cwidth, lowerFlatN_cwidth]

/-- `countMagicT` on the generic program: one `|T⟩` marker per rotation of depth `≥ 3`.  As in
`ExactShorPPM.exactShorPPM_magicT` this is an UNDER-count of consumed magic states — the depth-`≥ 4`
cascade states are not `useT` markers. -/
theorem shorPPMOver_magicT (n k m anc : Nat) (g : FormalRV.Framework.Gate) (Q : List RotN) :
    countMagicT (shorPPMOver n k m anc g Q)
      = (qpeRotsOver (k + 1) (gateRots g) Q).countP (fun r => decide (3 ≤ r.angle.exp)) := by
  show countMagicT (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q)
      ++ Prims.measurePhasePPM _ _ m) = _
  rw [MeasureStage.append_sweep_magicT, lowerFlatN_magicT]

/-- **THE REPAIR ADDS NO `|T⟩`.**  The appended cascade is Clifford
(`ExactQFTFull.magicDepth_bitRevCascadeRots_le : magicDepth (bitRevCascadeRots m) ≤ 2`), so every one
of its rotations sits at exponent `≤ 2` and none is counted by `countMagicT`.  Hence the fixed
program's `T` marker count is EQUAL to the defective program's. -/
theorem exactShorPPMFixed_magicT_eq_fam (k bits N a ainv anc : Nat) :
    countMagicT (exactShorPPMFixed k bits N a ainv anc)
      = countMagicT (exactShorPPMFam k bits N a ainv anc) := by
  have hcasc : ∀ r ∈ bitRevCascadeRots (k + 1), ¬ (3 ≤ r.angle.exp) := by
    intro r hr
    have h := magicDepth_bitRevCascadeRots_le (k + 1)
    have hle : r.angle.exp ≤ magicDepth (bitRevCascadeRots (k + 1)) :=
      le_magicDepth_of_mem hr
    omega
  rw [show countMagicT (exactShorPPMFixed k bits N a ainv anc)
        = countMagicT (shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc
            (famOracleGate k bits N a ainv) (exactIQFTRotsFull (k + 1))) from rfl,
      show countMagicT (exactShorPPMFam k bits N a ainv anc)
        = countMagicT (shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc
            (famOracleGate k bits N a ainv) (exactIQFTRots (k + 1))) from rfl,
      shorPPMOver_magicT, shorPPMOver_magicT,
      show qpeRotsOver (k + 1) (gateRots (famOracleGate k bits N a ainv))
            (exactIQFTRotsFull (k + 1))
          = exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))
              ++ bitRevCascadeRots (k + 1) from
        exactQpeRotsFixed_eq_append (k + 1) (gateRots (famOracleGate k bits N a ainv)),
      List.countP_append]
  have : (bitRevCascadeRots (k + 1)).countP (fun r => decide (3 ≤ r.angle.exp)) = 0 := by
    rw [List.countP_eq_zero]
    intro r hr
    simp only [decide_eq_true_eq]
    exact hcasc r hr
  rw [this, Nat.add_zero]
  rfl

/-- The rotation-count price of the repair, exactly: `9` rotations per swap (3 CNOTs × 3 rotations)
times `(k+1)/2` swaps, and nothing else. -/
theorem exactQpeRotsFixed_length (k : Nat) (oracle : List Rot) :
    (exactQpeRotsFixed k oracle).length
      = (exactQpeRotsN k oracle).length + 9 * (k / 2) := by
  rw [exactQpeRotsFixed_eq_append, List.length_append, length_bitRevCascadeRots]

/-- `cnotGate`'s three rotations, as a literal list — `rfl`, since `gateRots (.CX c t)` is
`(cnotGate c t).flatten` (`GateBridge.lean:55`) and all three angles are `π/4`. -/
theorem gateRots_CX_eq (c t : Nat) :
    gateRots (Gate.CX c t)
      = [⟨false, RAngle.piQuarter, mk2 c PKind.z t PKind.x⟩,
         ⟨true, RAngle.piQuarter, [⟨c, PKind.z⟩]⟩,
         ⟨true, RAngle.piQuarter, [⟨t, PKind.x⟩]⟩] := rfl

theorem rotSlotsN_gateRots_CX (c t : Nat) :
    ∀ r ∈ (gateRots (Gate.CX c t)).map ofRot, rotSlotsN r = 2 := by
  intro r hr
  rw [gateRots_CX_eq] at hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

theorem rotSlotsN_gateRots_swapG (a b : Nat) :
    ∀ r ∈ (gateRots (swapG a b)).map ofRot, rotSlotsN r = 2 := by
  intro r hr
  rw [show gateRots (swapG a b)
        = (gateRots (Gate.CX a b) ++ gateRots (Gate.CX b a)) ++ gateRots (Gate.CX a b) from rfl,
      List.map_append, List.map_append] at hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact rotSlotsN_gateRots_CX a b r h'
    · exact rotSlotsN_gateRots_CX b a r h'
  · exact rotSlotsN_gateRots_CX a b r h

/-- Every cascade rotation is a `π/4`, hence binds exactly `2` outcome slots.  Induction on the
cascade's own recursion: the `Gate.I` base emits nothing, each `swapG` contributes three
`cnotGate`s. -/
theorem rotSlotsN_bitRevCascadeRots (m : Nat) :
    ∀ r ∈ bitRevCascadeRots m, rotSlotsN r = 2 := by
  suffices h : ∀ i, ∀ r ∈ (gateRots (bitRevG m i)).map ofRot, rotSlotsN r = 2 from h (m / 2)
  intro i
  induction i with
  | zero => intro r hr; cases hr
  | succ i ih =>
      intro r hr
      rw [show gateRots (bitRevG m (i + 1))
            = gateRots (bitRevG m i) ++ gateRots (swapG i (m - 1 - i)) from rfl,
          List.map_append] at hr
      rcases List.mem_append.mp hr with h | h
      · exact ih r h
      · exact rotSlotsN_gateRots_swapG i (m - 1 - i) r h

theorem sum_map_rotSlotsN_of_all_two (l : List RotN) (h : ∀ r ∈ l, rotSlotsN r = 2) :
    (l.map rotSlotsN).sum = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons r t ih =>
      rw [List.map_cons, List.sum_cons, h r List.mem_cons_self,
          ih (fun s hs => h s (List.mem_cons_of_mem _ hs)), List.length_cons]
      omega

/-- **THE SLOT PRICE OF THE REPAIR, EXACTLY.**  The one column the fix is NOT free in: each of the
`9·⌊(k+1)/2⌋` cascade rotations is a teleport block binding `2` outcome slots, so the fixed program's
classical register is exactly `2·9·⌊(k+1)/2⌋` slots wider than `PPMSuccessFam.exactShorPPMFam`'s.
(Measured at `(n,k) = (9,7)`: `706 = 634 + 72`, §2.5.) -/
theorem exactShorPPMFixed_cwidth_eq_fam_add (k bits N a ainv anc : Nat) :
    PPMProg.cwidth (exactShorPPMFixed k bits N a ainv anc)
      = PPMProg.cwidth (exactShorPPMFam k bits N a ainv anc) + 2 * (9 * ((k + 1) / 2)) := by
  have hfix : PPMProg.cwidth (exactShorPPMFixed k bits N a ainv anc)
      = ((exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))).map rotSlotsN).sum
        + 2 * (9 * ((k + 1) / 2)) + (k + 1) := by
    rw [show PPMProg.cwidth (exactShorPPMFixed k bits N a ainv anc)
          = PPMProg.cwidth (shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc
              (famOracleGate k bits N a ainv) (exactIQFTRotsFull (k + 1))) from rfl,
        shorPPMOver_cwidth,
        show qpeRotsOver (k + 1) (gateRots (famOracleGate k bits N a ainv))
              (exactIQFTRotsFull (k + 1))
            = exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))
                ++ bitRevCascadeRots (k + 1) from
          exactQpeRotsFixed_eq_append (k + 1) (gateRots (famOracleGate k bits N a ainv)),
        List.map_append, List.sum_append,
        sum_map_rotSlotsN_of_all_two _ (rotSlotsN_bitRevCascadeRots (k + 1)),
        length_bitRevCascadeRots]
  have hfam : PPMProg.cwidth (exactShorPPMFam k bits N a ainv anc)
      = ((exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))).map rotSlotsN).sum
        + (k + 1) := by
    rw [show PPMProg.cwidth (exactShorPPMFam k bits N a ainv anc)
          = PPMProg.cwidth (exactShorPPM (famWidth k bits N a ainv) k (k + 1) anc
              (famOracleGate k bits N a ainv)) from rfl,
        exactShorPPM_cwidth]
  rw [hfix, hfam]
  omega

/-! ## §6. GATES. -/

#verify_clean FormalRV.Descent.ExactShorPPMFixed.qpeRotsOver_axisOK
#verify_clean FormalRV.Descent.ExactShorPPMFixed.denoteSeq_qpeRotsOver
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorPPMOver_wf
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorQPEOver_then_sweep
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorProgramOver_realizes_exactly
#verify_clean FormalRV.Descent.ExactShorPPMFixed.qpeRotsOver_exactIQFTRots
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorPPMOver_exactIQFTRots
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorProgramOver_subsumes_exact
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactQpeRotsFixed_eq_append
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactQpeRotsFixed_axisOK
#verify_clean FormalRV.Descent.ExactShorPPMFixed.denoteSeq_exactIQFTRotsFull_at_width
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_qft_segment
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_oracle_is_famOracleGate
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_wf
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_realizes_exactly
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_wf_and_realizes
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorPPMOver_cwidth
#verify_clean FormalRV.Descent.ExactShorPPMFixed.shorPPMOver_magicT
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_magicT_eq_fam
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactQpeRotsFixed_length
#verify_clean FormalRV.Descent.ExactShorPPMFixed.gateRots_CX_eq
#verify_clean FormalRV.Descent.ExactShorPPMFixed.rotSlotsN_gateRots_CX
#verify_clean FormalRV.Descent.ExactShorPPMFixed.rotSlotsN_gateRots_swapG
#verify_clean FormalRV.Descent.ExactShorPPMFixed.rotSlotsN_bitRevCascadeRots
#verify_clean FormalRV.Descent.ExactShorPPMFixed.sum_map_rotSlotsN_of_all_two
#verify_clean FormalRV.Descent.ExactShorPPMFixed.exactShorPPMFixed_cwidth_eq_fam_add

end FormalRV.Descent.ExactShorPPMFixed
