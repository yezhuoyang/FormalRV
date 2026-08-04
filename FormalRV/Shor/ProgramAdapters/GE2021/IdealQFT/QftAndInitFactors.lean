/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors
  ═══════════════════════════════════════════════════════════════
  ★★★★★★ **GAPS G3 (the QFT factor) AND G4 (the init factor), attacked separately.**

  ## G3 — THE QFT FACTOR IS WELL-POSED AT `matchedS`, AND ITS RESIDUE IS **ONLY** THE BIT REVERSAL

  `ChannelIdentification.qft_factor_widths_disagree_at_the_repo_witness` reports that
  `QFTFactorMatches` cannot even be *asked* at `witnessS`: the program's control blocks are `4` and
  `2` wide, `U_post`'s are `S.ℓ + S.m = 9` and `S.ℓ = 3`.  §1 shows `matchedS` (ℓ = m = 2) gives
  EXACTLY `4` and `2`, that this is the ONLY admissible `(ℓ, m)` that does, and §2 then reduces both
  sides at those widths to explicit named products:

      program  (StageComposition.stageU)        =  (BR₂·IQFT₂) · (BR₄·IQFT₄)
      pipeline (flatControlBitReverse ; twoRegQFT) =  IQFT₂ · IQFT₄ · BR₆

  where — and this is the point — **the two `IQFT` factors are literally the same terms on both
  sides, at the same base wires** (`IQFT 4` at `off+400`, `IQFT 2` at `off+404`).  So at the matched
  widths the QFT factor carries no angle, no amplitude and no analysis:
  `matched_qft_residue_is_only_the_bit_reversals` proves the obligation is EQUIVALENT to an equation
  whose only asymmetry is WHERE the bit reversals sit relative to those two identical factors — two
  per-block ones on the left of the program's, one joint one on the right of the pipeline's.
  `ReadIndexMap`'s already-proved index tables at `(4,2)` say the two reversal conventions disagree
  at **every** wire of the band.

  ⚠ The correction is **TWO-SIDED** — measured, `.recycle_design/validate_qft_widths.py` §B (and
  `validate_idealqft_reference_unitary.py` C5): `prog = BR_perblock · pipe · BR_joint`, and NO
  one-sided wire-permutation correction exists.  Nothing here states a one-sided form.

  ## ★★★★★★ G3's CRUX — **YES, ONE SETTING CAN DO BOTH**, and §3 exhibits it

  G1 left a tension: `witnessS` is where the wire-map fit is satisfiable, `matchedS` is where the
  QFT block widths match.  §3 answers the question the tension poses.  Under `params`, the three
  constraints are

      (Q)  ℓ + m = 4  and  ℓ = 2                                  (QFT block widths)
      (W)  off + 400 = eBaseDefaultVMul wEmax wMmax (cm+rest) = S.bits   (WireMap §4)
      (C)  1515 ≤ 2·S.bits + 3·(2ℓ + m)                           (WireMap.lean:608)

  (Q) forces `(ℓ,m) = (2,2)`, hence `2ℓ+m = 6`, hence (C) forces `S.bits ≥ 749`.  `matchedS.bits`
  is `63`, which is why every `matchedS` statement in `WireMap` refutes.  But `EHWeldSetting.h_bits`
  is `N ≤ 2^bits` — an UPPER bound only — so `bits` is otherwise a FREE field.  §3 defines

      `bridgeS` := `matchedS` with `bits := 750`

  and proves, unconditionally: the QFT widths still match, `EHMulConcreteSideConditions bridgeS 1 1
  17 231 28 2` is **INHABITED**, the wire-map fit holds at the FORCED offset `off = 350`, the
  program's control wire `off + 900` now sits INSIDE `fullDimM bridgeS 1 1 25 223 = 1252`, and
  `EHNoWrap bridgeS` survives.

  ⚠⚠ SAY THIS EXACTLY, BECAUSE IT IS EASY TO OVERREAD:
  * This closes **no seam**.  It removes three ARITHMETIC obstructions and touches none of the five
    structural mismatches of `ChannelIdentification` §6, nor the reversal residue of §2 here.
  * `bridgeS` is **NOT paper-faithful**: GE2021 takes the target register at `bits ≈ log₂ N`, and
    `bridgeS` has `N = 55` with `bits = 750`.  What makes the inflation legal is `h_bits`'s
    one-sided form together with `params.ht`, which pins `S.bits` to a WIRE COUNT
    (`eBaseDefaultVMul`) rather than to `log₂ N`.  Those are two different quantities and this file
    says so (`ht_pins_bits_to_a_wire_count_not_to_log_N`).
  * `bits = 749` CLEARS `WireMap`'s floor and is still infeasible (`bridge_floor_is_a_relaxation`):
    the floor drops `ht`'s integrality.  The true minimum at this column is `750`.

  ## G4 — THE INIT FACTOR: the coset preps ARE the pipeline's coset window, per branch

  §4 identifies the open sub-factor `dataScratchPrepRecast` at the level that is actually available.
  `cosetWindowLSBState bits N cm k` sums over `cosetWindow (2^bits) N cm k`, and
  `CosetPrepBranchValue bits N k regBase j g` puts `(k + j·N) % 2^bits` in the program's register on
  branch `j`.  §4 proves the branch map `j ↦ (k + j·N) % 2^bits` is a BIJECTION onto that window
  (injective under no-wrap, surjective with no hypothesis at all), and therefore that the shipped
  `cosetPrepFromZero` — via `ShippedLayoutBundle.cosetPrep_at_the_shipped_constants` — leaves the
  register holding, bit for bit, the label of a genuine `cosetWindowLSBState` summand.

  ⚠ RAIL, AND IT IS THE WHOLE RESIDUE OF §4: `Circ.applyNat` sends `.H` to the identity, and
  `hadamards` sits INSIDE `cosetPrepFromZero` (`GE2021/Coset/Bodies.lean` §3c).  So this is a
  BRANCH-LABEL agreement, not a state agreement; assembling the `2^cm` branches into the pipeline's
  superposition needs the density/channel rail and is NOT done here.

  §5 names the three residues §4 does not touch, each as a theorem where it is checkable: the
  pipeline's init has THREE factors against the program's FOUR stages; `dataWireRouteGateAtMul` has
  no program counterpart and is NOT the identity; and the two coset registers appear in OPPOSITE
  order on the two sides.

  ## NUMERICS

  `.recycle_design/validate_qft_widths.py` — 6 sections, 27 attributable negative controls, ALL
  FIRING.  It builds the (4,2) QFT correspondence as exact matrices (including its relocation to a
  nonzero base), enumerates the (Q)∧(W)∧(C) solution set (17384 tuples, minimum `bits = 750`),
  enumerates the coset windows at the shipped constants, and checks `routeTgtSrc` is a genuine
  non-identity permutation at four parameter points.

  ## REUSE (consumed, not restated)

  `EHPartialWindow.prefixW_widthsOf`; `StageComposition.stageU_is_the_two_block_read`;
  `MirrorConjugation.readStage_is_bitReversal_after_IQFT`;
  `ChannelIdentification.twoRegQFT_is_two_inverse_QFTs` /
  `flatControlBitReverse_is_the_joint_bit_reversal` / `qft_factor_widths_disagree_at_the_repo_witness`;
  `ReadIndexMap.shipped_split_index_tables` / `joint_and_perBlock_agree_nowhere_on_the_shipped_band`;
  `SemiClassicalTwoRegIQFT.map_qubits_comp_local`; `WireMap.fullDimM_eq` /
  `fitting_the_shipped_program_forces_a_large_setting` / `fit_forces_the_offset`;
  `MatchedProgramSetting.matchedS`; `CosetClass.mem_cosetWindow`;
  `ShippedLayoutBundle.cosetPrep_at_the_shipped_constants`; `EHMulInitPrep.routeTgtSrc` /
  `routeSrcTgt_routeTgtSrc` / `cosetWindowLSBState`; `EHMulFromZeroCapstone`'s init gate.

  ⚠ BUILD: this module is NOT yet reachable from `FormalRV/Shor/ProgramAdapters.lean`.  It must be
  added there (beside `…IdealQFT.ShippedLayoutBundle`, line 399) or it will never be compiled by
  CI — the exact hazard that left the FTQ VM's 46 files unbuilt.  That edit is deliberately not made
  here, because the aggregator is shared with other in-flight work.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable (27 ACCEPTS, 0 errors).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors

open FormalRV.Framework
open FormalRV.SQIRPort (map_qubits IQFT bit_reversal_swaps)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (map_qubits_comp_local)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)
open FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting (matchedS)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (routeTgtSrc routeSrcTgt routeSrcTgt_routeTgtSrc cosetWindowLSBState contigFunAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone (ehTwoBaseAtMulInitGateWithScratch)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget (fullDimM)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT (readStageU)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
  (stageU stageU_is_the_two_block_read)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation
  (readStage_is_bitReversal_after_IQFT)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
  (CosetPrepBranchValue CosetPrepPreparesCosetPoint)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances (cosetPrepRun)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle
  (cosetPrep_at_the_shipped_constants)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv (physEnvOf idealPhysEnvG)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap (progCosetWidth fullDimM_eq)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnvG)
open FormalRV.BQAlgo (decodeReg)

set_option autoImplicit false

/-! ## §1. ★★★★★★ G3 — THE BLOCK WIDTHS.  `matchedS` MAKES THE QFT FACTOR WELL-POSED.

`U_post`'s QFT half is asked at `a = prefixW wX nX` and `b = prefixW wY nY`, which at the canonical
GE2021 exponent schedule are `prefixW (widthsOf (ℓ+m) wEmax) (numWindows (ℓ+m) wEmax)` and
`prefixW (widthsOf ℓ wEmax) (numWindows ℓ wEmax)`.  `prefixW_widthsOf` collapses both, at every
`0 < wEmax`. -/

/-- **★★★★★ THE SCHEDULE COLLAPSES — at every window width.**  Consumed from
`EHPartialWindow.prefixW_widthsOf`; nothing re-derived.  This is the fact that makes the block
widths a property of `(ℓ, m)` alone and NOT of the windowing. -/
theorem qft_block_widths (S : EHWeldSetting) (wEmax : Nat) (hwE : 0 < wEmax) :
    prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m
    ∧ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ :=
  ⟨prefixW_widthsOf (S.ℓ + S.m) wEmax hwE, prefixW_widthsOf S.ℓ wEmax hwE⟩

/-- **★★★★★★ DELIVERABLE — AT `matchedS` THE TWO BLOCK WIDTHS ARE EXACTLY THE PROGRAM'S `4` AND
`2`.**

`StageComposition.stageU` pins the program's cell bases at `off+400` (block A, width `4`) and
`off+404` (block B, width `2`).  At `matchedS` (`ℓ = m = 2`) the pipeline asks for the same two
numbers, at every `0 < wEmax`.  ⇒ `QFTFactorMatches` is WELL-POSED here, which is exactly what
`ChannelIdentification.qft_factor_widths_disagree_at_the_repo_witness` denies at `witnessS`. -/
theorem matched_qft_block_widths (wEmax : Nat) (hwE : 0 < wEmax) :
    prefixW (widthsOf (matchedS.ℓ + matchedS.m) wEmax) (numWindows (matchedS.ℓ + matchedS.m) wEmax)
        = 4
    ∧ prefixW (widthsOf matchedS.ℓ wEmax) (numWindows matchedS.ℓ wEmax) = 2 := by
  obtain ⟨h1, h2⟩ := qft_block_widths matchedS wEmax hwE
  refine ⟨?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl

/-- ⚠★★★★★ **THE CONTRAST, ON THE REPO'S OWN WITNESS.**  Quoted from `ChannelIdentification`, then
put beside `matchedS`'s numbers so the two settings are compared in ONE statement. -/
theorem witnessS_misses_the_program_block_widths (wEmax : Nat) (hwE : 0 < wEmax) :
    prefixW (widthsOf (witnessS.ℓ + witnessS.m) wEmax) (numWindows (witnessS.ℓ + witnessS.m) wEmax)
        = 9
    ∧ prefixW (widthsOf witnessS.ℓ wEmax) (numWindows witnessS.ℓ wEmax) = 3
    ∧ (9 : Nat) ≠ 4 ∧ (3 : Nat) ≠ 2 := by
  obtain ⟨h1, h2⟩ := qft_block_widths witnessS wEmax hwE
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [h1]; rfl
  · rw [h2]; rfl

/-- **★★★★★ AND THE SETTING IS FORCED, NOT PROVER-CHOSEN.**  Under `EHWeldSetting`'s own field
constraints `1 ≤ ℓ` and `2 ≤ m`, `(a, b) = (4, 2)` has the UNIQUE solution `ℓ = m = 2`.  So `matchedS`
is not one convenient point among many — it is the whole matching column. -/
theorem qft_block_widths_force_ell_two_m_two (S : EHWeldSetting) (wEmax : Nat) (hwE : 0 < wEmax)
    (ha : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = 4)
    (hb : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = 2) :
    S.ℓ = 2 ∧ S.m = 2 := by
  obtain ⟨h1, h2⟩ := qft_block_widths S wEmax hwE
  rw [h1] at ha
  rw [h2] at hb
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.qft_block_widths
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.matched_qft_block_widths
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.witnessS_misses_the_program_block_widths
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.qft_block_widths_force_ell_two_m_two

/-! ## §2. ★★★★★★ G3 — BOTH SIDES REDUCED, AND THE RESIDUE IS **ONLY** THE BIT REVERSAL. -/

/-- **THE PROGRAM SIDE.**  `stageU` is (block-B read) · (block-A read), and each read is
`bit reversal · IQFT` on its own window (`MirrorConjugation.readStage_is_bitReversal_after_IQFT`,
unconditional once the window fits).

⚠ Both hypotheses are load-bearing: `uc_eval` is the ZERO matrix on an ill-typed leaf, so a version
without `hfit` would be `0 = 0` on the `dim ≤ off + 405` window. -/
theorem stageU_is_two_bitReversed_IQFTs (dim off : Nat) (hdim : 0 < dim)
    (hfit : off + 406 ≤ dim) :
    (uc_eval (stageU dim off) : Square dim)
      = (uc_eval (map_qubits (fun q => (off + 404) + q) (bit_reversal_swaps 2) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => (off + 404) + q) (IQFT 2 : BaseUCom 2) : BaseUCom dim))
        * (uc_eval (map_qubits (fun q => (off + 400) + q) (bit_reversal_swaps 4) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => (off + 400) + q)
              (IQFT 4 : BaseUCom 4) : BaseUCom dim)) := by
  rw [stageU_is_the_two_block_read dim off hdim]
  show (uc_eval (readStageU dim (off + 404) 2) : Square dim)
      * uc_eval (readStageU dim (off + 400) 4) = _
  rw [readStage_is_bitReversal_after_IQFT (dim := dim) (off + 400) 4 (by omega) (by omega),
    readStage_is_bitReversal_after_IQFT (dim := dim) (off + 404) 2 (by omega) (by omega)]

/-- **THE PIPELINE SIDE**, at arbitrary block widths and relocated to an arbitrary base `gb`.
`flatControlBitReverse a b t` is one JOINT `bit_reversal_swaps (a+b)`
(`ChannelIdentification.flatControlBitReverse_is_the_joint_bit_reversal`) and `liftedTwoRegQFT a b t`
is `IQFT a` on the low block then `IQFT b` on the high one
(`ChannelIdentification.twoRegQFT_is_two_inverse_QFTs`).  Both are `rfl`-level facts about the
AUDIT column's objects; the only work here is pushing the relocation `map_qubits (gb + ·)` through
them, which is `map_qubits_comp_local`.

⚠ No fit hypothesis: this is a pure `map_qubits` computation and holds at every `dim`, including the
degenerate ones where both sides are the zero matrix. -/
theorem pipeline_qft_half_relocated (dim gb a b t : Nat) :
    (uc_eval (map_qubits (fun q => gb + q)
        (UCom.seq (flatControlBitReverse a b t)
          (liftedTwoRegQFT a b t)) : BaseUCom dim) : Square dim)
      = uc_eval (map_qubits (fun q => gb + (a + q)) (IQFT b : BaseUCom b) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q) (IQFT a : BaseUCom a) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q)
            (bit_reversal_swaps (a + b) : BaseUCom (a + b)) : BaseUCom dim) := by
  show (uc_eval (UCom.seq
      (map_qubits (fun q => gb + q) (flatControlBitReverse a b t) : BaseUCom dim)
      (map_qubits (fun q => gb + q) (liftedTwoRegQFT a b t) : BaseUCom dim)) : Square dim) = _
  rw [uc_eval_seq]
  have hbr : (map_qubits (fun q => gb + q) (flatControlBitReverse a b t) : BaseUCom dim)
      = map_qubits (fun q => gb + q) (bit_reversal_swaps (a + b) : BaseUCom (a + b)) := by
    show (map_qubits (fun q => gb + q)
        (map_qubits (fun q => q)
          (bit_reversal_swaps (a + b) : BaseUCom (a + b)) : BaseUCom ((a + b) + t))
        : BaseUCom dim) = _
    rw [map_qubits_comp_local (fun q => gb + q) (fun q => q)
      (bit_reversal_swaps (a + b) : BaseUCom (a + b))]
  have hq : (map_qubits (fun q => gb + q) (liftedTwoRegQFT a b t) : BaseUCom dim)
      = UCom.seq (map_qubits (fun q => gb + q) (IQFT a : BaseUCom a) : BaseUCom dim)
          (map_qubits (fun q => gb + (a + q)) (IQFT b : BaseUCom b) : BaseUCom dim) := by
    show (map_qubits (fun q => gb + q)
        (map_qubits (fun q => q) (twoRegQFT a b) : BaseUCom ((a + b) + t)) : BaseUCom dim) = _
    rw [map_qubits_comp_local (fun q => gb + q) (fun q => q) (twoRegQFT a b)]
    show (map_qubits (fun q => gb + q) (UCom.seq
        (map_qubits (fun q => q) (IQFT a : BaseUCom a) : BaseUCom (a + b))
        (map_qubits (fun q => a + q) (IQFT b : BaseUCom b) : BaseUCom (a + b)))
        : BaseUCom dim) = _
    show UCom.seq
        (map_qubits (fun q => gb + q)
          (map_qubits (fun q => q) (IQFT a : BaseUCom a) : BaseUCom (a + b)) : BaseUCom dim)
        (map_qubits (fun q => gb + q)
          (map_qubits (fun q => a + q) (IQFT b : BaseUCom b) : BaseUCom (a + b))
            : BaseUCom dim) = _
    rw [map_qubits_comp_local (fun q => gb + q) (fun q => q) (IQFT a : BaseUCom a),
      map_qubits_comp_local (fun q => gb + q) (fun q => a + q) (IQFT b : BaseUCom b)]
  rw [hbr, hq, uc_eval_seq]

/-- **THE FACTOR-(3) OBLIGATION AT THE MATCHED WIDTHS, NAMED.**  `ChannelIdentification`'s
`QFTFactorMatches` specialised to `a = 4`, `b = 2` — the widths §1 proves are the program's — and
relocated to the program's OWN block base `off + 400`.

⚠ This differs from `ChannelIdentification.QFTFactorMatches` in TWO ways, both deliberate: the block
widths are the matched ones, and the pipeline half is transported to the program's base instead of
being compared at wire `0`.  Without the relocation the statement would be false for a reason that
has nothing to do with the QFT (the two objects would sit on disjoint wire windows). -/
def MatchedQFTFactorMatches (dim off t : Nat) : Prop :=
  (uc_eval (stageU dim off) : Square dim)
    = uc_eval (map_qubits (fun q => (off + 400) + q)
        (UCom.seq (flatControlBitReverse 4 2 t) (liftedTwoRegQFT 4 2 t)) : BaseUCom dim)

/-- ★★★★★★ **DELIVERABLE — AT THE MATCHED WIDTHS THE RESIDUE IS *ONLY* THE BIT REVERSAL.**

Both sides are rewritten by §2's two reductions, and the two `IQFT` factors that appear are
LITERALLY THE SAME TERMS at the SAME base wires (`IQFT 4` at `off+400`, `IQFT 2` at `off+404`).

⚠ STATED EXACTLY: the surviving equation is not "reversals only" — the two `IQFT`s still occur on
both sides.  What it IS: an equation in which the ONLY asymmetry is the PLACEMENT of bit reversals
around two identical factors — `BR₂ · IQFT₂ · BR₄ · IQFT₄` against `IQFT₂ · IQFT₄ · BR₆`.

⇒ G3 is no longer "a parameter mismatch".  At `matchedS` it is a REVERSAL-CONVENTION obligation, with
no angle, no amplitude and no analysis in it.  `ReadIndexMap.shipped_split_index_tables` and
`joint_and_perBlock_agree_nowhere_on_the_shipped_band` already prove the two conventions disagree at
EVERY wire of the `(4,2)` band, so the obligation is not satisfied by taking the reversals to be
equal — the measured form is the TWO-SIDED `prog = BR_perblock · pipe · BR_joint`
(`.recycle_design/validate_qft_widths.py` §B, and no one-sided correction exists).

⚠ This is an IFF, not a proof of either side. -/
theorem matched_qft_residue_is_only_the_bit_reversals (dim off t : Nat) (hdim : 0 < dim)
    (hfit : off + 406 ≤ dim) :
    MatchedQFTFactorMatches dim off t ↔
      (uc_eval (map_qubits (fun q => (off + 404) + q) (bit_reversal_swaps 2) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => (off + 404) + q) (IQFT 2 : BaseUCom 2) : BaseUCom dim))
        * (uc_eval (map_qubits (fun q => (off + 400) + q) (bit_reversal_swaps 4) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => (off + 400) + q) (IQFT 4 : BaseUCom 4) : BaseUCom dim))
      = uc_eval (map_qubits (fun q => (off + 404) + q) (IQFT 2 : BaseUCom 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => (off + 400) + q) (IQFT 4 : BaseUCom 4) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => (off + 400) + q)
            (bit_reversal_swaps (4 + 2) : BaseUCom (4 + 2)) : BaseUCom dim) := by
  have hshift : (fun q => (off + 400) + (4 + q)) = (fun q => (off + 404) + q) := by
    funext q; omega
  unfold MatchedQFTFactorMatches
  rw [stageU_is_two_bitReversed_IQFTs dim off hdim hfit,
    pipeline_qft_half_relocated dim (off + 400) 4 2 t, hshift]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.stageU_is_two_bitReversed_IQFTs
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.pipeline_qft_half_relocated
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.matched_qft_residue_is_only_the_bit_reversals

/-! ## §3. ★★★★★★ G3's CRUX — CAN ONE SETTING MATCH THE WIDTHS **AND** FIT THE WIRE MAP?

`WireMap` proved the fit is unsatisfiable at `matchedS` and the QFT widths disagree at `witnessS`.
The tension is real but it is NOT an impossibility: `EHWeldSetting.h_bits` is `N ≤ 2^bits`, so `bits`
is free above `log₂ N`, and `params.ht` pins it to a WIRE COUNT.  §3 exhibits the point. -/

/-- ⚠★★★★★ **`params.ht` PINS `S.bits` TO A WIRE COUNT, NOT TO `log₂ N`.**  Three different
quantities, exhibited at the audit's own `matchedS` column `(wEmax, wMmax, cm, rest) = (2,3,17,0)`:
the setting's `bits` is `63`, the modular register `cm + rest` is `17`, and `N = 55` needs `6`.

⇒ inflating `bits` does not contradict anything `EHWeldSetting` says about `N`; it changes the
LAYOUT the seam is asked at.  This is the fact §3's witness rests on, and it is why the witness is
legal formally and unfaithful to GE2021 (which takes `bits ≈ log₂ N`). -/
theorem ht_pins_bits_to_a_wire_count_not_to_log_N :
    eBaseDefaultVMul 2 3 (17 + 0) = matchedS.bits
    ∧ matchedS.bits = 63 ∧ (17 + 0 : Nat) = 17 ∧ matchedS.N ≤ 2 ^ 6
    ∧ matchedS.bits ≠ 17 ∧ matchedS.bits ≠ 6 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show (55 : Nat) ≤ 2 ^ 6; norm_num
  · show (63 : Nat) ≠ 17; norm_num
  · show (63 : Nat) ≠ 6; norm_num

/-- **THE BRIDGE SETTING** — `matchedS` with `bits` raised from `63` to `750`.  Every other field is
`matchedS`'s, so `ℓ = m = 2`, `N = 55 = 5·11`, `g = 2` of order `20`, `d = 1`.

⚠ NOT PAPER-FAITHFUL.  `N = 55` needs six bits, not `750`.  What is being exhibited is that the
FORMAL constraints admit the point, i.e. that the G1/G3 tension is not an impossibility theorem —
and nothing more. -/
def bridgeS : EHWeldSetting :=
  { matchedS with
    bits := 750
    h_bits := le_trans (show matchedS.N ≤ 2 ^ 6 from by show (55 : Nat) ≤ 2 ^ 6; norm_num)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)) }

/-- The bridge setting's exponent column is `matchedS`'s. -/
theorem bridgeS_column : bridgeS.ℓ = 2 ∧ bridgeS.m = 2 ∧ bridgeS.N = 55 ∧ bridgeS.bits = 750 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **(Q) — THE QFT BLOCK WIDTHS STILL MATCH.**  `bridgeS` shares `matchedS`'s `(ℓ, m)`, so §1
transfers verbatim. -/
theorem bridgeS_matches_the_program_block_widths (wEmax : Nat) (hwE : 0 < wEmax) :
    prefixW (widthsOf (bridgeS.ℓ + bridgeS.m) wEmax) (numWindows (bridgeS.ℓ + bridgeS.m) wEmax) = 4
    ∧ prefixW (widthsOf bridgeS.ℓ wEmax) (numWindows bridgeS.ℓ wEmax) = 2 := by
  obtain ⟨h1, h2⟩ := qft_block_widths bridgeS wEmax hwE
  refine ⟨?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl

/-- ★★★★★★ **THE SIDE-CONDITION BUNDLE IS INHABITED AT `bridgeS`.**
`EHMulConcreteSideConditions bridgeS 1 1 25 223 28 2` — `wEmax = wMmax = 1`, `cm = 25`,
`rest = 223` (so `cm + rest = 248`), `ginv = 28` (`2·28 ≡ 1 mod 55`), `y_inv_inv = 2`
(`28·2 ≡ 1 mod 55`).

`ht` is the load-bearing field: `eBaseDefaultVMul 1 1 248 = 2 + 4 + 3·248 = 750 = bridgeS.bits`.

⚠ This is the FULL bundle, not the `ht` field alone — contrast
`WireMap.params_ht_is_satisfiable_at_both_settings`, which is explicitly scoped to `ht`.

⚠ `cm = 25` (rather than the smaller `cm` that `ht` also admits, since only `cm + rest` is pinned)
is chosen so that the bundle is USEFUL and not merely inhabited: the audit's own headline
`EHMulConcreteCapstone.ehMul_from_zero_prepScratch_success_concrete` consumes exactly
`params` + `EHNoWrap S`, and its error term `2(nY+nX)·√(4·2·mulNumWin(248,1)/2^cm)` is `1.48` at
`cm = 17` (vacuous, the bound would be negative) but `0.0923 < 1/8` at `cm = 25`.  ⚠ THAT BOUND IS
NOT CLAIMED HERE — the real-arithmetic estimate is not proved in this file; the numbers are
measured (`validate_qft_widths.py`'s companion computation) and recorded so the follow-up is
obvious. -/
theorem bridgeS_sideConditions : EHMulConcreteSideConditions bridgeS 1 1 25 223 28 2 := by
  have hbig : (1845507400 : Nat) ≤ 2 ^ 248 :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 31 ≤ 248 by norm_num))
  refine
    { hwEmax := by norm_num
      hwMmax := by norm_num
      hcm := by norm_num
      hgg := ?_
      hyi := ?_
      hbudget := ?_
      hfit0 := ?_
      hfitAll := ?_
      hfitT := ?_
      ht := ?_ }
  · show (2 * 28) % 55 = 1; norm_num
  · show (28 * 2) % 55 = 1; norm_num
  · show (55 : Nat) + (2 ^ 25 - 1) * 55 + mulNumWin (25 + 223) 1 * 55 ≤ 2 ^ (25 + 223)
    have hw : mulNumWin (25 + 223) 1 = 248 := by
      show FormalRV.Audit.GidneyEkera2021.EHPartialWindow.numWindows 248 1 = 248
      norm_num [FormalRV.Audit.GidneyEkera2021.EHPartialWindow.numWindows]
    rw [hw]
    have h1 : (55 : Nat) + (2 ^ 25 - 1) * 55 + 248 * 55 = 1845507400 := by norm_num
    rw [h1]
    exact hbig
  · show (2 ^ 25 - 1) * 55 < 2 ^ (25 + 223)
    have h1 : (2 ^ 25 - 1) * 55 = 1845493705 := by norm_num
    rw [h1]
    omega
  · intro r
    show (r : Nat) + (2 ^ 25 - 1) * 55 < 2 ^ (25 + 223)
    have hr : (r : Nat) < 55 := r.isLt
    have h2 : (2 ^ 25 - 1) * 55 = 1845493705 := by norm_num
    omega
  · intro r hr
    have hr' : r < 55 := hr
    show r + (2 ^ 25 - 1) * 55 < 2 ^ eBaseDefaultVMul 1 1 (25 + 223)
    have h2 : (2 ^ 25 - 1) * 55 = 1845493705 := by norm_num
    have he : eBaseDefaultVMul 1 1 (25 + 223) = 750 := by
      show 1 + 2 * (1 + 1) + (2 * (25 + 223) + 1) + (25 + 223) = 750
      norm_num
    have hbig2 : (1845507400 : Nat) ≤ 2 ^ 750 :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 31 ≤ 750 by norm_num))
    rw [he]
    omega
  · show eBaseDefaultVMul 1 1 (25 + 223) = 750
    show 1 + 2 * (1 + 1) + (2 * (25 + 223) + 1) + (25 + 223) = 750
    norm_num

/-- **(W) — THE WIRE-MAP FIT HOLDS, AT THE FORCED OFFSET `off = 350`.**
`WireMap.fit_forces_the_offset` says `off = S.bits − base`; at `bridgeS` and the shipped
environment's exponent base `400` that is `750 − 400 = 350`.  Here the fit is EXHIBITED, so
`ChannelIdentification.shipped_hadamard_stage_is_the_exponent_placement_factor` becomes applicable
at `bridgeS` exactly as `WireMap` §4 made it applicable at `witnessS`. -/
theorem bridgeS_fits_the_wire_map :
    350 + physEnvOf idealEnvG "expWire" = eBaseDefaultVMul 1 1 (25 + 223)
    ∧ eBaseDefaultVMul 1 1 (25 + 223) = bridgeS.bits := by
  have he : eBaseDefaultVMul 1 1 (25 + 223) = 750 := by
    show 1 + 2 * (1 + 1) + (2 * (25 + 223) + 1) + (25 + 223) = 750
    norm_num
  refine ⟨?_, ?_⟩
  · show 350 + 400 = eBaseDefaultVMul 1 1 (25 + 223)
    rw [he]
  · rw [he]; rfl

/-- **(C) — AND THE PROGRAM'S CONTROL WIRE NOW FITS INSIDE `fullDimM`.**
`fullDimM bridgeS 1 1 25 223 = 750 + 6 + 496 = 1252`, and the program's top wire at offset `350` is
`350 + 900 = 1250`, so `350 + (900 + 1) = 1251 ≤ 1252`.

⇒ this is the exact negation of `WireMap.program_control_wire_escapes_fullDimM_at_witnessS`, at a
setting where the QFT block widths ALSO match.  ⚠ It says the program's control wire is inside the
pipeline's width; it says nothing about any channel. -/
theorem bridgeS_contains_the_program_control_wire :
    fullDimM bridgeS 1 1 25 223 = 1252
    ∧ 350 + (physEnvOf idealEnvG "ctrl" + 1) ≤ fullDimM bridgeS 1 1 25 223 := by
  have hf : fullDimM bridgeS 1 1 25 223 = 1252 := by
    rw [fullDimM_eq bridgeS 1 1 25 223 (by norm_num)]
    show 1 + 2 * (1 + 1) + (2 * (25 + 223) + 1) + (25 + 223) + (2 + (2 + 2)) + 2 * (25 + 223)
        = 1252
    norm_num
  refine ⟨hf, ?_⟩
  show 350 + (900 + 1) ≤ fullDimM bridgeS 1 1 25 223
  rw [hf]
  norm_num

/-- **AND THE ANALYTIC FIELD SURVIVES.**  `EHNoWrap` depends only on `(ℓ, m, d, r)`, all of which
`bridgeS` inherits from `matchedS`, so `MatchedProgramSetting.ehNoWrap_matchedS`'s arithmetic
(`2^4 + 2^2·1 = 20 ≤ 20`) transfers. -/
theorem bridgeS_noWrap : EHNoWrap bridgeS := by
  show (2 : Nat) ^ (2 + 2) + 2 ^ 2 * 1 ≤ 20
  norm_num

/-- ★★★★★★ **THE CRUX, ANSWERED IN ONE STATEMENT.**  A SINGLE setting satisfies all four:
the QFT block widths match the program's `4` and `2`; the concrete side-condition bundle is
inhabited; the wire-map fit holds; and the program's control wire is contained.

⚠⚠ WHAT THIS IS NOT.  It is not a seam, not a channel identity, and not a claim about
`ProgramMarginalMatchesMeasuredOracle`.  The five structural mismatches of `ChannelIdentification`
§6 are untouched, the reversal residue of §2 above is untouched, and `bridgeS` is not paper-faithful
(`bits = 750` for `N = 55`).  Its content is exactly: **the three arithmetic obstructions G1 and G3
found are jointly clearable, so the G1/G3 tension is not an impossibility.** -/
theorem one_setting_can_do_both :
    (∀ wEmax : Nat, 0 < wEmax →
      prefixW (widthsOf (bridgeS.ℓ + bridgeS.m) wEmax) (numWindows (bridgeS.ℓ + bridgeS.m) wEmax)
          = 4
      ∧ prefixW (widthsOf bridgeS.ℓ wEmax) (numWindows bridgeS.ℓ wEmax) = 2)
    ∧ EHMulConcreteSideConditions bridgeS 1 1 25 223 28 2
    ∧ 350 + physEnvOf idealEnvG "expWire" = eBaseDefaultVMul 1 1 (25 + 223)
    ∧ 350 + (physEnvOf idealEnvG "ctrl" + 1) ≤ fullDimM bridgeS 1 1 25 223
    ∧ EHNoWrap bridgeS :=
  ⟨bridgeS_matches_the_program_block_widths, bridgeS_sideConditions,
   bridgeS_fits_the_wire_map.1, bridgeS_contains_the_program_control_wire.2, bridgeS_noWrap⟩

/-- ⚠★★★★★ **THE `matchedS` REFUTATIONS ARE ATTRIBUTABLE TO ITS `bits`, AND TO NOTHING ELSE.**
`bridgeS` and `matchedS` agree on every field but `bits`, and `WireMap`'s two `matchedS` refutations
both turn on `63 < 400`.  So the obstruction G1 reported is a fact about the NUMERAL `63`, not about
the matching exponent column `ℓ = m = 2`. -/
theorem the_matchedS_obstruction_is_the_numeral_63 :
    matchedS.ℓ = bridgeS.ℓ ∧ matchedS.m = bridgeS.m ∧ matchedS.N = bridgeS.N
    ∧ matchedS.bits ≠ bridgeS.bits
    ∧ matchedS.bits < physEnvOf idealEnvG "expWire"
    ∧ physEnvOf idealEnvG "expWire" ≤ bridgeS.bits := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show (63 : Nat) ≠ 750; norm_num
  · show (63 : Nat) < 400; norm_num
  · show (400 : Nat) ≤ 750; norm_num

/-- ⚠★★★★★ **`WireMap`'s FLOOR IS A RELAXATION — `749` CLEARS IT AND IS STILL INFEASIBLE.**

`fitting_the_shipped_program_forces_a_large_setting` gives the NECESSARY condition
`1515 ≤ 2·bits + 3(2ℓ+m)`, i.e. `bits ≥ 749` at this column.  It is not sufficient: at `bits = 749`,
`ht` forces `3(cm+rest) = 747 − 2(wEmax+wMmax) ≤ 743`, hence `cm+rest ≤ 247`, while containment
needs `350 + 901 ≤ 749 + 6 + 2(cm+rest)`, hence `cm+rest ≥ 248` (the offset is `749 − 400 = 349`,
so the requirement is `1250 ≤ 755 + 2(cm+rest)`).  Contradiction.

⇒ `749` must NOT be quoted as achievable.  The minimum at this column is `750`, which `bridgeS`
attains.  (Measured independently: `validate_qft_widths.py` §C, 17384 solutions, none below `750`.) -/
theorem bridge_floor_is_a_relaxation (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (S : EHWeldSetting) (hb : S.bits = 749) (hl : S.ℓ = 2) (hm : S.m = 2)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    ¬ ((749 - 400) + (physEnvOf idealEnvG "ctrl" + 1) ≤ fullDimM S wEmax wMmax cm rest)
    ∧ 1515 ≤ 2 * S.bits + 3 * (S.ℓ + (S.ℓ + S.m)) := by
  have ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = 749 := by rw [params.ht, hb]
  have ht2 : 1 + 2 * (wEmax + wMmax) + (2 * (cm + rest) + 1) + (cm + rest) = 749 := ht
  have h1 := params.hwEmax
  have h2 := params.hwMmax
  have hfd := fullDimM_eq S wEmax wMmax cm rest h1
  rw [ht, hl, hm] at hfd
  have hc : physEnvOf idealEnvG "ctrl" = 900 := rfl
  refine ⟨?_, ?_⟩
  · rw [hc, hfd]; omega
  · rw [hb, hl, hm]; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.ht_pins_bits_to_a_wire_count_not_to_log_N
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridgeS_column
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridgeS_matches_the_program_block_widths
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridgeS_sideConditions
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridgeS_fits_the_wire_map
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridgeS_contains_the_program_control_wire
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridgeS_noWrap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.one_setting_can_do_both
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.the_matchedS_obstruction_is_the_numeral_63
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.bridge_floor_is_a_relaxation

/-! ## §4. ★★★★★★ G4 — THE INIT FACTOR: THE COSET PREPS **ARE** THE PIPELINE'S COSET WINDOW.

`measuredUnaryPipeline`'s first factor is `Com.embedU (ehTwoBaseAtMulInitGateWithScratch …)`, whose
first stage `dataScratchPrepRecast` builds `contigTwoCosetUniformStateAtMul`, which
`EHMulInitPrep.contigTwoCosetUniformStateAtMul_split_factor` factors into two
`cosetWindowLSBState bits N cm k` blocks (residues `0` and `1`) plus a control `|1⟩`.  Each such
block sums `f_to_vec bits (fun i => v.testBit i)` over `v ∈ cosetWindow (2^bits) N cm k`.

The program's counterpart is the two `cosetPrepFromZero` stages, whose discharged spec
(`GadgetSpecs.CosetPrepBranchValue`) puts `(k + j·N) % 2^bits` in the register on branch `j`.
§4 proves these enumerate the SAME set of basis labels. -/

/-- **THE BRANCH MAP LANDS IN THE WINDOW.**  Under no wrap, `(k + j·N) % 2^bits = k + j·N` and that
is exactly a `cosetWindow` representative.  `hnw` is load-bearing: at `bits = 5`, `N = 15`, `cm = 2`,
`k = 1` the branch `j = 3` gives `46 % 32 = 14`, which is NOT in the window (measured,
`validate_qft_widths.py` D.NC1). -/
theorem cosetPrep_branch_is_a_window_point (bits N cm k j : Nat) (hN : 0 < N)
    (hj : j < 2 ^ cm) (hnw : k + (2 ^ cm - 1) * N < 2 ^ bits) :
    ∃ v : Fin (2 ^ bits), v ∈ cosetWindow (2 ^ bits) N cm k
      ∧ (v : Nat) = (k + j * N) % 2 ^ bits := by
  have hjle : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul_right N (by omega)
  have hlt : k + j * N < 2 ^ bits := by omega
  refine ⟨⟨k + j * N, hlt⟩, ?_, ?_⟩
  · rw [mem_cosetWindow (2 ^ bits) N cm k hN]
    exact ⟨j, hj, rfl⟩
  · show k + j * N = (k + j * N) % 2 ^ bits
    rw [Nat.mod_eq_of_lt hlt]

/-- **…AND EVERY WINDOW POINT IS A BRANCH.**  The converse needs NO no-wrap hypothesis: membership
in `cosetWindow (2^bits) N cm k` already carries `v < 2^bits`. -/
theorem every_window_point_is_a_cosetPrep_branch (bits N cm k : Nat) (hN : 0 < N)
    (v : Fin (2 ^ bits)) (hv : v ∈ cosetWindow (2 ^ bits) N cm k) :
    ∃ j, j < 2 ^ cm ∧ (v : Nat) = (k + j * N) % 2 ^ bits := by
  obtain ⟨j, hj, hvj⟩ := (mem_cosetWindow (2 ^ bits) N cm k hN v).mp hv
  refine ⟨j, hj, ?_⟩
  have hlt : k + j * N < 2 ^ bits := by rw [← hvj]; exact v.isLt
  rw [Nat.mod_eq_of_lt hlt, ← hvj]

/-- **…AND THE BRANCH MAP IS INJECTIVE**, so the `2^cm` program branches enumerate the window
exactly once each.  `0 < N` is load-bearing: at `N = 0` all branches collapse onto `k` (measured,
`validate_qft_widths.py` D.NC3). -/
theorem cosetPrep_branch_map_injective (bits N cm k j j' : Nat) (hN : 0 < N)
    (hj : j < 2 ^ cm) (hj' : j' < 2 ^ cm) (hnw : k + (2 ^ cm - 1) * N < 2 ^ bits)
    (h : (k + j * N) % 2 ^ bits = (k + j' * N) % 2 ^ bits) : j = j' := by
  have hjle : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul_right N (by omega)
  have hjle' : j' * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul_right N (by omega)
  rw [Nat.mod_eq_of_lt (show k + j * N < 2 ^ bits by omega),
    Nat.mod_eq_of_lt (show k + j' * N < 2 ^ bits by omega)] at h
  have hmul : j * N = j' * N := by omega
  exact Nat.eq_of_mul_eq_mul_right hN hmul

/-- ★★★★★★ **DELIVERABLE — THE PROGRAM'S REGISTER HOLDS A `cosetWindowLSBState` SUMMAND LABEL,
BIT FOR BIT.**

If branch `j` of a coset prep satisfies `GadgetSpecs.CosetPrepBranchValue` — the spec
`ShippedLayoutBundle` discharges on the shipped gadget — then there is a genuine element `v` of the
pipeline's `cosetWindow (2^bits) N cm k` whose LSB bit pattern is exactly what the program left on
wires `regBase … regBase+bits−1`.  `cosetWindowLSBState`'s summand for that `v` is
`f_to_vec bits (fun i => v.testBit i)`, i.e. this bit pattern.

⚠ THE RAIL, AND IT IS THE WHOLE RESIDUE.  `Circ.applyNat` sends `.H` to the identity and the
`hadamards` layer sits INSIDE `cosetPrepFromZero`, so this is a statement about ONE branch's basis
label.  It does NOT say the program prepares the superposition `cosetWindowLSBState`; that needs the
density/channel rail and is not attempted here. -/
theorem cosetPrepBranchValue_is_a_window_summand_label
    (bits N cm k regBase j : Nat) (g : Nat → Bool) (hN : 0 < N) (hj : j < 2 ^ cm)
    (hnw : k + (2 ^ cm - 1) * N < 2 ^ bits)
    (hbv : CosetPrepBranchValue bits N k regBase j g) :
    ∃ v : Fin (2 ^ bits), v ∈ cosetWindow (2 ^ bits) N cm k
      ∧ ∀ i, i < bits → g (regBase + i) = (v : Nat).testBit i := by
  obtain ⟨v, hmem, hval⟩ := cosetPrep_branch_is_a_window_point bits N cm k j hN hj hnw
  refine ⟨v, hmem, ?_⟩
  intro i hi
  rw [hbv i hi, hval]

/-- **THE SHIPPED CONSTANTS CLEAR THE NO-WRAP CONDITION.**  `bits = 6`, `N = 15`, `cm = 2`, and the
two shipped residues `k = 1` (at `pBase`) and `k = 0` (at `wBase`):
`1 + 3·15 = 46 < 64` and `0 + 3·15 = 45 < 64`. -/
theorem shipped_coset_constants_have_no_wrap :
    1 + (2 ^ 2 - 1) * 15 < 2 ^ 6 ∧ 0 + (2 ^ 2 - 1) * 15 < 2 ^ 6 := by
  refine ⟨by norm_num, by norm_num⟩

/-- ★★★★★★ **AT THE SHIPPED CONSTANTS, ON THE SHIPPED GADGET.**  Chaining
`ShippedLayoutBundle.cosetPrep_at_the_shipped_constants` (the discharged spec on the compiled
`cosetPrepFromZero`) into the bridge above: from a clean workspace and branch `j`, BOTH shipped coset
preps leave their register holding the bit pattern of a genuine element of the pipeline's coset
window.

This is the first statement in the repo that connects the program's coset preps to the AUDIT
column's `dataScratchPrepRecast` sub-factor at all.

⚠ Same rail caveat as above, plus one on `hj`.  `decodeReg (fun i => 0 + i) 6 f` ranges over
`[0, 64)`, so `j < 2^cm = 4` is a genuine restriction and not decoration: outside it the coset point
wraps and the conclusion is false.  It is exactly the branch set the `cm = 2` Hadamard layer
creates, and it is inhabited — `ShippedLayoutBundle.cosetPrep_at_the_shipped_constants_moves_the_register`
exhibits `j = 0` from the all-zero input. -/
theorem shipped_cosetPreps_hold_window_points (j : Nat) (hj : j < 2 ^ 2) (f : Nat → Bool)
    (hacc0 : ∀ i, i < 6 → f (320 + i) = false)
    (hclean : ∀ i, i < 6 → f (340 + i) = false)
    (hcarry : f (340 + 6) = false) :
    (decodeReg (fun i => 0 + i) 6 f = j →
      ∃ v : Fin (2 ^ 6), v ∈ cosetWindow (2 ^ 6) 15 2 1
        ∧ ∀ i, i < 6 →
          cosetPrepRun 6 2 15 47 1 0 320 340 f (0 + i) = (v : Nat).testBit i)
    ∧ (decodeReg (fun i => 20 + i) 6 f = j →
      ∃ v : Fin (2 ^ 6), v ∈ cosetWindow (2 ^ 6) 15 2 0
        ∧ ∀ i, i < 6 →
          cosetPrepRun 6 2 15 47 0 20 320 340 f (20 + i) = (v : Nat).testBit i) := by
  obtain ⟨hp, hw⟩ := cosetPrep_at_the_shipped_constants j f hacc0 hclean hcarry
  refine ⟨fun hjv => ?_, fun hjv => ?_⟩
  · exact cosetPrepBranchValue_is_a_window_summand_label 6 15 2 1 0 j _
      (by norm_num) hj (by norm_num) (hp hjv).1
  · exact cosetPrepBranchValue_is_a_window_summand_label 6 15 2 0 20 j _
      (by norm_num) hj (by norm_num) (hw hjv).1

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.cosetPrep_branch_is_a_window_point
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.every_window_point_is_a_cosetPrep_branch
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.cosetPrep_branch_map_injective
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.cosetPrepBranchValue_is_a_window_summand_label
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.shipped_coset_constants_have_no_wrap
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.shipped_cosetPreps_hold_window_points

/-! ## §5. ⚠★★★★★ G4 — THE THREE RESIDUES §4 DOES **NOT** TOUCH, each as a theorem. -/

/-- **RESIDUE 1 — THE ARITY.**  The pipeline's init gate is THREE `UCom.seq` factors; the program's
init block is FOUR stages (two coset preps, `hadamards`, `X ctrl`).  `rfl`-anchored on the audit
object, so it cannot drift.

⚠ STATED EXACTLY: this is `rfl` against the DEFINITION of
`EHMulFromZeroCapstone.ehTwoBaseAtMulInitGateWithScratch`, so its content does not depend on the
five side hypotheses being satisfiable — they are carried only because the definition takes them.
The `4` on the program side is `ChannelIdentification` §1's grouping, quoted not re-proved. -/
theorem pipeline_init_is_three_factors (wEmax wMmax cm rest N restDim : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N)
    (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hs : FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    ∃ s1 s2 s3 : BaseUCom
        ((eBaseDefaultVMul wEmax wMmax (cm + rest)
            + (prefixW wY nY + prefixW wX nX)) + 2 * (cm + rest)),
      ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest N restDim wY wX nX nY
          hbits hN h1N hbudget hs
        = UCom.seq s1 (UCom.seq s2 s3) :=
  ⟨_, _, _, rfl⟩

/-- **RESIDUE 2 — THE UNMATCHED PIPELINE FACTOR IS NOT THE IDENTITY.**  Stage 2 of the pipeline's
init is the data-band swap network `dataWireRouteGateAtMul`, whose wire map is
`EHMulInitPrep.routeTgtSrc`.  The program has NO such stage.  At `(wEmax, wMmax, bits) = (1,1,6)` the
routing moves wire `1` to wire `13`, so the missing factor is a real permutation, not a free one.

(Measured at four parameter points, `validate_qft_widths.py` §E: it moves `dim − 1` of `dim` wires
each time.) -/
theorem dataWireRoute_is_not_the_identity :
    routeTgtSrc (1 + 1) 6 1 = 13 ∧ (13 : Nat) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  show (if (1 : Nat) = 0 then 0
        else if 1 + 2 * (1 + 1) < 1 ∧ 1 ≤ 1 + 2 * (1 + 1) + 2 * 6
            ∧ (1 - (1 + 2 * (1 + 1))) % 2 = 1 then
          1 + (1 - (1 + 2 * (1 + 1)) - 1) / 2
        else if 1 + 2 * (1 + 1) + 2 * 6 + 1 ≤ 1 then 1 + 6 + (1 - (1 + 2 * (1 + 1) + 2 * 6 + 1))
        else if 1 ≤ 1 + 2 * (1 + 1) then 2 * 6 + 1
        else 2 * 6 + 1 + 2 * (1 + 1) + (1 - (1 + 2 * (1 + 1))) / 2) = 13
  norm_num

/-- ⚠ **THE ATTRIBUTION CONTROL FOR RESIDUE 2, AND IT IS INERT WHERE IT SHOULD BE.**  At `bits = 0`
there is no data band and the routing IS the identity on the whole `eBaseDefaultVMul 1 1 0 = 6` wire
window.  ⇒ the previous theorem is attributable to a nonempty data band, not to `routeTgtSrc` being
oddly defined. -/
theorem dataWireRoute_is_identity_at_zero_bits :
    ∀ p, p < eBaseDefaultVMul 1 1 0 → routeTgtSrc (1 + 1) 0 p = p := by
  intro p hp
  have hp' : p < 6 := by
    have : eBaseDefaultVMul 1 1 0 = 6 := by
      show 1 + 2 * (1 + 1) + (2 * 0 + 1) + 0 = 6
      norm_num
    omega
  interval_cases p <;> rfl

/-- **RESIDUE 3 — THE TWO COSET REGISTERS APPEAR IN OPPOSITE ORDER.**  The pipeline's
`contigFunAtMul bits va vy` puts the residue-`0` block (`va`, the accumulator) at `[1, 1+bits)` and
the residue-`1` block (`vy`, the multiplicand) at `[1+bits, 1+2·bits)` — residue `0` BELOW residue
`1`.  The shipped program puts `k = 1` at `pBase = 0` and `k = 0` at `wBase = 20` — residue `1`
BELOW residue `0`, and with a fourteen-wire gap between them where the pipeline packs contiguously.

Stated on the funbool itself so it is not a prose claim: at `bits = 6`, `va = 0`, `vy = 63`, the
pipeline's low block is clean and its high block is set, which is the opposite of the program's
`pBase`/`wBase` residues. -/
theorem coset_registers_appear_in_opposite_order :
    (∀ i, i < 6 → contigFunAtMul 6 0 63 (1 + i) = false)
    ∧ (∀ i, i < 6 → contigFunAtMul 6 0 63 (1 + 6 + i) = true)
    ∧ (0 : Nat) + 6 < 20 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro i hi
    show (if 1 + i = 0 then true
          else if 1 + i < 1 + 6 then Nat.testBit 0 (1 + i - 1)
          else if 1 + i < 1 + 2 * 6 then Nat.testBit 63 (1 + i - 1 - 6)
          else false) = false
    rw [if_neg (by omega), if_pos (by omega)]
    exact Nat.zero_testBit _
  · intro i hi
    show (if 1 + 6 + i = 0 then true
          else if 1 + 6 + i < 1 + 6 then Nat.testBit 0 (1 + 6 + i - 1)
          else if 1 + 6 + i < 1 + 2 * 6 then Nat.testBit 63 (1 + 6 + i - 1 - 6)
          else false) = true
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h6 : 1 + 6 + i - 1 - 6 = i := by omega
    rw [h6]
    interval_cases i <;> rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.pipeline_init_is_three_factors
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.dataWireRoute_is_not_the_identity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.dataWireRoute_is_identity_at_zero_bits
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors.coset_registers_appear_in_opposite_order

/-! ## §6. ⚠ WHAT IS **NOT** PROVED — the residue of this file, as a list.

**G3.**
1. `MatchedQFTFactorMatches` is **OPEN**.  §2 proves it is EQUIVALENT to a relation among three bit
   reversals, and `ReadIndexMap` proves those reversals disagree at every wire of the `(4,2)` band;
   turning that into a decision needs the two-sided form `prog = BR_perblock · pipe · BR_joint`,
   which is MEASURED (`validate_qft_widths.py` §B) and not proved here.  Proving it in Lean needs
   two facts the repo does not have for `BaseUCom`: involutivity of a relocated
   `bit_reversal_swaps`, and commutation of two `map_qubits` circuits on disjoint wire windows
   (`StageComposition.lean:66` records that `AvoidsWire` exists only for `EGate`).
2. §3's `bridgeS` closes NO seam.  It clears three arithmetic obstructions and nothing else.
3. `bridgeS` is not paper-faithful and this file never says it is.

**G4.**
4. `dataScratchPrepRecast` is **NOT** identified.  §4 matches BASIS LABELS per branch; the pipeline's
   object is a superposition, and `Circ.applyNat` is `.H`-blind, so the branch sum is not available
   on this rail.
5. `dataWireRouteGateAtMul` has no program counterpart at all (§5, residue 2).
6. The program's `X ctrl` stage has no pipeline counterpart: the pipeline's lookup control is baked
   into `contigFunAtMul`'s wire `0`, which is `true` for every `(va, vy)`.
7. Nothing here touches the wire map between the program's `pBase`/`wBase`/`accBase`/`addBase` and
   the pipeline's contiguous `[1, 1+2·bits)` band — §5 residue 3 measures the disagreement, it does
   not repair it.
8. No resource or cost claim of any kind is made in this module. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QftAndInitFactors
