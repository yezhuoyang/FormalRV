import FormalRV.Compile.Injection.Canonical.CanonicalQuarterCorrect

/-!
# Composition of the canonical T prefix with the quarter capsules

This module composes the actual T/Tdag prefix with both proved quarter capsules. `tail_correct` gives the
correction tail (`tail`, `tailOutputs`) and `correct` the complete composition, and `tail_correct_compatible`
and `correct_compatible` take compatible source axes; skipped corrections retain their records
(`skipped_tail`), and all executed capsule branches remain explicit (`quarterOutputs`, `output_count`).
-/

namespace FormalRV.Compile.CanonicalTComposition

open FormalRV.Framework FormalRV.QParamPPM Instrument
open FormalRV.Shor.Program.GateLang
open CanonicalSourceExecution ObservedPreparationExecution

noncomputable def tail (dataCapacity width : Nat) (ctx : Context) (gadgets : PPMGadgetEnv)
    (fuel : Nat) (positive negative : QParamPPMAST) (repair : Bool)
    (state : State (Density (Fin (2 ^ width)))) : Result (Density (Fin (2 ^ width))) :=
  follow (if state.records .m 0 then
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx positive state
    else .ok [state]) fun next ↦
      if repair then
        eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx negative next
      else .ok [next]

noncomputable def quarterOutputs {width : Nat}
    (c : LogicalCarrier (Fin (2 ^ width)) .yState) (destination : Nat)
    (negative : Bool) (C : Density (Fin (2 ^ width))) (first second : Nat)
    (state : State (Density (Fin (2 ^ width)))) : List (State (Density (Fin (2 ^ width)))) :=
  [false, true].flatMap fun a ↦ [false, true].map fun b ↦
    CanonicalQuarterCorrect.output negative C (pad_u width (width - destination - 1) σx)
      first second { state with quantum := c.carrier.targetChannel state.quantum } a b

noncomputable def tailOutputs {width : Nat}
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (positiveDestination negativeDestination : Nat) (repair : Bool)
    (C : Density (Fin (2 ^ width))) (state : State (Density (Fin (2 ^ width)))) :
    List (State (Density (Fin (2 ^ width)))) :=
  (if state.records .m 0 then quarterOutputs positive positiveDestination false C 2 3 state
    else [state]).flatMap fun next ↦
      if repair then quarterOutputs negative negativeDestination true C 4 5 next else [next]

theorem tail_correct_compatible (dataCapacity width : Nat) (ctx : Context) (b c : GExpr)
    (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : CanonicalCompatibleAxes.Compatible words)
    (freshB : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index b)
    (freshC : r.neg = true → ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index c)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index b) = some positive)
    (hc : r.neg = true →
      CanonicalPreparation.carrier dataCapacity width .yState (ctx.index c) = some negative)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    tail dataCapacity width ctx gadgets fuel
      (quarterRot b 2 3 ⟨false, .lit 2, r.axis⟩)
      (quarterRot c 4 5 ⟨true, .lit 2, r.axis⟩) r.neg state =
      .ok (tailOutputs positive negative (dataCapacity + ctx.index b)
        (dataCapacity + ctx.index c) r.neg (product width words) state) := by
  have hpos (s : State (Density (Fin (2 ^ width)))) :=
    CanonicalQuarterCorrect.correct_compatible dataCapacity width ctx b 2 3 (by decide)
      ⟨false, .lit 2, r.axis⟩ words resolved bounds distinct freshB positive hb gadgets fuel s
  have hneg (hn : r.neg = true) (s : State (Density (Fin (2 ^ width)))) :=
    CanonicalQuarterCorrect.correct_compatible dataCapacity width ctx c 4 5 (by decide)
      ⟨true, .lit 2, r.axis⟩ words resolved bounds distinct (freshC hn) negative (hc hn)
        gadgets fuel s
  cases hn : r.neg with
  | false =>
    by_cases hs : state.records .m 0 <;>
      simp [tail, tailOutputs, quarterOutputs, hn, hs, hpos,
        follow, collect]
  | true =>
    have hnegative := hneg hn
    by_cases hs : state.records .m 0 <;>
      simp [tail, tailOutputs, quarterOutputs, hn, hs, hpos, hnegative,
        follow, collect]

theorem tail_correct (dataCapacity width : Nat) (ctx : Context) (b c : GExpr)
    (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : (words.map Prod.snd).Nodup)
    (freshB : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index b)
    (freshC : r.neg = true → ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index c)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index b) = some positive)
    (hc : r.neg = true →
      CanonicalPreparation.carrier dataCapacity width .yState (ctx.index c) = some negative)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    tail dataCapacity width ctx gadgets fuel
      (quarterRot b 2 3 ⟨false, .lit 2, r.axis⟩)
      (quarterRot c 4 5 ⟨true, .lit 2, r.axis⟩) r.neg state =
      .ok (tailOutputs positive negative (dataCapacity + ctx.index b)
        (dataCapacity + ctx.index c) r.neg (product width words) state) := by
  exact tail_correct_compatible dataCapacity width ctx b c r words resolved bounds
    (CanonicalCompatibleAxes.of_distinct distinct) freshB freshC positive negative hb hc gadgets
    fuel state

theorem correct_compatible (dataCapacity width : Nat) (ctx : Context) (a b c : GExpr)
    (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : CanonicalCompatibleAxes.Compatible words)
    (freshB : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index b)
    (freshC : r.neg = true → ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index c)
    (carrierT : LogicalCarrier (Fin (2 ^ width)) .tState)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (ha : CanonicalPreparation.carrier dataCapacity width .tState (ctx.index a) = some carrierT)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index b) = some positive)
    (hc : r.neg = true →
      CanonicalPreparation.carrier dataCapacity width .yState (ctx.index c) = some negative)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (injectTRot a b c r) state =
      .ok (([false, true].flatMap fun first ↦ [false, true].map fun second ↦
        ExternalInjectionBranches.branch
          (product width words * pad_u width (width - (dataCapacity + ctx.index a) - 1) σz)
          (pad_u width (width - (dataCapacity + ctx.index a) - 1) σx)
          (product width words) (.m, 0) (.m, 1)
          { state with quantum := carrierT.carrier.targetChannel state.quantum }
          first second).flatMap
            (tailOutputs positive negative (dataCapacity + ctx.index b)
              (dataCapacity + ctx.index c) r.neg (product width words))) := by
  have available := (CanonicalPreparation.carrier_available dataCapacity width .tState
    (ctx.index a)).mp (by rw [ha]; rfl)
  have bound : dataCapacity + ctx.index a < width := by
    change dataCapacity + ctx.index a + PreparationExecution.arity .tState ≤ width at available
    simp only [PreparationExecution.arity] at available
    omega
  let helper : Fin width := ⟨dataCapacity + ctx.index a, bound⟩
  have hj := CanonicalQuarterExecution.joint_words dataCapacity width ctx a r.axis words
    resolved bound
  have hx := CanonicalQuarterExecution.x_words dataCapacity width ctx a bound
  have hpj := CanonicalQuarterExecution.append_product width words helper .z
  have hpx := CanonicalQuarterExecution.single_product width helper .x
  simp only [helper, CanonicalInjectionAxes.localAxis] at hpj hpx
  have literal (n : Nat) : ctx.index (.lit n) = n := rfl
  have hpos (s : State (Density (Fin (2 ^ width)))) :=
    CanonicalQuarterCorrect.correct_compatible dataCapacity width ctx b 2 3 (by decide)
      ⟨false, .lit 2, r.axis⟩ words resolved bounds distinct freshB positive hb gadgets fuel s
  have hneg (hn : r.neg = true) (s : State (Density (Fin (2 ^ width)))) :=
    CanonicalQuarterCorrect.correct_compatible dataCapacity width ctx c 4 5 (by decide)
      ⟨true, .lit 2, r.axis⟩ words resolved bounds distinct (freshC hn) negative (hc hn)
        gadgets fuel s
  unfold injectTRot
  generalize hpositive : quarterRot b 2 3 ⟨false, .lit 2, r.axis⟩ = positiveBody at hpos ⊢
  generalize hnegative : quarterRot c 4 5 ⟨true, .lit 2, r.axis⟩ = negativeBody at hneg ⊢
  cases fuel <;> cases hn : r.neg
  all_goals simp only [eval] at hpos hneg ⊢
  all_goals simp [hn] at hneg
  all_goals
    simp [QParamPPMAST.seqAll, evalBody, CanonicalPreparation.sourceLeaf,
      CanonicalSourceExecution.sourceLeaf, ha, hj, hx, resolved, hpj, hpx, hpos, hneg,
      tailOutputs, quarterOutputs, ExternalInjectionBranches.branch,
      ExternalInjectionBranches.gate, sourceMeasurement, sourcePlan, pureStep, literal,
      measuredState, State.write, follow, collect, List.append_assoc]

theorem correct (dataCapacity width : Nat) (ctx : Context) (a b c : GExpr)
    (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : (words.map Prod.snd).Nodup)
    (freshB : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index b)
    (freshC : r.neg = true → ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index c)
    (carrierT : LogicalCarrier (Fin (2 ^ width)) .tState)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (ha : CanonicalPreparation.carrier dataCapacity width .tState (ctx.index a) = some carrierT)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index b) = some positive)
    (hc : r.neg = true →
      CanonicalPreparation.carrier dataCapacity width .yState (ctx.index c) = some negative)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (injectTRot a b c r) state =
      .ok (([false, true].flatMap fun first ↦ [false, true].map fun second ↦
        ExternalInjectionBranches.branch
          (product width words * pad_u width (width - (dataCapacity + ctx.index a) - 1) σz)
          (pad_u width (width - (dataCapacity + ctx.index a) - 1) σx)
          (product width words) (.m, 0) (.m, 1)
          { state with quantum := carrierT.carrier.targetChannel state.quantum }
          first second).flatMap
            (tailOutputs positive negative (dataCapacity + ctx.index b)
              (dataCapacity + ctx.index c) r.neg (product width words))) := by
  exact correct_compatible dataCapacity width ctx a b c r words resolved bounds
    (CanonicalCompatibleAxes.of_distinct distinct) freshB freshC carrierT positive negative ha hb
    hc gadgets fuel state

theorem skipped_tail {width : Nat}
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (positiveDestination negativeDestination : Nat) (C : Density (Fin (2 ^ width)))
    (state : State (Density (Fin (2 ^ width)))) (skipped : state.records .m 0 = false) :
    tailOutputs positive negative positiveDestination negativeDestination false C state =
      [state] := by
  simp [tailOutputs, skipped]

theorem output_count {width : Nat}
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (positiveDestination negativeDestination : Nat) (repair : Bool)
    (A B C : Density (Fin (2 ^ width))) (state : State (Density (Fin (2 ^ width)))) :
    (([false, true].flatMap fun first ↦ [false, true].map fun second ↦
      ExternalInjectionBranches.branch A B C (.m, 0) (.m, 1) state first second).flatMap
        (tailOutputs positive negative positiveDestination negativeDestination repair C)).length =
      if repair then 40 else 10 := by
  cases repair <;>
    simp [tailOutputs, quarterOutputs, ExternalInjectionBranches.branch,
      ExternalInjectionBranches.gate, measuredState, State.write]

#verify_clean tail_correct_compatible
#verify_clean tail_correct
#verify_clean correct_compatible
#verify_clean correct
#verify_clean skipped_tail
#verify_clean output_count

end FormalRV.Compile.CanonicalTComposition
