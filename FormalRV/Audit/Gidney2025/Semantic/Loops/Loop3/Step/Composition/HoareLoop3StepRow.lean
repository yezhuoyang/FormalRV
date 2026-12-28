import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3StepWhole
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyTargetDensity
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyInputExact
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyFootprint
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepRow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyCondition

/-!
# Parsed `gLoop3Step` source row from its callees' rows

This module proves the parsed `gLoop3Step` source row, conditional on its saved record, at the
lowered parsed body from its callees' parsed rows, with no callee premise (`row_at`,
`source_row_closed`, `step_rows`): the two copies and two uncopies (`cxCascade`), `powerProduct`,
`gidneyModAddSub`, `mxDescending`, `powerProductRelease` and the conditional `gidneyModAddBackRec`
row, each discharged by its proved parsed row. The inline ANF table and the record-controlled `Z`
vent are the step's own gates. `row_eq` identifies this family's row with
`HoareLoop3RecordGuard.stepRow`, and `stepIn_of_state`, `core_eq` and `word_eq` match the channel's
labels with the parsed input and output.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepCells

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3BodyLowering (backBase)
open HoareLoop3BodyFamily (row Index indices context ampIdx input)
open HoareLoop3BodyPostFamily (target)
open HoareLoop3BodyAdmission (label)
open HoareModAddBackDelta (reading reading_values)
open HoareModAddBackChain (wrap result)
open HoareUnloop3StepCells (accW)
open ResourceProof (gDefs)

theorem row_eq : HoareLoop3BodyFamily.row = HoareLoop3RecordGuard.stepRow := rfl

/-! ### The parsed input family's cells -/

/-- Every parsed input label has the clean cells the channel reads. -/
theorem stepIn_of_state (v : String → Nat) (f : Nat → Bool) (x y ad b : Nat)
    (hf : ∀ q ∈ HoareLoop3State.state v true x y ad b, f q.1 = q.2) : StepIn v f := by
  have mem (q : Nat × Bool) (hq : q ∈ HoareLoop3State.state v true x y ad b) : f q.1 = q.2 :=
    hf q hq
  refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, fun q hlo hhi ↦ ?_, ?_⟩
  · apply mem (v "ppBase" + j, false)
    simp only [HoareLoop3State.state, HoareLoop3State.rider, HoareLoop3State.products,
      ite_true, List.mem_append, mem_zeroBandCells]
    exact Or.inr (Or.inl (Or.inr ⟨j, hj, rfl⟩))
  · have e := mem (v "helpBase" + (3 * k + 0), (0 : Nat).testBit k) (by
      simp only [HoareLoop3State.state, HoareLoop3State.data, HoareModAddBackPlacement.output,
        HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells,
        HoareAddNoCarry.rail, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨(3 * k + 0, (0 : Nat).testBit k),
        Or.inl (Or.inl ⟨k, hk, rfl⟩), rfl⟩))
    simpa using e
  · have e := mem (v "helpBase" + (3 * k + 2), (0 : Nat).testBit k) (by
      simp only [HoareLoop3State.state, HoareLoop3State.data, HoareModAddBackPlacement.output,
        HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells,
        HoareAddNoCarry.rail, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨(3 * k + 2, (0 : Nat).testBit k), Or.inr ⟨k, hk, rfl⟩, rfl⟩))
    simpa using e
  · apply mem (v "helpBase" + ModAddBackRow.flagW (v "ell"), false)
    simp [HoareLoop3State.state, HoareLoop3State.data, HoareModAddBackPlacement.output]
  · apply mem (q, false)
    simp only [HoareLoop3State.state, HoareLoop3State.records, ite_true, List.mem_append,
      mem_zeroBandCells]
    exact Or.inr (Or.inr (Or.inl ⟨q - v "cb", by omega, by
      rw [show v "cb" + (q - v "cb") = q by omega]⟩))
  · apply mem (v "rslot", false)
    simp [HoareLoop3State.state, HoareLoop3State.records]

theorem rail1_of_state (v : String → Nat) (f : Nat → Bool) (x y ad b : Nat)
    (hb : b < 2 ^ (v "ell" + 1))
    (hf : ∀ q ∈ HoareLoop3State.state v true x y ad b, f q.1 = q.2) : accW v f = b := by
  apply (bitWord_eq_iff _ _ _ hb).mpr
  intro k hk
  have e := hf (v "helpBase" + (3 * k + 1), b.testBit k) (by
    simp only [HoareLoop3State.state, HoareLoop3State.data, HoareModAddBackPlacement.output,
      HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells,
      HoareAddNoCarry.rail, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨(3 * k + 1, b.testBit k), Or.inl (Or.inr ⟨k, hk, rfl⟩), rfl⟩))
  exact e

/-! ### The channel's labels are the parsed output's labels -/

theorem core_eq (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) :
    HoareAnfAddBackConsume.core (HoareLoop3BodyLowering.values v)
      (HoareAnfMiddleConsume.load (HoareLoop3BodyLowering.values v) 0 aenv
        (HoareLoop3CoherentCopies.copied v f)) = coreL v (subL v aenv f) := by
  rw [← loadL_eq]
  have hD : HoareLoop3BodyLowering.values v "D" - 2 = v "ell" - 1 := by
    show v "ell" + 1 - 2 = v "ell" - 1; omega
  unfold HoareAnfAddBackConsume.core HoareAnfReadoutRelease.cleared coreL clearL subL
  rw [hD]
  rfl

theorem word_eq (v : String → Nat) (aenv : ArrEnv) (ad b : Nat) :
    HoareAnfMiddleConsume.word (HoareLoop3BodyLowering.values v) 0 aenv ad b =
      (HoareUnloop3StepCells.anf1 v aenv ad + b) % 2 ^ (v "ell" + 1) := by
  simp [HoareAnfMiddleConsume.word, HoareUnloop3StepCells.anf1, HoareLoop3BodyLowering.values,
    HoareLoop3BodyVentLowering.values]

/-! ### The row at one binding of the saved reading and the amplitude family -/

theorem fuel_reading (Q : Nat) (vs : String → Nat) (m : Nat) :
    HoareLoop3StepValue.fuel Q (HoareModAddBackDelta.values vs m) =
      HoareLoop3StepValue.fuel Q vs := by
  simp [HoareLoop3StepValue.fuel, HoareModAddBackDelta.values]

/-- The parsed conditional row at one saved reading and amplitude family. -/
theorem row_at (Q : Nat) (aenv : ArrEnv) (cs : Ctx) (vs : String → Nat)
    (hv : ∀ s, cs.lookupVar s = (vs s : ℂ))
    (ht : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hr : cs.recBase = vs "top")
    (a : Nat → ℂ) (m : Nat) (hm : m < 2)
    (hreq : SProp'.holds gDefs (HoareLoop3StepValue.fuel Q vs) (reading cs a m) row.requires) :
    RecordRows.At (some HoareLoop3BodyCondition.condition) row gDefs
      (HoareLoop3StepValue.fuel Q vs) (reading cs a m) (vs "dim")
      (HoareLoop3BodyLowering.command vs aenv) := by
  set cc := reading cs a m with hcc
  set vm := HoareModAddBackDelta.values vs m with hvmdef
  have hvm : ∀ n, cc.lookupVar n = (vm n : ℂ) := reading_values cs vs a m hv
  have htc : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := ht
  have hrc : cc.recBase = vm "top" := hr
  have hF := fuel_reading Q vs m
  set F := HoareLoop3StepValue.fuel Q vs with hFdef
  have hreq' : SProp'.holds gDefs (HoareLoop3StepValue.fuel Q vm) cc row.requires := by
    rw [hF]; exact hreq
  have h : StepLayout vm := HoareLoop3BodyCondition.layout_of_requires _ cc vm hvm hreq'
  have g := geo vm h
  have hmv : vm "m" = m := by simp [hvmdef, HoareModAddBackDelta.values]
  refine ⟨⟨_, HoareLoop3BodyFamily.source_shape, rfl⟩, ?_⟩
  intro ρ hρ
  have hρe := HoareLoop3BodyInputExact.input_exact F cc vm hvm ρ hρ
  rw [HoareLoop3BodyFamily.prepared_input gDefs F cc vm hvm] at hρe
  subst hρe
  have hin : ∀ p ∈ indices vm, StepIn vm (label F cc p) := fun p _ ↦
    stepIn_of_state vm _ _ _ _ _ (HoareLoop3BodyAdmission.meets F cc vm hvm h p)
  have hch := step_channel 0 0 0 cc vm hvm h aenv (indices vm)
    (fun p ↦ SExpr.evalF gDefs F (context cc p) (.amp "α" ampIdx)) (label F cc) hin
  have hmF : (⟨m, by simpa using hm⟩ : Fin (2 ^ 1)).val = vm "m" := hmv.symm
  change ConditionalPost gDefs F cc (vm "dim") HoareLoop3BodyCondition.condition row.ensures
    (c_eval (HoareLoop3BodyLowering.command vm aenv) (superOf (vm "dim") (indices vm)
      (fun p ↦ SExpr.evalF gDefs F (context cc p) (.amp "α" ampIdx)) (label F cc)))
  rw [HoareLoop3BodyCondition.conditionalPost_iff F cc vm hvm (by rw [← hF]; exact hreq') hrc
    ⟨m, by simpa using hm⟩ hmF]
  refine ⟨⟨_, HoareLoop3BodyPostFamily.source_shape, rfl⟩, hch.1, ?_, ?_⟩
  · rw [HoareLoop3BodyPostFamily.source_shape]
    change satisfiesKetStab gDefs F cc (vm "dim") target _
    unfold satisfiesKetStab
    have hrest : restWires (vm "dim") (Ket.wires gDefs F cc target) = band vm := by
      apply HoareUnloop3StepCells.restWires_eq_recs
      · have := recordCount_eq vm g; have := g.slot; have := g.slot_dim; omega
      · intro w hw
        have ho := HoareLoop3BodyFootprint.output_rest F cc vm hvm h w
        simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at ho
        constructor
        · intro hn; exact ho.mp ⟨hw, hn⟩
        · intro hb; exact (ho.mpr hb).2
    dsimp only
    rw [hrest]
    have hT := HoareLoop3BodyTargetDensity.target_density Q cc vm hvm h aenv htc
    rw [hF, HoareLoop3BodyPostFamily.source_shape, Option.getD_some] at hT
    change forgetRest (vm "dim") (band vm) _ = forgetRest (vm "dim") (band vm)
      (PreparedState gDefs F cc (vm "dim") { ket := target })
    rw [hT, (hch.2 ⟨m, by simpa using hm⟩)]
    have hword (p : Index) (hp : p ∈ indices vm) :
        accW vm (coreL vm (subL vm aenv (label F cc p))) =
          HoareAnfMiddleConsume.word (HoareLoop3BodyLowering.values vm) 0 aenv
            (HoareLoop3Address.copied vm p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 := by
      have hs := HoareLoop3BodyAdmission.meets F cc vm hvm h p
      have hb := ((HoareLoop3BodyContexts.mem_indices vm p).mp hp).2.2.2.2
      have hr1 := rail1_of_state vm _ _ _ _ _ hb hs
      have hca : cAddr vm (label F cc p) =
          HoareLoop3Address.copied vm p.2.2.1 p.2.2.2.1 p.2.1 := by
        apply (bitWord_eq_iff _ _ _ (xorNN_lt _ _ _)).mpr
        intro i hi
        exact HoareLoop3BodyAdmission.copied_address F cc vm hvm h p hp i hi
      rw [core_rail1 vm g aenv _ (hin p hp), hca, hr1, word_eq]
    refine congrArg (fun rho ↦ forgetRest (vm "dim") (band vm) ((1 / 2 : ℂ) • rho)) ?_
    rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp _ _ _ _ _ (fun p hp ↦ ?amp)]
    · apply HoareCascadeConsume.superOf_congr_on
      intro p hp q _
      unfold outL backL HoareLoop3BodyChannel.output
      rw [core_eq, hword p hp, hmv]
    · simp only [outPhase, backPhase]
      rw [hword p hp, hmv]
  · rw [HoareLoop3BodyPostFamily.source_shape]
    simp [cregHolds]

/-- The parsed `gLoop3Step` source row at the lowered parsed body, over both parsed binders
(`∀ m < 2 . ∀α`), with no callee premise: every callee row is discharged by its proved parsed
row, and the step's own table and vent gates are evaluated directly. -/
theorem source_row_closed (Q : Nat) (aenv : ArrEnv) (cs : Ctx) (vs : String → Nat)
    (hv : ∀ s, cs.lookupVar s = (vs s : ℂ))
    (ht : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hr : cs.recBase = vs "top") :
    SourceRow HoareLoop3RecordGuard.stepRow gDefs (HoareLoop3StepValue.fuel Q vs) cs (vs "dim")
      (HoareLoop3BodyLowering.command vs aenv) := by
  rw [← row_eq]
  unfold SourceRow RecordRows.Row
  rw [HoareLoop3BodyCondition.source_fields.2.2.2, HoareLoop3BodyCondition.source_fields.1]
  intro m hm a hreq
  have hm' : m < 2 := by
    change m < toN (SExpr.evalF gDefs _ _ (.lit 2)) at hm
    rwa [valN_toN (evalF_lit_any gDefs _ _ 2)] at hm
  exact row_at Q aenv cs vs hv ht hr a m hm' hreq

/-- The same row in the universal form that the coherent `gLoop3` row reads
(`HoareLoop3CohStepRows`). -/
theorem step_rows (Q : Nat) (aenv : ArrEnv) :
    ∀ (cs : Ctx) (vs : String → Nat), (∀ s, cs.lookupVar s = (vs s : ℂ)) →
      (∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) → cs.recBase = vs "top" →
      SourceRow HoareLoop3RecordGuard.stepRow gDefs (HoareLoop3StepValue.fuel Q vs) cs
        (vs "dim") (HoareLoop3BodyLowering.command vs aenv) :=
  fun cs vs hv ht hr ↦ source_row_closed Q aenv cs vs hv ht hr

#verify_clean row_eq
#verify_clean stepIn_of_state
#verify_clean rail1_of_state
#verify_clean core_eq
#verify_clean word_eq
#verify_clean fuel_reading
#verify_clean row_at
#verify_clean source_row_closed
#verify_clean step_rows

end FormalRV.Audit.Gidney2025.HoareLoop3StepCells
