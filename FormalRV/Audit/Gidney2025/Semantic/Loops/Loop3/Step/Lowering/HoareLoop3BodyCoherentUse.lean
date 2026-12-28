import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyBasis
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyTargetDensity
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Conditional step row on one coherent input

This module consumes the actual conditional step row on one coherent input for both readings of the
saved record. The input ket `inputKet` calls no definition (`input_calls`) and does not read the
reading `m` (`input_fresh`), so its vector and density are the same at every reading
(`reading_agree`, `input_vector_reading`, `input_density_reading`); `selected_from_source` lets all
conditional readings consume the same coherent density, with no phase erased.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyCoherentUse

open FormalRV.Core FormalRV.Core.BaseCom Matrix
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CtxCongr
open FormalRV.QParamSpec.DefCongr
open HoareLoop3BodyFamily (row input family ampIdx)
open HoareLoop3BodyPostFamily (target)
open HoareModAddBackDelta (reading values reading_values)
open ResourceProof (gDefs)

def inputKet : Ket := family (.amp "α" ampIdx) input

theorem input_calls : Ket.appsOf inputKet = [] := by
  unfold inputKet
  rw [HoareLoop3BodyWriterAction.input_shape]
  simp [HoareLoop3BodyFamily.family, HoareLoop3BodyFamily.ampIdx,
    HoareLoop3BodyPostWriter.prepend, HoareLoop3BodyPostWriter.scratchEnd,
    HoareLoop3StepWriters.common, HoareLoop3StepWriters.controlBand,
    HoareLoop3StepWriters.helperBand, HoareLoop3StepWriters.flagExpr,
    HoareLoop3StepWriters.addressBand, HoareLoop3StepWriters.productBand,
    Ket.appsOf, Writer.appsOf, Band.appsOf, SExpr.appsOf]

theorem input_fresh : FreshOff ["m"] inputKet.varsOf := by
  unfold inputKet
  rw [HoareLoop3BodyWriterAction.input_shape]
  simp [HoareLoop3BodyFamily.family, HoareLoop3BodyFamily.ampIdx,
    HoareLoop3BodyPostWriter.prepend, HoareLoop3BodyPostWriter.scratchEnd,
    HoareLoop3StepWriters.common, HoareLoop3StepWriters.controlBand,
    HoareLoop3StepWriters.helperBand, HoareLoop3StepWriters.flagExpr,
    HoareLoop3StepWriters.addressBand, HoareLoop3StepWriters.productBand,
    FreshOff, Ket.varsOf, Writer.varsOf, Band.varsOf, SExpr.varsOf]

theorem reading_agree (c : Ctx) (a : Nat → ℂ) (m n : Nat) :
    CtxAgreeOff ["m"] (reading c a m) (reading c a n) where
  vars := by
    intro s hs
    have hne : "m" ≠ s := by simpa only [List.mem_singleton, ne_eq, eq_comm] using hs
    simp [reading, Ctx.withVar, Ctx.lookupVar, hne]
  arrs := rfl
  amps := rfl
  regs := rfl
  rbase := rfl

theorem input_vector_reading (F dim : Nat) (c : Ctx) (a : Nat → ℂ) (m n : Nat) :
    Ket.toVec gDefs F (reading c a m) dim inputKet =
      Ket.toVec gDefs F (reading c a n) dim inputKet := by
  have henv (k : Nat) : Ket.toVec gDefs F (reading c a k) dim inputKet =
      Ket.toVec [] F (reading c a k) dim inputKet :=
    ket_toVec_defEnv_congr gDefs [] [] (by simp [DefAgreeOn])
      (by simp [DefClosedOn]) F dim inputKet (by simp [input_calls]) _
  rw [henv m, henv n]
  exact ket_toVec_congr [] ["m"] (by simp [DefEnvFresh]) F dim inputKet input_fresh
    _ _ (reading_agree c a m n)

theorem input_density_reading (F dim : Nat) (c : Ctx) (a : Nat → ℂ) (m n : Nat) :
    PreparedState gDefs F (reading c a m) dim (row.assumes.getD { ket := .w input }) =
      PreparedState gDefs F (reading c a n) dim
        (row.assumes.getD { ket := .w input }) := by
  rw [HoareLoop3BodyFamily.source_shape]
  change Ket.toVec gDefs F (reading c a m) dim inputKet *
    (Ket.toVec gDefs F (reading c a m) dim inputKet)ᴴ =
      Ket.toVec gDefs F (reading c a n) dim inputKet *
        (Ket.toVec gDefs F (reading c a n) dim inputKet)ᴴ
  rw [input_vector_reading F dim c a m n]

/-- All conditional readings consume the same coherent density, with no phase erased. -/
theorem selected_from_source (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) (hr : c.recBase = v "top")
    (a : Nat → ℂ) (C : BaseCom (v "dim"))
    (rows : SourceRow row gDefs F c (v "dim") C) :
    Triple (fun rho ↦ rho = PreparedState gDefs F (reading c a 0) (v "dim")
      (row.assumes.getD { ket := .w input })) C
      (fun rho ↦ RecordPartition.ClassicalOn (v "dim") (v "rslot") 1 rho ∧
        ∀ m : Fin (2 ^ 1), StateAssertionHolds gDefs F (reading c a m.val) (v "dim")
          row.ensures (RecordPartition.branch (v "dim") (v "rslot") 1 m rho)) := by
  intro rho heq
  have hout (m : Fin (2 ^ 1)) := by
    have rr := HoareLoop3BodyBasis.row_instance F (v "dim") c C hreq rows a m
    rw [sourceRowAt_some _ _ _ _ _ _ _ HoareLoop3BodyCondition.source_fields.1] at rr
    have hin : StateAssertionHolds gDefs F (reading c a m.val) (v "dim")
        row.assumes rho := by
      rw [heq, input_density_reading F (v "dim") c a 0 m.val,
        HoareLoop3BodyFamily.source_shape]
      exact ⟨rfl, by simp [cregHolds]⟩
    have hv' := reading_values c v a m.val hv
    have req := (HoareLoop3BodyBasis.requires_reading F c a m.val).mpr hreq
    exact (HoareLoop3BodyCondition.conditionalPost_iff F (reading c a m.val)
      (values v m.val) hv' req hr m rfl _ _).mp (rr.2 _ hin)
  exact ⟨(hout 0).2.1, fun m ↦ (hout m).2.2⟩

#verify_clean input_calls
#verify_clean input_fresh
#verify_clean reading_agree
#verify_clean input_vector_reading
#verify_clean input_density_reading
#verify_clean selected_from_source

end FormalRV.Audit.Gidney2025.HoareLoop3BodyCoherentUse
