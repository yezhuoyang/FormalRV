import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Delta
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Condition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Footprint
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells

/-!
# Support contract from both readings of the A2 candidate row

This module consumes both readings of the A2 third-step candidate row to recover a support contract.
`requires_reading` shows that the row's `requires` holds at a reading context exactly when it holds at the
caller's, `row_instance` instantiates the parsed row (`SourceRowAt`) at each reading, and `target_support` and
`cells_from_source` derive the cell facts of the selected output. The parent must prove its concrete input and
output cell admissions separately.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Basis

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareLoop3A2Family (row Index indices context input family ampIdx)
open HoareLoop3A2PostFamily (target output)
open HoareLoop3A2Delta (delta deltaCtx)
open HoareModAddBackDelta (reading values reading_values)
open HoareLoop3LookupContract (StepLayout)
open ResourceProof (gDefs)

theorem requires_reading (F : Nat) (c : Ctx) (a : Nat → ℂ) (m : Nat) :
    SProp'.holds gDefs F (reading c a m) row.requires ↔
      SProp'.holds gDefs F c row.requires := by
  unfold row
  simp only [SProp'.holds, evalF_lit_any, evalF_var_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any]
  simp [reading, Ctx.withVar, Ctx.lookupVar]

theorem row_instance (F dim : Nat) (c : Ctx) (C : BaseCom dim)
    (hreq : SProp'.holds gDefs F c row.requires) (rows : SourceRow row gDefs F c dim C)
    (a : Nat → ℂ) (m : Fin (2 ^ 1)) :
    SourceRowAt row gDefs F (reading c a m.val) dim C := by
  unfold SourceRow RecordRows.Row at rows
  rw [HoareLoop3A2Condition.source_fields.2.2.2] at rows
  have hm : m.val < toN (SExpr.evalF gDefs F c (.lit 2)) := by
    rw [valN_toN (evalF_lit_any gDefs F c 2)]
    exact m.isLt
  exact rows m.val hm a ((requires_reading F c a m.val).mpr hreq)

theorem target_support (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (k : Index) (hk : k ∈ indices v)
    (m : Nat) (M : List (Nat × Bool)) (hMd : ∀ p ∈ M, p.1 < v "dim")
    (hM : ∀ p ∈ M, basisOf gDefs F (context (reading c (delta v k) m) k)
      output (fun _ ↦ false) p.1 = p.2) :
    satCells (v "dim") M (PreparedState gDefs F (reading c (delta v k) m) (v "dim")
      { ket := target }) := by
  have hv' : ∀ n, (c.withVar "m" (m : ℂ)).lookupVar n = (values v m n : ℂ) :=
    reading_values c v (delta v k) m hv
  have he := HoareLoop3A2Delta.output_vector F (c.withVar "m" (m : ℂ)) (values v m)
    hv' k hk
  change Ket.toVec gDefs F (reading c (delta v k) m) (v "dim") target =
    (Real.sqrt (1 / 2) : ℂ) •
      (SExpr.evalF gDefs F (context (reading c (delta v k) m) k)
        HoareLoop3A2PostFamily.phase • f_to_vec (v "dim")
          (basisOf gDefs F (context (reading c (delta v k) m) k)
            output (fun _ ↦ false))) at he
  change satCells _ M (Ket.toVec _ _ _ _ target *
    Matrix.conjTranspose (Ket.toVec _ _ _ _ target))
  rw [he]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  apply satCells_smul
  exact satCells_outerOf M hMd _ _ hM hM

theorem cells_from_source (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) (hr : c.recBase = v "top")
    (ad x y b : Nat) (ha : ad < 2 ^ (2 * v "w3"))
    (hx : x < 2 ^ v "w3") (hy : y < 2 ^ v "w3") (hb : b < 2 ^ (v "ell" + 1))
    (L M : List (Nat × Bool)) (hLd : ∀ p ∈ L, p.1 < v "dim")
    (hL : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) → ∀ m : Fin (2 ^ 1),
      let k : Index := (bitWord f (v "dim"), ad, x, y, b)
      ∀ q < v "dim", f q = basisOf gDefs F
        (context (reading c (delta v k) m.val) k) input (fun _ ↦ false) q)
    (hMd : ∀ p ∈ M, p.1 < v "dim")
    (hMrec : ∀ p ∈ M, ¬(v "cb" ≤ p.1 ∧ p.1 < v "cb" + HoareLoop3State.recordCount v))
    (hM : ∀ z < 2 ^ v "dim", ∀ m : Fin (2 ^ 1), ∀ p ∈ M,
      let k : Index := (z, ad, x, y, b)
      basisOf gDefs F (context (reading c (delta v k) m.val) k)
        output (fun _ ↦ false) p.1 = p.2)
    (C : BaseCom (v "dim")) (rows : SourceRow row gDefs F c (v "dim") C) :
    Triple (satCells (v "dim") L) C (satCells (v "dim") M) := by
  have h := HoareLoop3A2Condition.layout_of_requires F c v hv hreq
  apply triple_of_basis_support C L M hLd
  intro f hf
  let k : Index := (bitWord f (v "dim"), ad, x, y, b)
  have hk : k ∈ indices v :=
    (HoareLoop3A2Contexts.mem_indices v k).mpr ⟨bitWord_lt _ _, ha, hx, hy, hb⟩
  have hv' (m : Nat) := reading_values c v (delta v k) m hv
  have req (m : Nat) := (requires_reading F c (delta v k) m).mpr hreq
  have hin (m : Fin (2 ^ 1)) : StateAssertionHolds gDefs F
      (reading c (delta v k) m.val) (v "dim") row.assumes (outerOf (v "dim") f f) := by
    rw [HoareLoop3A2Family.source_shape]
    refine ⟨?_, by simp [cregHolds]⟩
    have he := HoareLoop3A2Delta.input_vector F (c.withVar "m" (m.val : ℂ))
      (values v m.val) (hv' m.val) k hk input HoareLoop3A2Family.input_basis
    change Ket.toVec gDefs F (reading c (delta v k) m.val) (v "dim")
      (family (.amp "α" ampIdx) input) = f_to_vec (v "dim")
        (basisOf gDefs F (context (reading c (delta v k) m.val) k)
          input (fun _ ↦ false)) at he
    have he' := f_to_vec_congr (v "dim") _ _ (hL f hf m)
    change forgetRest _ _ (outerOf (v "dim") f f) =
      forgetRest _ _ (Ket.toVec _ _ _ _ _ * Matrix.conjTranspose (Ket.toVec _ _ _ _ _))
    rw [he, ← he']
    rfl
  have hout (m : Fin (2 ^ 1)) := by
    have rr := row_instance F (v "dim") c C hreq rows (delta v k) m
    rw [sourceRowAt_some _ _ _ _ _ _ _ HoareLoop3A2Condition.source_fields.1] at rr
    exact (HoareLoop3A2Condition.conditionalPost_iff F (reading c (delta v k) m.val)
      (values v m.val) (hv' m.val) (req m.val) hr m rfl _ _).mp (rr.2 _ (hin m))
  have hc := (hout 0).2.1
  change RecordPartition.ClassicalOn (v "dim") (v "rslot") 1
    (c_eval C (outerOf (v "dim") f f)) at hc
  rw [hc]
  apply satCells_sum
  intro m _
  have hs := (hout m).2.2.1
  rw [HoareLoop3A2PostFamily.source_shape] at hs
  change forgetRest (v "dim") (restWires (v "dim")
    (Ket.wires gDefs F (reading c (delta v k) m.val) target))
      (RecordPartition.branch (v "dim") (v "rslot") 1 m
        (c_eval C (outerOf (v "dim") f f))) =
      forgetRest (v "dim") (restWires (v "dim")
        (Ket.wires gDefs F (reading c (delta v k) m.val) target))
        (PreparedState gDefs F (reading c (delta v k) m.val) (v "dim")
          { ket := target }) at hs
  have hdis : ∀ p ∈ M, ∀ q ∈ restWires (v "dim")
      (Ket.wires gDefs F (reading c (delta v k) m.val) target), p.1 ≠ q := by
    intro p hp q hq he
    have hm := HoareLoop3A2Condition.layout_of_requires F
      (reading c (delta v k) m.val) (values v m.val) (hv' m.val) (req m.val)
    have hh := (HoareLoop3A2Footprint.output_rest F _ (values v m.val) (hv' m.val) hm q).mp hq
    exact hMrec p hp (he ▸ hh)
  have hpsd := c_eval_psd_preserving C _
    (Matrix.posSemidef_self_mul_conjTranspose (f_to_vec (v "dim") f))
  refine satCells_of_forgetRest M _ hMd (restWires_lt _ _) hdis _
    (hpsd.mul_mul_conjTranspose_same _) ?_
  rw [hs]
  apply satCells_forgetRest M _ hdis
  exact target_support F c v hv k hk m.val M hMd (hM k.1 (bitWord_lt _ _) m)

#verify_clean requires_reading
#verify_clean row_instance
#verify_clean target_support
#verify_clean cells_from_source

end FormalRV.Audit.Gidney2025.HoareLoop3A2Basis
