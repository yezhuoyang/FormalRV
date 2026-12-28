import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVent
import FormalRV.QParamSpec.Basis.RecordStateValidity

/-!
# A coherent input that distinguishes vent correction from identity

This module shows that a normalized coherent source input distinguishes vent correction from identity. The
record is one; the full-register amplitudes are 3/5 at `z = 0`, 4/5 at `z = 1` and 0 elsewhere, so the
relative minus sign changes a nonzero off-diagonal density entry. `physical_counterexample` shows that the
guard and quantum input are jointly satisfiable by this normalized `witness`, and `identity_fails_at` and
`identity_fails_block` show that the identity command does not meet the parsed vent row, the latter at the
actual bounded record and amplitude binders.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.VentContractRegression

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open SemanticProof HoareVent

def values (n : String) : Nat := if n = "dim" then 2 else if n = "tgtBase" then 0 else 1
noncomputable def amplitude (n : Nat) : ℂ := if n = 0 then 3 / 5 else if n = 1 then 4 / 5 else 0
noncomputable def outer : Ctx :=
  { vars := [("mBase", 1), ("stride", 1), ("width", 1), ("tgtBase", 0),
      ("tgtStride", 1), ("dim", 2)] }
noncomputable def witness : Ctx :=
  { outer.withVar "mr" 1 with amps := [("α", amplitude)] }

theorem witness_values : Values witness values := by
  intro n hn
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [witness, outer, Ctx.withVar, values, Ctx.lookupVar, List.find?,
      String.reduceEq, String.reduceBEq]

theorem witness_geometry : Geometry values := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by change k < 1 at hk; omega
    subst k
    decide
  · intro i j hi hj
    have hi0 : i = 0 := by change i < 1 at hi; omega
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst i; subst j
    decide

theorem requires_inhabited : gVentReq.pre gDefs 3 outer := by
  rw [SpecBlock.pre, vc_binders]
  intro mr hm α
  simp [underBinders, gVentReq, SProp'.holds, CmpOp.rel, SExpr.evalF, outer,
    Ctx.lookupVar, Ctx.withVar, List.find?, String.reduceBEq, toI, toN]

theorem witness_requires : SProp'.holds gDefs 3 witness gVentReq.requires := by
  simp [gVentReq, SProp'.holds, CmpOp.rel, SExpr.evalF, witness, outer,
    Ctx.lookupVar, Ctx.withVar, List.find?, String.reduceBEq, toI, toN]

theorem lab_zero_vector : f_to_vec (values "dim") (lab values 0) = basis_vector 4 1 := by
  change f_to_vec 2 (lab values 0) = basis_vector 4 1
  ext i j
  simp [lab, values, strideWires, List.range_succ, writeBits, setAt,
    f_to_vec_apply, funbool_to_nat, basis_vector, Nat.testBit]

theorem lab_one_vector : f_to_vec (values "dim") (lab values 1) = basis_vector 4 3 := by
  change f_to_vec 2 (lab values 1) = basis_vector 4 3
  ext i j
  simp [lab, values, strideWires, List.range_succ, writeBits, setAt,
    f_to_vec_apply, funbool_to_nat, basis_vector, Nat.testBit]

theorem input_vector : Ket.toVec gDefs 3 witness 2 (vcFamily false) =
    (3 / 5 : ℂ) • basis_vector 4 1 + (4 / 5 : ℂ) • basis_vector 4 3 := by
  have h := family_vector 1 witness values witness_values witness_geometry false
  change Ket.toVec gDefs 3 witness 2 (vcFamily false) = _ at h
  rw [h]
  simp only [show Finset.range (2 ^ values "dim") = Finset.range 4 from rfl]
  norm_num [Finset.sum_range_succ, coef, witness, Ctx.lookupAmp, amplitude,
    lab_zero_vector, lab_one_vector]
  rfl

theorem output_vector : Ket.toVec gDefs 3 witness 2 (vcFamily true) =
    (3 / 5 : ℂ) • basis_vector 4 1 - (4 / 5 : ℂ) • basis_vector 4 3 := by
  have h := family_vector 1 witness values witness_values witness_geometry true
  change Ket.toVec gDefs 3 witness 2 (vcFamily true) = _ at h
  rw [h]
  simp only [show Finset.range (2 ^ values "dim") = Finset.range 4 from rfl]
  norm_num [Finset.sum_range_succ, coef, witness, Ctx.lookupAmp, amplitude,
    lab_zero_vector, lab_one_vector, cnt, show values "mr" = 1 from rfl,
    show values "width" = 1 from rfl, show values "tgtBase" = 0 from rfl,
    show values "tgtStride" = 1 from rfl, List.range_succ, sub_eq_add_neg, neg_smul]
  exact congrArg _ (neg_smul _ _)

theorem full_output_wires : restWires 2 (Ket.wires gDefs 3 witness (vcFamily true)) = [] :=
  wires_rest 3 witness values witness_values true

theorem physical_input : ValidState (PreparedState gDefs 3 witness 2 { ket := vcFamily false }) := by
  apply FormalRV.QParamSpec.BasisRecordStateValidity.pure_validState
  change (∑ i : Fin 4, Complex.normSq (Ket.toVec gDefs 3 witness 2 (vcFamily false) i 0)) = 1
  rw [input_vector]
  norm_num [Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply, basis_vector,
    Complex.normSq_apply]

/-- Identity fails on a positive, trace-one state satisfying the actual source assumes. -/
theorem identity_fails_input :
    ¬ AssertionHolds gDefs 3 witness 2 gVentReq.ensures
      (c_eval Com.cskip (PreparedState gDefs 3 witness 2 { ket := vcFamily false })) := by
  intro hi
  change satisfiesKetStab gDefs 3 witness 2 (vcFamily true)
    (Ket.toVec gDefs 3 witness 2 (vcFamily false) *
      (Ket.toVec gDefs 3 witness 2 (vcFamily false))ᴴ) at hi
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ full_output_wires, input_vector, output_vector] at hi
  have he := congrArg (fun ρ : DensityMat 2 ↦ ρ 1 3) hi
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, basis_vector] at he

/-- The guard and quantum input are jointly satisfiable by a normalized counterexample. -/
theorem physical_counterexample :
    SProp'.holds gDefs 3 witness gVentReq.requires ∧
      ∃ ρ : DensityMat 2, ValidState ρ ∧
        AssertionHolds gDefs 3 witness 2 gVentReq.assumes ρ ∧
        ¬ AssertionHolds gDefs 3 witness 2 gVentReq.ensures (c_eval Com.cskip ρ) :=
  ⟨witness_requires, _, physical_input, by rw [vc_assumes]; rfl, identity_fails_input⟩

theorem identity_fails_at : ¬ BlockAt gVentReq gDefs 3 witness 2 Com.cskip := by
  intro hs
  exact identity_fails_input (hs _ (by rw [vc_assumes]; rfl))

/-- The counterexample instantiates the actual bounded record and amplitude binders. -/
theorem identity_fails_block : ¬ Block gVentReq gDefs 3 outer 2 Com.cskip := by
  intro hs
  apply identity_fails_at
  have h := hs 1 (by
    simp [SExpr.evalF, outer, Ctx.lookupVar, List.find?, String.reduceBEq, toI, toN]) amplitude
  simp only [Nat.cast_one] at h
  exact h witness_requires

#verify_clean requires_inhabited
#verify_clean physical_input
#verify_clean physical_counterexample
#verify_clean identity_fails_at
#verify_clean identity_fails_block

end FormalRV.Audit.Gidney2025.VentContractRegression
