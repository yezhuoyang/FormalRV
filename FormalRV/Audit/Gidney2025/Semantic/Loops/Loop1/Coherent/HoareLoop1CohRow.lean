import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohWindow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Contract

/-!
# Coherent `gLoop1` row at the lowered parent

This module proves the coherent `gLoop1` row at the lowered parent from its callees' parsed rows alone
(`l1_blockAt`, `l1_block`, `l1_row`). The `assumes` family is the retained family of window-`0` labels;
every window carries the retained family of its labels to the next one (`window_step`, chained by
`trips` over the first windows `upTo`), its records forgotten; after `W1` windows the family is the
`ensures`, whose unnamed wires are exactly those records. The rail value is the source's `pyLoop1`
through the parsed table law (`HoareLoop1Contract.dl_eq_accumulator`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gL1Req)
open HoareDlogTables (Tables)
open HoareLoop1Lowering (iterationCommand)
open HoareLoop1LookupContract (recordStride loop_layout_of_requires)
open HoareLoop1Contract (fuel input output indices amplitude context family_density input_basis
  output_basis input_names_all records_rest context_values context_z context_y context_x0
  mem_indices assumes_shape ensures_shape binders_shape withI withI_values dl_eq_accumulator)

/-- the first `n` windows -/
noncomputable def upTo (v : String → Nat) (aenv : ArrEnv) (n : Nat) : BaseCom (v "dim") :=
  (List.range n).foldl (fun C j ↦ .useq C (iterationCommand v j aenv)) .cskip

theorem upTo_succ (v : String → Nat) (aenv : ArrEnv) (n : Nat) (rho : DensityMat (v "dim")) :
    c_eval (upTo v aenv (n + 1)) rho =
      c_eval (iterationCommand v n aenv) (c_eval (upTo v aenv n) rho) := by
  unfold upTo
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq]

/-- the windows below `n` carry the window-`0` family to the retained window-`n` family -/
theorem trips (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (G : Geo v) (aenv : ArrEnv) {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool)
    (x0 y : ι → Nat) (hsp : ∀ x ∈ S, ∀ q, v "dim" ≤ q → sp x q = false)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    (hin : rho = superOf (v "dim") S a
      (fun x ↦ lab v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) 0)) :
    ∀ n, n ≤ v "W1" → (c_eval (upTo v aenv n) rho).PosSemidef ∧
      forgetRest (v "dim") (allRecs v n) (c_eval (upTo v aenv n) rho) =
        forgetRest (v "dim") (allRecs v n) (superOf (v "dim") S a
          (fun x ↦ lab v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) n))
  | 0, _ => ⟨hpos, by
      show forgetRest (v "dim") [] rho = forgetRest (v "dim") [] _
      rw [hin]⟩
  | n + 1, h => by
    obtain ⟨hp, he⟩ := trips F c v hv G aenv S a sp x0 y hsp rho hpos hin n (by omega)
    rw [upTo_succ]
    exact window_step F c v hv G aenv n (by omega) S a sp x0 y hsp _ hp he

/-- The coherent `gLoop1` row at one binding of its binders. -/
theorem l1_blockAt (F : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, cc.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) cc gL1Req.requires) (T : Tables) (hT : T.At cc) :
    BlockAt gL1Req gDefs (fuel F v) cc (v "dim") (HoareLoop1Lowering.command v aenv) := by
  intro ρ hρ
  have G := geo_of v (loop_layout_of_requires _ cc v hv hr)
  have hcd : v "cb" + v "W1" * recordStride v ≤ v "dim" := G.cb_dim
  set tanf := arrAt aenv "Tanf" with htanf
  -- the input is the window-`0` family
  have hin : ρ = superOf (v "dim") (indices v) (amplitude cc v)
      (fun p ↦ lab v tanf (fun q ↦ p.1.testBit q) p.2.2 p.2.1 0) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [assumes_shape] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (input_names_all (fuel F v) cc v hv G)).mp h'
    rw [e]
    have hd : Ket.toVec gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family input) *
        (Ket.toVec gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family input))ᴴ =
          superOf (v "dim") (indices v) (amplitude cc v)
            (fun p ↦ basisOf gDefs (fuel F v) (context cc p) input (fun _ ↦ false)) :=
      family_density (fuel F v) cc v hv input rfl
    rw [hd]
    exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun p hp ↦
      input_basis (fuel F v) _ v (context_values cc v hv p) G tanf p.1 p.2.1 p.2.2
        (context_z _ _) (context_y _ _) (context_x0 _ _) ((mem_indices v p).mp hp).1)
  have hpos : ρ.PosSemidef := by
    rw [hin, superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hsp : ∀ p ∈ indices v, ∀ q, v "dim" ≤ q → (fun q ↦ p.1.testBit q) q = false := by
    intro p hp q hq
    have hz := ((mem_indices v p).mp hp).1
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hq))
  obtain ⟨_, hfin⟩ := trips F cc v hv G aenv (indices v) (amplitude cc v)
    (fun p q ↦ p.1.testBit q) (fun p ↦ p.2.2) (fun p ↦ p.2.1) hsp ρ hpos hin (v "W1") le_rfl
  -- the `ensures` family is the window-`W1` family
  have hout : Ket.toVec gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family output) *
      (Ket.toVec gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family output))ᴴ =
        superOf (v "dim") (indices v) (amplitude cc v)
          (fun p ↦ lab v tanf (fun q ↦ p.1.testBit q) p.2.2 p.2.1 (v "W1")) := by
    have hd : Ket.toVec gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family output) *
        (Ket.toVec gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family output))ᴴ =
          superOf (v "dim") (indices v) (amplitude cc v)
            (fun p ↦ basisOf gDefs (fuel F v) (context cc p) output (fun _ ↦ false)) :=
      family_density (fuel F v) cc v hv output rfl
    rw [hd]
    refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun p hp ↦ ?_)
    obtain ⟨hz, hy, hx⟩ := (mem_indices v p).mp hp
    exact output_basis F _ v (context_values cc v hv p) G T hT tanf p.1 p.2.1 p.2.2
      (context_z _ _) (context_y _ _) (context_x0 _ _) hz hx
      (dl_eq_accumulator F cc v hv hr aenv ht T hT p.2.1 p.2.2 hy hx (v "W1") le_rfl)
  show postHolds gDefs (fuel F v) cc (v "dim") gL1Req.ensures gL1Req.ensures
    (c_eval (HoareLoop1Lowering.command v aenv) ρ)
  rw [ensures_shape]
  change satisfiesKetStab gDefs (fuel F v) cc (v "dim") (HoareLoop1Contract.family output)
    (c_eval (HoareLoop1Lowering.command v aenv) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hsub := records_rest (fuel F v) cc v hv G
  have hfit : ∀ w ∈ allRecs v (v "W1"), w < v "dim" := fun w hw ↦ by
    have := (mem_allRecs v G _ w).mp hw; omega
  rw [hout, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _)]
  exact congrArg _ hfin

/-- The coherent `gLoop1` row at the lowered parent, from its callees' parsed rows. -/
theorem l1_block (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (T : Tables) (hT : T.At c) :
    Block gL1Req gDefs (fuel F v) c (v "dim") (HoareLoop1Lowering.command v aenv) := by
  unfold Block
  rw [binders_shape]
  intro i _ α hr
  exact l1_blockAt F _ (withI v i) aenv (withI_values c v hv i α)
    (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n) hr T hT

theorem l1_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (T : Tables) (hT : T.At c) :
    SourceRow gL1Req gDefs (fuel F v) c (v "dim") (HoareLoop1Lowering.command v aenv) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (l1_block F c v aenv hv ht T hT)

#verify_clean trips
#verify_clean l1_blockAt
#verify_clean l1_block
#verify_clean l1_row

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
