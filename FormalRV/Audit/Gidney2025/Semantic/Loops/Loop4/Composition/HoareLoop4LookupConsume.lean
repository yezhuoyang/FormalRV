import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# First lookup of the fourth step at its coherent caller family

This module consumes the fourth step's first lookup at its actual coherent caller family, using the supplied
parsed lookup row. Only a retained marginal is concluded (`first_lookup_marginal`); later composition must
prove that the discarded lookup records are not read, and this module does not prove that composition.
`input_label` and `output_label` are the lookup's labels.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LookupConsume

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout lk)
open HoareLoop4Admission (stepSize)
open HoareLoop4LookupContract (values lookup_layout)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs)

noncomputable def index (v : String → Nat) (sp : Nat → Bool) (acc res : Nat) :
    HoareLookupWriters.Index := (bitWord (g1 v sp acc res) (v "dim"), addr v res, 0)

theorem index_mem (v : String → Nat) (sp : Nat → Bool) (acc res : Nat) :
    index v sp acc res ∈ HoareLookupWriters.indices (values v) := by
  rw [HoareLookupWriters.mem_indices]
  exact ⟨bitWord_lt _ _, addr_lt v res, Nat.two_pow_pos _⟩

theorem input_owned (v : String → Nat) (h : Layout v) (sp : Nat → Bool) (acc res q : Nat)
    (hq : q ∈ HoareLookupContract.owned (values v) true) :
    g1 v sp acc res q = HoareLookupWriters.state (values v) (addr v res) 0 q := by
  rw [HoareLookupContract.mem_owned] at hq
  have lh := lookup_layout v h.guard
  obtain ⟨hw, hpa, hap, hpc⟩ := lookup_geo v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨_, j, hj, rfl⟩
  · rw [HoareLookupWriters.state_address _ lh _ _ _ hj]
    exact g1_addr v sp acc res h j hj
  · rw [HoareLookupWriters.state_position _ lh _ _ _ hj]
    change g1 v sp acc res (v "accBase" + 3 * j) = Nat.testBit 0 j
    rw [g1_reg v sp acc res h _ (by change j < v "f" + 1 at hj; omega),
      lab0_rail0 _ _ _ _ j hj, Nat.zero_testBit]
  · rw [HoareLookupWriters.state_above _ lh _ _ _ (by omega)]
    exact g1_pp v sp acc res h j hj
  · rw [HoareLookupWriters.state_above _ lh _ _ _ (by
      change v "ppBase" ≤ v "cb" + j
      exact ((Nat.le_add_right _ _).trans hpc).trans (Nat.le_add_right _ _))]
    apply g1_rec v sp acc res h
    change j < HoareLookupWriters.records (values v) at hj
    change v "cb" ≤ v "cb" + j ∧ v "cb" + j < v "cb" + stepSize v
    change j < lk v at hj
    omega

theorem input_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res q : Nat) (hq : q < v "dim") :
    HoareLookupConsume.familyLabel true (values v) tanf (index v sp acc res) q =
      g1 v sp acc res q := by
  change HoareLookupWriters.labelIn (values v) (bitWord (g1 v sp acc res) (v "dim"))
    (addr v res) 0 q = _
  have lh := lookup_layout v h.guard
  by_cases ho : q ∈ HoareLookupContract.owned (values v) true
  · rw [HoareLookupCells.labelIn_owned _ lh _ _ _ _ ho, input_owned v h sp acc res q ho]
  · rw [HoareLookupCells.labelIn_spect _ lh _ _ _ _ hq ho]
    exact testBit_bitWord _ _ _ hq

theorem output_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res q : Nat) (hq : q < v "dim") :
    HoareLookupConsume.familyLabel false (values v) tanf (index v sp acc res) q =
      g2 v tanf sp acc res q := by
  have lh := lookup_layout v h.guard
  by_cases hp : ∃ j < v "f" + 1, q = v "accBase" + 3 * j
  · obtain ⟨j, hj, rfl⟩ := hp
    change HoareLookupWriters.label (values v) _ _ _
      (values v "posBase" + values v "posStride" * j) = _
    rw [HoareLookupWriters.label_position _ lh _ _ _ _ hj,
      g2_rail0 v tanf sp acc res h j hj]
    change (xorNN (v "f" + 1) 0 (t1 v tanf res)).testBit j = (t1 v tanf res).testBit j
    rw [testBit_xorNN _ _ _ _ hj, Nat.zero_testBit, Bool.false_xor]
  have hpos : ∀ j < v "f" + 1, q ≠ v "accBase" + 3 * j :=
    fun j hj he ↦ hp ⟨j, hj, he⟩
  by_cases hb : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w4"
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ v "w4", q = v "ppBase" + j :=
      ⟨q - v "ppBase", by omega, by omega⟩
    change HoareLookupWriters.label (values v) _ _ _ (values v "ppBase" + j) = _
    rw [HoareLookupWriters.label_pp (values v) _ _ _ j hj,
      g2_pp v tanf sp acc res h j hj]
  have he := HoareLookupWriters.labelIn_eq_label (values v) lh
    (bitWord (g1 v sp acc res) (v "dim")) (addr v res) 0
    (xorNN (v "f" + 1) 0 (AnfFold.anfFoldN tanf (v "w4") (v "f" + 1)
      (v "tOff") (addr v res) (2 ^ v "w4"))) q (by
        change q < v "ppBase" ∨ v "ppBase" + 2 ^ v "w4" ≤ q
        omega) hpos
  exact he.symm.trans ((input_label v h tanf sp acc res q hq).trans
    (g2_off v tanf sp acc res h q hpos).symm)

/-- The first lookup's actual caller labels obtain their marginal through the callee row. -/
theorem first_lookup_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (acc res : ι → Nat)
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < v "cb" + lk v → q ∈ rs)
    (C : BaseCom (v "dim"))
    (callee : Block LookupPP.gLookupPPReq gDefs (HoareLookupWriters.fuel F (values v))
      (HoareLookupWriters.argumentCtx c (values v)) (v "dim") C) :
    forgetRest (v "dim") rs
        (c_eval C (superOf (v "dim") S α (fun x ↦ g1 v (sp x) (acc x) (res x)))) =
      forgetRest (v "dim") rs
        (superOf (v "dim") S α (fun x ↦ g2 v tanf (sp x) (acc x) (res x))) := by
  have hin := superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ input_label v h tanf (sp x) (acc x) (res x) q hq)
  have hout := superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ output_label v h tanf (sp x) (acc x) (res x) q hq)
  rw [← hin, ← hout]
  exact HoareLookupConsume.row_on_family F _ (values v)
    (HoareLookupWriters.argumentCtx_values c (values v)) (lookup_layout v h.guard) tanf ht
    S α (fun x ↦ index v (sp x) (acc x) (res x))
    (fun x _ ↦ index_mem v (sp x) (acc x) (res x)) rs hrs C callee

#verify_clean index_mem
#verify_clean input_owned
#verify_clean input_label
#verify_clean output_label
#verify_clean first_lookup_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4LookupConsume
