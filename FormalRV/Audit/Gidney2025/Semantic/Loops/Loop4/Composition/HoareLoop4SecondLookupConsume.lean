import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Conditional second lookup of the fourth step

The conditional second lookup consumes the same source row at its actual comparison cube and later record
band. The live flag-readout and first-readout records remain spectators. `input_label` and `output_label` are
the lookup's labels, and `second_lookup_marginal` is the marginal result.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4SecondLookupConsume

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout lk)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepLowering (cmpBase)
open HoareLoop4ComparisonLookup (values lookup_layout)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs)

noncomputable def index (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) : HoareLookupWriters.Index :=
  (bitWord (g7 v tanf sp acc res m1 1) (v "dim"), addr v res, 0)

theorem index_mem (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) : index v tanf sp acc res m1 ∈ HoareLookupWriters.indices (values v) := by
  rw [HoareLookupWriters.mem_indices]
  exact ⟨bitWord_lt _ _, addr_lt v res, Nat.two_pow_pos _⟩

theorem input_owned (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res m1 q : Nat)
    (hq : q ∈ HoareLookupContract.owned (values v) true) :
    g7 v tanf sp acc res m1 1 q =
      HoareLookupWriters.state (values v) (addr v res) 0 q := by
  rw [HoareLookupContract.mem_owned] at hq
  have lh := lookup_layout v h.guard
  have hg := bands v h
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨_, j, hj, rfl⟩
  · rw [HoareLookupWriters.state_address _ lh _ _ _ hj]
    exact g7_addr v tanf sp acc res h m1 1 j hj
  · rw [HoareLookupWriters.state_position _ lh _ _ _ hj]
    change g7 v tanf sp acc res m1 1 (v "accBase" + 3 * j) = Nat.testBit 0 j
    rw [g7_rail0 v tanf sp acc res h m1 1 j hj, Nat.zero_testBit]
  · rw [HoareLookupWriters.state_above _ lh _ _ _ (by omega)]
    exact g7_pp v tanf sp acc res h m1 1 j hj
  · rw [HoareLookupWriters.state_above _ lh _ _ _ (by
      exact ((Nat.le_add_right _ _).trans lh.product_records).trans (Nat.le_add_right _ _))]
    apply g7_rec v tanf sp acc res h m1 1
    change j < lk v at hj
    change tailBase v ≤ tailBase v + j ∧
      tailBase v + j < v "cb" + HoareLoop4Admission.stepSize v
    omega

theorem input_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res m1 q : Nat) (hq : q < v "dim") :
    HoareLookupConsume.familyLabel true (values v) tanf (index v tanf sp acc res m1) q =
      g7 v tanf sp acc res m1 1 q := by
  change HoareLookupWriters.labelIn (values v)
    (bitWord (g7 v tanf sp acc res m1 1) (v "dim")) (addr v res) 0 q = _
  have lh := lookup_layout v h.guard
  by_cases ho : q ∈ HoareLookupContract.owned (values v) true
  · rw [HoareLookupCells.labelIn_owned _ lh _ _ _ _ ho,
      input_owned v h tanf sp acc res m1 q ho]
  · rw [HoareLookupCells.labelIn_spect _ lh _ _ _ _ hq ho]
    exact testBit_bitWord _ _ _ hq

theorem output_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res m1 q : Nat) (hq : q < v "dim") :
    HoareLookupConsume.familyLabel false (values v) tanf (index v tanf sp acc res m1) q =
      g8 v tanf sp acc res m1 q := by
  have lh := lookup_layout v h.guard
  by_cases hp : ∃ j < v "f" + 1, q = v "accBase" + 3 * j
  · obtain ⟨j, hj, rfl⟩ := hp
    change HoareLookupWriters.label (values v) _ _ _
      (values v "posBase" + values v "posStride" * j) = _
    rw [HoareLookupWriters.label_position _ lh _ _ _ _ hj,
      g8_rail0 v tanf sp acc res h m1 j hj]
    change (xorNN (v "f" + 1) 0 (t2 v tanf res)).testBit j = (t2 v tanf res).testBit j
    rw [testBit_xorNN _ _ _ _ hj, Nat.zero_testBit, Bool.false_xor]
  have hpos : ∀ j < v "f" + 1, q ≠ v "accBase" + 3 * j :=
    fun j hj he ↦ hp ⟨j, hj, he⟩
  by_cases hb : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w4"
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ v "w4", q = v "ppBase" + j :=
      ⟨q - v "ppBase", by omega, by omega⟩
    change HoareLookupWriters.label (values v) _ _ _ (values v "ppBase" + j) = _
    rw [HoareLookupWriters.label_pp (values v) _ _ _ j hj,
      g8_off v tanf sp acc res h m1 _ hpos, g7_pp v tanf sp acc res h m1 1 j hj]
  have he := HoareLookupWriters.labelIn_eq_label (values v) lh
    (bitWord (g7 v tanf sp acc res m1 1) (v "dim")) (addr v res) 0
    (xorNN (v "f" + 1) 0 (t2 v tanf res)) q (by
      change q < v "ppBase" ∨ v "ppBase" + 2 ^ v "w4" ≤ q
      omega) hpos
  exact he.symm.trans ((input_label v h tanf sp acc res m1 q hq).trans
    (g8_off v tanf sp acc res h m1 q hpos).symm)

theorem second_lookup_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (acc res : ι → Nat)
    (m1 : Nat) (rs : List Nat)
    (hrs : ∀ q, tailBase v ≤ q → q < tailBase v + lk v → q ∈ rs)
    (C : BaseCom (v "dim"))
    (callee : Block LookupPP.gLookupPPReq gDefs (HoareLookupWriters.fuel F (values v))
      (HoareLookupWriters.argumentCtx c (values v)) (v "dim") C) :
    forgetRest (v "dim") rs (c_eval C (superOf (v "dim") S α
      (fun x ↦ g7 v tanf (sp x) (acc x) (res x) m1 1))) =
      forgetRest (v "dim") rs (superOf (v "dim") S α
        (fun x ↦ g8 v tanf (sp x) (acc x) (res x) m1)) := by
  have hin := superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ input_label v h tanf (sp x) (acc x) (res x) m1 q hq)
  have hout := superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ output_label v h tanf (sp x) (acc x) (res x) m1 q hq)
  rw [← hin, ← hout]
  exact HoareLookupConsume.row_on_family F _ (values v)
    (HoareLookupWriters.argumentCtx_values c (values v)) (lookup_layout v h.guard) tanf ht
    S α (fun x ↦ index v tanf (sp x) (acc x) (res x) m1)
    (fun x _ ↦ index_mem v tanf (sp x) (acc x) (res x) m1) rs hrs C callee

#verify_clean index_mem
#verify_clean input_owned
#verify_clean input_label
#verify_clean output_label
#verify_clean second_lookup_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4SecondLookupConsume
