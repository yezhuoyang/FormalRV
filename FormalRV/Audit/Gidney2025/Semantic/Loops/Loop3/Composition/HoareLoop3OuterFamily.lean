import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CleanupCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InnerFamilyStep
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2OuterInvariant
import FormalRV.QParamSpec.Hoare.Record.RecordPackedSequence
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.Loop3SavedRecordOrder
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.Loop3SavedRecordSource

/-!
# Outer third-loop families, record geometry and phase products

This module keeps source interfaces, geometry and label algebra for the third loop's outer family.
`HoareLoop3RoundFamily` and `HoareLoop3OuterFamily` define the round and outer families (`evolve`), prove that
every chronological reading satisfies the next round's cell admission (`admitted`) and that no branch is
normalized (`weight_succ`), and identify the executed record list with the source's packed record band up to
permutation (`records_chronological`, `records_perm_selected`). `HoareLoop3RoundGeometry` and
`HoareLoop3OuterGeometry` place the records, and `HoareLoop3InnerPhaseProduct` and
`HoareLoop3OuterPhaseProduct` show that the family's `coefficient` carries every inner borrow sign and every
helper-readout sign. It contains no caller proof that uses a callee body or callee-body locality, and none of
the semantic claims that depended on such proofs; the composition is to be rebuilt through parsed
pre/postconditions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RoundFamily

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3A2InnerInvariant (accumulator)
open HoareDlogTables (Tables)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3InnerState (inner)
open HoareLoop3InnerFamilyStep (weight)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

noncomputable def evolve (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (u : Nat)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (m n : Nat) : (I → ℂ) × (I → Nat → Bool) :=
  let previous := HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x
    (fun i ↦ residue T v u (x i)) a f (v "W3b") m
  ((fun i ↦ previous.1 i * ReadoutGraphFamily.sign (v "ell" + 1) n (residue T v u (x i))),
    fun i ↦ HoareLoop3CleanupLabels.cleaned v (u + 2) n (previous.2 i))

theorem residue_word (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires) (T : Tables) (hT : T.At c)
    (u x : Nat) :
    residue T v u x < 2 ^ (v "ell" + 1) := by
  have h := HoareLoop3Layout.layout_of_requires _ c v hv hr
  have hF : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hm := HoareLoop3TableAgreement.modulus_facts (fuel F v - 2) c v hv T hT (by rwa [← hF])
  have hrmod : residue T v u x < v "modulus" :=
    Nat.mod_lt _ (by have := h.modulus_pos; omega)
  exact (hrmod.trans_le hm.2).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem final_accumulator (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires) (T : Tables) (hT : T.At c)
    (u x : Nat) :
    accumulator T v (u + 2) (v "W3b") x (residue T v u x) = residue T v (u + 1) x := by
  have h := HoareLoop3Layout.layout_of_requires _ c v hv hr
  have hF : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hm := HoareLoop3TableAgreement.modulus_facts (fuel F v - 2) c v hv T hT (by rwa [← hF])
  have hrmod : residue T v u x < v "modulus" :=
    Nat.mod_lt _ (by have := h.modulus_pos; omega)
  have hend : residue T v u x % 2 ^ (v "W3b" * v "w3") = residue T v u x :=
    Nat.mod_eq_of_lt ((hrmod.trans_le hm.2).trans_le
      (Nat.pow_le_pow_right (by decide) h.covers_residue))
  rw [accumulator, hend]
  exact HoareLoop3A2OuterInvariant.residue_succ T v u x

/-- Every reading of both executed loops supplies the next outer child's entire input. -/
theorem admitted (F Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u : Nat) (hu : u < v "W3a" - 2) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (hf : ∀ i ∈ S, ∀ p ∈ inner v (u + 2) 0 (x i) (residue T v u (x i)) 0,
      f i p.1 = p.2) (m n : Nat) :
    ∀ i ∈ S, ∀ p ∈ inner v (u + 1 + 2) 0 (x i) (residue T v (u + 1) (x i)) 0,
      (evolve T Q c v u S x a f m n).2 i p.1 = p.2 := by
  have h := HoareLoop3Layout.layout_of_requires _ c v hv hr
  have hi := HoareLoop3InnerFamily.admitted F Q c v hv hr aenv ht T hT u hu S x
    (fun i ↦ residue T v u (x i)) a f (fun i _ ↦ residue_word F c v hv hr T hT u (x i))
    hf (v "W3b") (Nat.le_refl _) m
  intro i his
  have hc := HoareLoop3CleanupHandoff.cleaned_inner v h (u + 2) (by omega) (by omega)
    (x i) (residue T v u (x i)) (accumulator T v (u + 2) (v "W3b") (x i) (residue T v u (x i)))
    n ((HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x
      (fun i ↦ residue T v u (x i)) a f (v "W3b") m).2 i) (hi i his)
  have hjnext : u + 2 + 1 = u + 1 + 2 := by omega
  rw [final_accumulator F c v hv hr T hT, hjnext] at hc
  exact hc

theorem weight_product (v : String → Nat) (p : ℂ) :
    p * weight (v "W3b") * weight (v "ell" + 1) =
      p * weight (v "W3b" + (v "ell" + 1)) := by
  simp only [weight, pow_add, mul_assoc]

theorem selected_family (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (u : Nat)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (m : Nat) (n : Fin (2 ^ (v "ell" + 1))) (p : ℂ) :
    (p * weight (v "W3b") * weight (v "ell" + 1)) •
        HoareLoop3CleanupSelection.branchFamily v (u + 2) S
          (HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x
            (fun i ↦ residue T v u (x i)) a f (v "W3b") m).1
          (HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x
            (fun i ↦ residue T v u (x i)) a f (v "W3b") m).2 x (residue T v u) n =
      (p * weight (v "W3b" + (v "ell" + 1))) • superOf (v "dim") S
        (evolve T Q c v u S x a f m n.val).1 (evolve T Q c v u S x a f m n.val).2 := by
  rw [weight_product]
  rfl

#verify_clean residue_word
#verify_clean final_accumulator
#verify_clean admitted
#verify_clean weight_product
#verify_clean selected_family

end FormalRV.Audit.Gidney2025.HoareLoop3RoundFamily

namespace FormalRV.Audit.Gidney2025.HoareLoop3RoundGeometry

open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareLoop3Layout (Layout stepBase slot localEnd)
open HoareLoop3RoundCalls (recordBase record_geometry)
open HoareLoop3InnerFamilyStep (records)
open HoareLoop3InnerMarginal (usedScratch used_before)

def helperRecords (v : String → Nat) (j : Nat) : List Nat :=
  strideWires (recordBase v j) 1 (v "ell" + 1)

def roundRecords (v : String → Nat) (j : Nat) : List Nat :=
  records v j (v "W3b") ++ helperRecords v j

theorem helper_length (v : String → Nat) (j : Nat) :
    (helperRecords v j).length = v "ell" + 1 := by
  simp [helperRecords, strideWires]

theorem round_length (v : String → Nat) (j : Nat) :
    (roundRecords v j).length = v "W3b" + (v "ell" + 1) := by
  simp only [roundRecords, List.length_append, HoareLoop3InnerFamilyStep.records_length,
    helper_length]

theorem helper_fit (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") :
    ∀ q ∈ helperRecords v j, q < v "dim" := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := (mem_strideWires_one _ _ _).mp hq
  have hb := (record_geometry v h j hj0 hj).2
  have hl := h.local_fit; have hr := h.records_fit
  omega

theorem local_cleanup_outside (v : String → Nat) (j q : Nat)
    (hlo : v "cb" ≤ q) (hhi : q < recordBase v j) :
    HoareLoop3CleanupFrame.Outside v j q := by
  exact ⟨hlo, by intro k hk; omega⟩

theorem used_cleanup_outside (v : String → Nat) (j : Nat) :
    ∀ q ∈ usedScratch v j (v "W3b"), HoareLoop3CleanupFrame.Outside v j q := by
  intro q hq
  obtain ⟨hlo, hhi⟩ := used_before v j (v "W3b") q hq
  exact local_cleanup_outside v j q hlo hhi

theorem wrap_cleanup_outside (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") :
    ∀ q ∈ records v j (v "W3b"), HoareLoop3CleanupFrame.Outside v j q := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk := List.mem_range.mp hk
  have hb := record_geometry v h j hj0 hj
  have hs : localEnd v ≤ slot v j k :=
    (HoareLoop3Layout.step_records v h j k hj0 hj hk).2.2.1
  exact ⟨by omega, by intro t ht; omega⟩

theorem used_and_before_outside (v : String → Nat) (j : Nat) (before : List Nat)
    (ho : ∀ q ∈ before, HoareLoop3CleanupFrame.Outside v j q) :
    ∀ q ∈ usedScratch v j (v "W3b") ++ before,
      HoareLoop3CleanupFrame.Outside v j q := by
  intro q hq
  exact (List.mem_append.mp hq).elim (used_cleanup_outside v j q) (ho q)

#verify_clean helper_length
#verify_clean round_length
#verify_clean helper_fit
#verify_clean local_cleanup_outside
#verify_clean used_cleanup_outside
#verify_clean wrap_cleanup_outside
#verify_clean used_and_before_outside

end FormalRV.Audit.Gidney2025.HoareLoop3RoundGeometry

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterFamily

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3InnerState (inner)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3InnerFamilyStep (weight)
open HoareLoop3RoundGeometry (roundRecords round_length)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

def width (v : String → Nat) : Nat := v "W3b" + (v "ell" + 1)

def records (v : String → Nat) : Nat → List Nat
  | 0 => []
  | u + 1 => records v u ++ roundRecords v (u + 2)

def scratch (v : String → Nat) : Nat → List Nat
  | 0 => []
  | u + 1 => HoareLoop3InnerMarginal.usedScratch v (u + 2) (v "W3b") ++ scratch v u

noncomputable def evolve (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) :
    Nat → Nat → (I → ℂ) × (I → Nat → Bool)
  | 0, _ => (a, f)
  | u + 1, m =>
    let previous := evolve T Q c v S x a f u (m % 2 ^ (u * width v))
    let reading := m / 2 ^ (u * width v)
    HoareLoop3RoundFamily.evolve T Q c v u S x previous.1 previous.2
      (reading % 2 ^ v "W3b") (reading / 2 ^ v "W3b")

theorem records_length (v : String → Nat) (u : Nat) :
    (records v u).length = u * width v := by
  induction u with
  | zero => simp only [records, List.length_nil, Nat.zero_mul]
  | succ u ih =>
    simp only [records, List.length_append, ih, round_length, width, Nat.succ_mul]

theorem records_fit (v : String → Nat) (h : HoareLoop3Layout.Layout v)
    (u : Nat) (hu : u ≤ v "W3a" - 2) : ∀ q ∈ records v u, q < v "dim" := by
  induction u with
  | zero => simp [records]
  | succ u ih =>
    intro q hq
    rcases List.mem_append.mp hq with hold | hnew
    · exact ih (by omega) q hold
    · rcases List.mem_append.mp hnew with hwrap | hhelper
      · exact HoareLoop3InnerFamilyStep.records_fit v h (u + 2) (v "W3b")
          (by omega) (by omega) (Nat.le_refl _) q hwrap
      · exact HoareLoop3RoundGeometry.helper_fit v h (u + 2) (by omega) (by omega) q hhelper

theorem evolve_succ (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (u m n : Nat) (hm : m < 2 ^ (u * width v)) :
    evolve T Q c v S x a f (u + 1) (m + 2 ^ (u * width v) * n) =
      HoareLoop3RoundFamily.evolve T Q c v u S x
        (evolve T Q c v S x a f u m).1 (evolve T Q c v S x a f u m).2
        (n % 2 ^ v "W3b") (n / 2 ^ v "W3b") := by
  rw [evolve, FormalRV.Audit.Gidney2025.HoareCompareCoherent.pack_mod _ _ _ hm,
    HoareLoop3InnerFamilyStep.reading_high _ _ _ hm]

/-- Every chronological reading satisfies the next round's actual cell admission. -/
theorem admitted (F Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (hf : ∀ i ∈ S, ∀ p ∈ inner v 2 0 (x i) (residue T v 0 (x i)) 0, f i p.1 = p.2)
    (u : Nat) (hu : u ≤ v "W3a" - 2) (m : Nat) :
    ∀ i ∈ S, ∀ p ∈ inner v (u + 2) 0 (x i) (residue T v u (x i)) 0,
      (evolve T Q c v S x a f u m).2 i p.1 = p.2 := by
  induction u generalizing m with
  | zero => exact hf
  | succ u ih =>
    exact HoareLoop3RoundFamily.admitted F Q c v hv hr aenv ht T hT u (by omega) S x
      (evolve T Q c v S x a f u (m % 2 ^ (u * width v))).1
      (evolve T Q c v S x a f u (m % 2 ^ (u * width v))).2
      (ih (by omega) _) _ _

/-- No branch is normalized: each round contributes all its measurement factors. -/
theorem weight_succ (v : String → Nat) (u : Nat) :
    weight (u * width v) * weight (width v) = weight ((u + 1) * width v) := by
  simp only [weight, Nat.add_mul, Nat.one_mul, pow_add]

theorem selected_succ (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (u m n : Nat) (hm : m < 2 ^ (u * width v)) :
    (weight (u * width v) * weight (width v)) • superOf (v "dim") S
        (HoareLoop3RoundFamily.evolve T Q c v u S x
          (evolve T Q c v S x a f u m).1 (evolve T Q c v S x a f u m).2
          (n % 2 ^ v "W3b") (n / 2 ^ v "W3b")).1
        (HoareLoop3RoundFamily.evolve T Q c v u S x
          (evolve T Q c v S x a f u m).1 (evolve T Q c v S x a f u m).2
          (n % 2 ^ v "W3b") (n / 2 ^ v "W3b")).2 =
      weight ((u + 1) * width v) • superOf (v "dim") S
        (evolve T Q c v S x a f (u + 1) (m + 2 ^ (u * width v) * n)).1
        (evolve T Q c v S x a f (u + 1) (m + 2 ^ (u * width v) * n)).2 := by
  rw [weight_succ, evolve_succ T Q c v S x a f u m n hm]

#verify_clean records_length
#verify_clean records_fit
#verify_clean evolve_succ
#verify_clean admitted
#verify_clean weight_succ
#verify_clean selected_succ

end FormalRV.Audit.Gidney2025.HoareLoop3OuterFamily

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterFamily

open FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (firstSize roundSize stepSize stepBase slot)
open HoareLoop3RoundGeometry (roundRecords helperRecords)
open Loop3SavedRecordLayout (chronological)

/-- Identify the executed record list with the already verified chronological layout. -/
theorem records_chronological (v : String → Nat) (u : Nat) :
    records v u = chronological u (v "W3b") (v "ell" + 1)
      (roundSize v) (v "cb" + firstSize v) (v "recBase") := by
  have hp : roundSize v - (v "ell" + 1) = v "W3b" * stepSize v := by
    unfold roundSize
    omega
  induction u with
  | zero => simp only [records, chronological, List.range_zero, List.flatMap_nil]
  | succ u ih =>
    rw [records, chronological, List.range_succ (n := u), List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih]
    congr 1
    simp only [roundRecords, HoareLoop3InnerFamilyStep.records, helperRecords,
      strideWires, HoareLoop3RoundCalls.recordBase, stepBase,
      Nat.add_sub_cancel, Nat.one_mul, hp]
    congr 1

/-- The coherent proof's records are a permutation of the source's packed record band. -/
theorem records_perm_selected (v : String → Nat) :
    (records v (v "W3a" - 2)).Perm (Loop3SavedRecordSource.selected v) := by
  rw [records_chronological]
  exact Loop3SavedRecordLayout.chronological_perm _ _ _ _ _ _

theorem records_nodup (v : String → Nat) (h : HoareLoop3Layout.Layout v) :
    (records v (v "W3a" - 2)).Nodup :=
  (records_perm_selected v).nodup_iff.mpr
    (Loop3SavedRecordSource.selected_properties v h).2.1

#verify_clean records_chronological
#verify_clean records_perm_selected
#verify_clean records_nodup

end FormalRV.Audit.Gidney2025.HoareLoop3OuterFamily

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterGeometry

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (Layout values stepBase stepSize roundSize localEnd slot)
open HoareLoop3OuterFamily (records scratch)
open HoareLoop3RoundGeometry (roundRecords helperRecords)
open HoareLoop3RoundCalls (recordBase)

def Before (v : String → Nat) (u q : Nat) : Prop :=
  (v "cb" ≤ q ∧ q < stepBase v (u + 2) 0) ∨
    (localEnd v ≤ q ∧ q < slot v (u + 2) 0)

theorem step_base_mono (v : String → Nat) (u k : Nat) :
    stepBase v (u + 2) 0 ≤ stepBase v (u + 2) k := by
  simp only [stepBase, Nat.zero_mul, Nat.add_zero]
  omega

theorem next_bounds (v : String → Nat) (u : Nat) :
    stepBase v (u + 2) 0 ≤ stepBase v (u + 1 + 2) 0 ∧
      slot v (u + 2) 0 ≤ slot v (u + 1 + 2) 0 := by
  simp only [stepBase, slot, Nat.add_sub_cancel, Nat.zero_mul, Nat.add_zero,
    Nat.add_mul, Nat.one_mul]
  constructor <;> omega

theorem before_mono (v : String → Nat) (u q : Nat) (hq : Before v u q) :
    Before v (u + 1) q := by
  obtain ⟨hb, hs⟩ := next_bounds v u
  exact hq.elim (fun h ↦ Or.inl ⟨h.1, h.2.trans_le hb⟩)
    (fun h ↦ Or.inr ⟨h.1, h.2.trans_le hs⟩)

theorem round_before (v : String → Nat) (h : Layout v) (u : Nat)
    (hu : u < v "W3a" - 2) :
    ∀ q ∈ roundRecords v (u + 2), Before v (u + 1) q := by
  intro q hq
  rcases List.mem_append.mp hq with hw | hh
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have hk := List.mem_range.mp hk
    have hs := (HoareLoop3Layout.step_records v h (u + 2) k
      (by omega) (by omega) hk).2.2.1
    refine Or.inr ⟨hs, ?_⟩
    simp only [slot, Nat.add_sub_cancel, Nat.zero_mul, Nat.add_zero,
      Nat.add_mul, Nat.one_mul]
    omega
  · obtain ⟨k, hk, rfl⟩ := (mem_strideWires_one _ _ _).mp hh
    have hb := (HoareLoop3RoundCalls.record_geometry v h (u + 2)
      (by omega) (by omega)).1
    have he := (HoareLoop3RoundCalls.record_partition v (u + 2) (by omega)).1
    have hj : u + 2 + 1 = u + 1 + 2 := by omega
    rw [hj] at he
    exact Or.inl ⟨by omega, by omega⟩

theorem records_before (v : String → Nat) (h : Layout v) (u : Nat)
    (hu : u ≤ v "W3a" - 2) : ∀ q ∈ records v u, Before v u q := by
  induction u with
  | zero => simp [records]
  | succ u ih =>
    intro q hq
    rcases List.mem_append.mp hq with hold | hnew
    · exact before_mono v u q (ih (by omega) q hold)
    · exact round_before v h u (by omega) q hnew

theorem scratch_before (v : String → Nat) (u : Nat) :
    ∀ q ∈ scratch v u, v "cb" ≤ q ∧ q < stepBase v (u + 2) 0 := by
  induction u with
  | zero => simp [scratch]
  | succ u ih =>
    intro q hq
    rcases List.mem_append.mp hq with hnew | hold
    · obtain ⟨hlo, hhi⟩ := HoareLoop3InnerMarginal.used_before v (u + 2) (v "W3b") q hnew
      have he := (HoareLoop3RoundCalls.record_partition v (u + 2) (by omega)).1
      have hj : u + 2 + 1 = u + 1 + 2 := by omega
      rw [hj] at he
      change q < recordBase v (u + 2) at hhi
      exact ⟨hlo, by omega⟩
    · obtain ⟨hlo, hhi⟩ := ih q hold
      exact ⟨hlo, hhi.trans_le (next_bounds v u).1⟩

theorem before_cleanup (v : String → Nat) (h : Layout v) (u q : Nat)
    (hu : u < v "W3a" - 2) (hq : Before v u q) :
    HoareLoop3CleanupFrame.Outside v (u + 2) q := by
  have hb := HoareLoop3RoundCalls.record_geometry v h (u + 2) (by omega) (by omega)
  have hs := step_base_mono v u (v "W3b")
  rcases hq with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact HoareLoop3RoundGeometry.local_cleanup_outside v (u + 2) q hlo (hhi.trans_le hs)
  · exact ⟨by omega, by intro k hk; omega⟩

theorem before_inner (v : String → Nat) (h : Layout v) (u k q : Nat)
    (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (hs : HoareLoop3LookupContract.StepLayout (values v (u + 2) k))
    (hq : Before v u q) : HoareLoop3A2Frame.Outside (values v (u + 2) k) q := by
  obtain ⟨hbase, hend, hslot, _⟩ := HoareLoop3Layout.step_records v h (u + 2) k
    (by omega) (by omega) hk
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hlo : v "cb" ≤ q := by
    rcases hq with hh | hh
    · exact hh.1
    · have hb := (HoareLoop3RoundCalls.record_geometry v h (u + 2)
        (by omega) (by omega))
      omega
  have hpcb : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  refine ⟨Or.inr (by change v "helpBase" + 3 * (v "ell" + 2) ≤ q; omega),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hc := HoareLoop3CoherentCopies.control_before (values v (u + 2) k) hs true i hi
    change v "dlogBase" + 3 * ((u + 2) * v "w3") + 1 + 3 * i < v "addrBase" at hc
    change q ≠ v "dlogBase" + 3 * ((u + 2) * v "w3") + 1 + 3 * i
    omega
  · intro i hi
    have hc := HoareLoop3CoherentCopies.control_before (values v (u + 2) k) hs false i hi
    change v "resBase" + 3 * (k * v "w3") + 1 + 3 * i < v "addrBase" at hc
    change q ≠ v "resBase" + 3 * (k * v "w3") + 1 + 3 * i
    omega
  · intro i hi
    change i < 2 * v "w3" at hi
    change q ≠ v "addrBase" + i
    omega
  · intro i hi
    change i < 2 ^ (2 * v "w3") at hi
    change q ≠ v "ppBase" + i
    omega
  · change q < stepBase v (u + 2) k ∨ stepBase v (u + 2) k + stepSize v ≤ q
    exact hq.elim (fun hb ↦ Or.inl (hb.2.trans_le (step_base_mono v u k)))
      (fun hb ↦ Or.inr (hend.trans hb.1))
  · change q ≠ slot v (u + 2) k
    rcases hq with hb | hb
    · have hm := step_base_mono v u k
      omega
    · have hm : slot v (u + 2) 0 ≤ slot v (u + 2) k := by unfold slot; omega
      omega


#verify_clean step_base_mono
#verify_clean next_bounds
#verify_clean before_mono
#verify_clean round_before
#verify_clean records_before
#verify_clean scratch_before
#verify_clean before_cleanup
#verify_clean before_inner

end FormalRV.Audit.Gidney2025.HoareLoop3OuterGeometry

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerPhaseProduct

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec
open HoareLoop3A2InnerInvariant (accumulator)
open HoareDlogTables (Tables)

def digit (m offset size : Nat) : Nat := m / 2 ^ offset % 2 ^ size

theorem digit_prefix (m total offset size : Nat) (h : offset + size ≤ total) :
    digit (m % 2 ^ total) offset size = digit m offset size := by
  have ht : total = offset + (total - offset) := by omega
  unfold digit
  rw [ht, pow_add, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

theorem top_digit (m offset size : Nat) (h : m < 2 ^ (offset + size)) :
    digit m offset size = m / 2 ^ offset := by
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ offset)).mpr
  simpa only [pow_add, Nat.mul_comm] using! h

noncomputable def phase (T : Tables) (v : String → Nat) (j k x r m : Nat) : ℂ :=
  ∏ t ∈ Finset.range k, (-1 : ℂ) ^
    (digit m t 1 * HoareLoop3CoherentArithmetic.borrow T v j t x r (accumulator T v j t x r))

theorem phase_prefix (T : Tables) (v : String → Nat) (j k total x r m : Nat) (h : k ≤ total) :
    phase T v j k x r (m % 2 ^ total) = phase T v j k x r m := by
  apply Finset.prod_congr rfl
  intro t ht
  rw [digit_prefix m total t 1 (by have := Finset.mem_range.mp ht; omega)]

/-- This identity retains relative phase for every label and every admissible reading. -/
theorem coefficient (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j : Nat) {I : Type}
    (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (k m : Nat) (hm : m < 2 ^ k) (i : I) :
    (HoareLoop3InnerFamily.evolve T Q c v j S x r a f k m).1 i =
      a i * phase T v j k (x i) (r i) m := by
  induction k generalizing m with
  | zero => simp [HoareLoop3InnerFamily.evolve, phase]
  | succ k ih =>
    change (HoareLoop3InnerFamily.evolve T Q c v j S x r a f k (m % 2 ^ k)).1 i *
      (-1 : ℂ) ^ (m / 2 ^ k * HoareLoop3CoherentArithmetic.borrow T v j k
        (x i) (r i) (accumulator T v j k (x i) (r i))) = _
    rw [ih _ (Nat.mod_lt _ (by positivity)), phase_prefix T v j k k _ _ m (Nat.le_refl k)]
    simp only [phase, Finset.prod_range_succ, top_digit m k 1 hm, mul_assoc]

#verify_clean digit_prefix
#verify_clean top_digit
#verify_clean phase_prefix
#verify_clean coefficient

end FormalRV.Audit.Gidney2025.HoareLoop3InnerPhaseProduct

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterPhaseProduct

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec
open HoareLoop3A2OuterInvariant (residue)
open HoareDlogTables (Tables)
open HoareLoop3InnerPhaseProduct (digit digit_prefix top_digit)
open HoareLoop3OuterFamily (width)

noncomputable def roundPhase (T : Tables) (v : String → Nat) (u x m : Nat) : ℂ :=
  HoareLoop3InnerPhaseProduct.phase T v (u + 2) (v "W3b") x (residue T v u x)
      (m % 2 ^ v "W3b") *
    ReadoutGraphFamily.sign (v "ell" + 1) (m / 2 ^ v "W3b") (residue T v u x)

noncomputable def phase (T : Tables) (v : String → Nat) (u x m : Nat) : ℂ :=
  ∏ t ∈ Finset.range u, roundPhase T v t x (digit m (t * width v) (width v))

theorem phase_prefix (T : Tables) (v : String → Nat) (u total x m : Nat) (h : u ≤ total) :
    phase T v u x (m % 2 ^ (total * width v)) = phase T v u x m := by
  apply Finset.prod_congr rfl
  intro t ht
  have ht' : t + 1 ≤ total := by have := Finset.mem_range.mp ht; omega
  have hb := Nat.mul_le_mul_right (width v) ht'
  rw [digit_prefix m (total * width v) (t * width v) (width v) (by
    simpa only [Nat.add_mul, Nat.one_mul] using! hb)]

theorem round_coefficient (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (u : Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) (m : Nat) (i : I) :
    (HoareLoop3RoundFamily.evolve T Q c v u S x a f
        (m % 2 ^ v "W3b") (m / 2 ^ v "W3b")).1 i = a i * roundPhase T v u (x i) m := by
  change (HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x (fun i ↦ residue T v u (x i))
      a f (v "W3b") (m % 2 ^ v "W3b")).1 i *
    ReadoutGraphFamily.sign (v "ell" + 1) (m / 2 ^ v "W3b") (residue T v u (x i)) = _
  rw [HoareLoop3InnerPhaseProduct.coefficient T Q c v (u + 2) S x
    (fun i ↦ residue T v u (x i)) a f _ _ (Nat.mod_lt _ (by positivity)) i]
  exact mul_assoc _ _ _

/-- The actual outer family carries every inner borrow sign and every helper-readout sign. -/
theorem coefficient (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (u m : Nat) (hm : m < 2 ^ (u * width v)) (i : I) :
    (HoareLoop3OuterFamily.evolve T Q c v S x a f u m).1 i = a i * phase T v u (x i) m := by
  induction u generalizing m with
  | zero => simp [HoareLoop3OuterFamily.evolve, phase]
  | succ u ih =>
    change (HoareLoop3RoundFamily.evolve T Q c v u S x
      (HoareLoop3OuterFamily.evolve T Q c v S x a f u (m % 2 ^ (u * width v))).1
      (HoareLoop3OuterFamily.evolve T Q c v S x a f u (m % 2 ^ (u * width v))).2
      (m / 2 ^ (u * width v) % 2 ^ v "W3b")
      (m / 2 ^ (u * width v) / 2 ^ v "W3b")).1 i = _
    rw [round_coefficient T Q c v u S x _ _ _ i,
      ih _ (Nat.mod_lt _ (by positivity)), phase_prefix T v u u _ m (Nat.le_refl u)]
    have hm' : m < 2 ^ (u * width v + width v) := by
      simpa only [Nat.add_mul, Nat.one_mul] using! hm
    simp only [phase, Finset.prod_range_succ, top_digit m (u * width v) (width v) hm',
      mul_assoc]

#verify_clean phase_prefix
#verify_clean round_coefficient
#verify_clean coefficient

end FormalRV.Audit.Gidney2025.HoareLoop3OuterPhaseProduct
