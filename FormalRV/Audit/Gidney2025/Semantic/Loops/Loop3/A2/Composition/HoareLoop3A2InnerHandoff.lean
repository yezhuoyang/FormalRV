import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3InnerState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Frame

/-!
# Inner third-loop handoff: kept cells and future records

This module supplies the geometry and label algebra of the inner third-loop handoff: the stable cells
`kept` outside an inner call's rider and their partition (`stable_partition`, `kept_outside`), the
future records and their fit (`future_fit`, `future_next`, `future_outside`, `records_in_future`), and
the child's input cells (`child_input`, `inner_fit`). Caller proofs that use a callee body or callee-body
locality are not part of this module; the composition is to be rebuilt through parsed
pre/postconditions (see the semantic gap map).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2InnerHandoff

open scoped Classical
open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (Layout values stepBase stepSize slot localEnd)
open HoareLoop3InnerState
open HoareLoop3InitFrame (zeros mem_zeros)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Frame (Outside)
open HoareLoop3State (state data rider records)
open HoareLoop1CopyCells (wordCells)
open ResourceProof (gDefs)
open HoareLoop3A2Calls (candidate)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

noncomputable def kept (v : String → Nat) (j k x r : Nat) :=
  (stable v x r).filter (fun p ↦ p.1 ∉
    (rider (values v j k) (window (v "w3") j x) (window (v "w3") k r) 0).map Prod.fst)

theorem stable_partition (v : String → Nat) (h : Layout v) (j k x r : Nat)
    (hj : j < v "W3a") (hk : k < v "W3b") (hr : r < 2 ^ (v "ell" + 1)) :
    ∀ p ∈ stable v x r, p ∈ rider (values v j k)
      (window (v "w3") j x) (window (v "w3") k r) 0 ∨ p ∈ kept v j k x r := by
  intro p hp
  by_cases hm : p.1 ∈ (rider (values v j k)
    (window (v "w3") j x) (window (v "w3") k r) 0).map Prod.fst
  · obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    have hb := stable_consistent v h x r q (rider_subset v h j k x r hj hk hr q hq) p hp he
    exact Or.inl (by rwa [← Prod.ext he hb])
  · exact Or.inr (List.mem_filter.mpr ⟨hp, by simpa using hm⟩)

theorem kept_outside (v : String → Nat) (h : Layout v) (j k x r : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b") :
    ∀ p ∈ kept v j k x r, Outside (values v j k) p.1 := by
  obtain ⟨hbase, hlocal, hslot, _⟩ := HoareLoop3Layout.step_records v h j k hj0 hj hk
  intro p hp
  have hg := stable_geometry v h x r p (List.mem_filter.mp hp).1
  have hh := h.helper_address
  have hn := of_decide_eq_true (List.mem_filter.mp hp).2
  simp only [rider, HoareLoop3State.registers, HoareLoop3State.controls,
    HoareLoop3State.address, HoareLoop3State.products, wordCells, zeroBandCells,
    List.map_append, List.map_map, Function.comp_def, List.mem_append,
    List.mem_map, List.mem_range, Nat.one_mul, not_or, not_exists, not_and] at hn
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl (by change p.1 < stepBase v j k; omega), ?_⟩
  · change p.1 < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ p.1
    omega
  · exact fun i hi he ↦ hn.1.1.1 i hi he.symm
  · exact fun i hi he ↦ hn.1.1.2 i hi he.symm
  · exact fun i hi he ↦ hn.1.2 i hi he.symm
  · exact fun i hi he ↦ hn.2 i hi he.symm
  · change p.1 ≠ slot v j k; omega

theorem future_fit (v : String → Nat) (h : Layout v) (j k : Nat) :
    ∀ p ∈ future v j k, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ((mem_zeros _ _ _).mp hp).2.1.trans_le (h.local_fit.trans h.records_fit)
  · exact ((mem_zeros _ _ _).mp hp).2.1.trans_le (h.persistent_fit.trans h.records_fit)

theorem future_next (v : String → Nat) (j k : Nat) :
    ∀ p ∈ future v j (k + 1), p ∈ future v j k := by
  intro p hp
  simp only [future, List.mem_append, mem_zeros] at hp ⊢
  unfold stepBase slot at *
  simp only [Nat.add_mul, Nat.one_mul] at hp
  rcases hp with hp | hp
  · exact Or.inl ⟨by omega, hp.2⟩
  · exact Or.inr ⟨by omega, hp.2⟩

theorem future_outside (v : String → Nat) (h : Layout v) (j k : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b")
    (hs : StepLayout (values v j k)) :
    ∀ p ∈ future v j (k + 1), Outside (values v j k) p.1 := by
  obtain ⟨hbase, hlocal, hslot, _⟩ := HoareLoop3Layout.step_records v h j k hj0 hj hk
  have hh := h.helper_address; have ha := h.address_product; have hc := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hc
  have hd := hs.dlog_residue; have hr := hs.residue_helper
  change v "dlogBase" + 3 * ((j + 1) * v "w3") ≤ v "resBase" at hd
  change v "resBase" + 3 * ((k + 1) * v "w3") ≤ v "helpBase" at hr
  have hres := h.residue_helper
  simp only [Nat.add_mul, Nat.one_mul] at hd hr
  intro p hp
  have hp' : stepBase v j k + stepSize v ≤ p.1 ∧ p.1 ≠ slot v j k := by
    rcases List.mem_append.mp hp with hp | hp <;> have hm := (mem_zeros _ _ _).mp hp
    · have he : stepBase v j (k + 1) = stepBase v j k + stepSize v := by
        simp [stepBase, Nat.add_mul, Nat.add_assoc]
      rw [he] at hm; exact ⟨hm.1, by omega⟩
    · have he : slot v j (k + 1) = slot v j k + 1 := by simp [slot, Nat.add_assoc]
      rw [he] at hm; exact ⟨by omega, by omega⟩
  refine ⟨Or.inr (by change v "helpBase" + 3 * (v "ell" + 2) ≤ p.1; omega),
    ?_, ?_, ?_, ?_, Or.inr hp'.1, hp'.2⟩
  · intro i hi; change i < v "w3" at hi
    change p.1 ≠ v "dlogBase" + 3 * (j * v "w3") + 1 + 3 * i; omega
  · intro i hi; change i < v "w3" at hi
    change p.1 ≠ v "resBase" + 3 * (k * v "w3") + 1 + 3 * i; omega
  · intro i hi; change i < 2 * v "w3" at hi
    change p.1 ≠ v "addrBase" + i; omega
  · intro i hi; change i < 2 ^ (2 * v "w3") at hi
    change p.1 ≠ v "ppBase" + i; omega

theorem records_in_future (v : String → Nat) (h : Layout v) (j k : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b") :
    ∀ p ∈ records (values v j k), p ∈ future v j k := by
  obtain ⟨_, hl, _, _⟩ := HoareLoop3Layout.step_records v h j k hj0 hj hk
  have hj' : j - 2 + 1 ≤ v "W3a" - 2 := by omega
  have hmul := Nat.mul_le_mul_right (v "W3b") hj'
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    apply List.mem_append_left
    rw [mem_zeros]
    change i < stepSize v at hi
    exact ⟨by change stepBase v j k ≤ stepBase v j k + i; omega,
      by change stepBase v j k + i < localEnd v; omega, rfl⟩
  · have he : p = (slot v j k, false) := by simpa using hp
    subst p
    apply List.mem_append_right
    rw [mem_zeros]
    exact ⟨le_rfl, by dsimp; unfold slot persistentEnd; omega, rfl⟩

theorem child_input (v : String → Nat) (h : Layout v) (j k x r b : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b")
    (hr : r < 2 ^ (v "ell" + 1)) :
    ∀ p ∈ state (values v j k) true (window (v "w3") j x)
      (window (v "w3") k r) 0 b, p ∈ inner v j k x r b := by
  intro p hp
  simp only [state, if_true, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact List.mem_append_left _ (List.mem_append_right _ hp)
  · exact List.mem_append_left _ (List.mem_append_left _
      (rider_subset v h j k x r hj hk hr p hp))
  · exact List.mem_append_right _ (records_in_future v h j k hj0 hj hk p hp)

theorem inner_fit (v : String → Nat) (h : Layout v) (j k x r b : Nat)
    (hs : StepLayout (values v j k)) :
    ∀ p ∈ inner v j k x r b, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.mem_append.mp hp).elim (stable_fit v h x r p)
      (HoareLoop3State.data_fit (values v j k) hs b p)
  · exact future_fit v h j k p hp


end FormalRV.Audit.Gidney2025.HoareLoop3A2InnerHandoff
