import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3CopyGeometry
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyCells

/-!
# Retained third-step cells and their bounds

This module defines the retained third-step cells and their physical bounds, independent of source positions:
`controls`, `address`, `products`, `registers`, `rider`, `data`, `records` and `state`. `rider_geometry` shows
that every retained caller cell is outside the helper and before the arithmetic records; `state_fit`,
`records_fit` and `operand_mem` give the remaining bounds.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3State

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail
open HoareLoop1CopyCells (wordCells)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3AdderReadout (recordBase)
open HoareLoop3AddBackHandoff (backBase flag)
open HoareAddNoCarry HoareReadoutFrame

def controls (v : String → Nat) (x y : Nat) : List (Nat × Bool) :=
  wordCells (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3") x ++
    wordCells (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3") y

def address (v : String → Nat) (a : Nat) := wordCells (v "addrBase") 1 (2 * v "w3") a
def products (v : String → Nat) := zeroBandCells (v "ppBase") (2 ^ (2 * v "w3"))
def registers (v : String → Nat) (x y a : Nat) := controls v x y ++ address v a
def rider (v : String → Nat) (x y a : Nat) := registers v x y a ++ products v
def data (v : String → Nat) (b : Nat) :=
  HoareModAddBackPlacement.output (v "helpBase") (v "ell") b
def recordCount (v : String → Nat) := 2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell"
def records (v : String → Nat) :=
  zeroBandCells (v "cb") (recordCount v) ++ [(v "rslot", false)]
def state (v : String → Nat) (fresh : Bool) (x y a b : Nat) :=
  data v b ++ (rider v x y a ++ if fresh then records v else [])

theorem record_end (v : String → Nat) : v "cb" + recordCount v = backBase v + v "ell" := by
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold recordCount backBase recordBase
  omega

theorem controls_before (v : String → Nat) (h : StepLayout v) (x y : Nat) :
    ∀ p ∈ controls v x y, p.1 < v "helpBase" := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  simp only [Nat.add_mul, Nat.one_mul] at hd hr
  intro p hp
  simp only [controls, wordCells, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp <;> omega

/-- Every retained caller cell is outside the helper and before the arithmetic records. -/
theorem rider_geometry (v : String → Nat) (h : StepLayout v) (x y a : Nat) :
    ∀ p ∈ rider v x y a,
      (p.1 < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ p.1) ∧
      p.1 < recordBase v := by
  have hh := h.helper_address
  have ha := h.address_product
  have hc := h.product_records
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  intro p hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · have hb := controls_before v h x y p hm
      exact ⟨Or.inl hb, by unfold recordBase; omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rw [List.mem_range] at hk
      dsimp; constructor
      · right; omega
      · unfold recordBase; omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm
    dsimp; constructor
    · right; omega
    · unfold recordBase; omega

theorem rider_fit (v : String → Nat) (h : StepLayout v) (x y a : Nat) :
    ∀ p ∈ rider v x y a, p.1 < v "dim" := by
  have hf := h.arithmetic.pair.records_fit
  intro p hp
  have := (rider_geometry v h x y a p hp).2
  omega

theorem data_fit (v : String → Nat) (h : StepLayout v) (b : Nat) :
    ∀ p ∈ data v b, p.1 < v "dim" := by
  have hh := h.arithmetic.workspace_before
  have hf := h.arithmetic.pair.records_fit
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · dsimp; unfold ModAddBackRow.flagW; omega
  · have := dataCellsAt_bound _ _ _ _ p hp; omega

theorem records_fit (v : String → Nat) (h : StepLayout v) :
    ∀ p ∈ records v, p.1 < v "dim" := by
  have he := record_end v
  have hs := h.arithmetic.scratch_before_slot
  have hf := h.arithmetic.slot_fit
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp; omega
  · have he : p = (v "rslot", false) := by simpa using! hp
    subst p; exact hf

theorem state_fit (v : String → Nat) (h : StepLayout v) (fresh : Bool) (x y a b : Nat) :
    ∀ p ∈ state v fresh x y a b, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact data_fit v h b p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact rider_fit v h x y a p hp
  cases fresh with
  | false => exact False.elim (List.not_mem_nil hp)
  | true => exact records_fit v h p hp

theorem record_subset (v : String → Nat) (base count : Nat)
    (hlo : v "cb" ≤ base) (hhi : base + count ≤ backBase v + v "ell") :
    ∀ p ∈ zeroBandCells base count, p ∈ records v := by
  have he := record_end v
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  apply List.mem_append_left
  exact (mem_zeroBandCells _ _ _).mpr ⟨base + k - v "cb", by omega, by congr 1; omega⟩

theorem operand_mem (v : String → Nat) (b k : Nat) (hk : k < v "ell" + 1) :
    (v "helpBase" + 3 * k, Nat.testBit 0 k) ∈ data v b := by
  apply List.mem_cons_of_mem
  change _ ∈ dataCellsAt (v "helpBase") (v "ell" + 1) 0 b
  rw [data_partition]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

#verify_clean rider_geometry
#verify_clean state_fit

end FormalRV.Audit.Gidney2025.HoareLoop3State
