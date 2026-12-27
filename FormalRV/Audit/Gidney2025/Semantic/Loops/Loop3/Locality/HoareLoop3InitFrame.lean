import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Init

/-!
# Frame of the third-loop initialization

This module preserves the actual outer input's unused residue rails, complete helper, future local records and
persistent records across initialization. `zeros`, `inputCells`, `padding`, `frame` and `ready` name the cell
lists, and `core_input` and `frame_input` show that the cells of the initialization's core and of its frame
are input cells.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InitFrame

open scoped Classical
open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets)
open HoareLoop3Layout (Layout firstSize localEnd)
open HoareLoop3InitCalls (lookupValues)
open HoareLoop3StepUse (copyValues)
open HoareLoop3InitState
open HoareLoop1CopyCells (wordCells extend_cells)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def zeros (lo hi : Nat) := wordCells lo 1 (hi - lo) 0
def inputCells (v : String → Nat) (x : Nat) :=
  ((((((zeros (v "resBase") (v "helpBase") ++ zeros (v "helpBase") (v "addrBase")) ++
    address v 0) ++ products v) ++ exponent v x) ++ zeros (v "cb") (localEnd v)) ++
    zeros (v "recBase") (v "recBase" + (v "W3a" - 2) * v "W3b"))
noncomputable def padding (v : String → Nat) :=
  (zeros (v "resBase") (v "helpBase")).filter
    (fun p ↦ p.1 ∉ strideWires (v "resBase" + 1) 3 (v "ell" + 1))
noncomputable def frame (v : String → Nat) :=
  ((padding v ++ zeros (v "helpBase") (v "addrBase")) ++
    zeros (v "cb" + firstSize v) (localEnd v)) ++
    zeros (v "recBase") (v "recBase" + (v "W3a" - 2) * v "W3b")
noncomputable def ready (v : String → Nat) (x b : Nat) := core v false x 0 b ++ frame v

theorem mem_zeros (lo hi : Nat) (p : Nat × Bool) :
    p ∈ zeros lo hi ↔ lo ≤ p.1 ∧ p.1 < hi ∧ p.2 = false := by
  simp only [zeros, wordCells, List.mem_map, List.mem_range, Nat.one_mul, Nat.zero_testBit]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩
  · rintro ⟨hl, hh, hb⟩
    refine ⟨p.1 - lo, by omega, ?_⟩
    apply Prod.ext (by dsimp; omega) (by simpa using! hb.symm)

theorem input_fit (v : String → Nat) (h : Layout v) (x : Nat) :
    ∀ p ∈ inputCells v x, p.1 < v "dim" := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hp : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.product_fit
  intro p hp'
  simp only [inputCells, List.mem_append, mem_zeros] at hp'
  rcases hp' with (((((hp' | hp') | hp') | hp') | hp') | hp') | hp'
  · omega
  · omega
  · exact core_fit v h true x 0 0 p
      (List.mem_append_left _ (List.mem_append_right _ hp'))
  · exact core_fit v h true x 0 0 p
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hp')))
  · exact core_fit v h true x 0 0 p
      (List.mem_append_left _ (List.mem_append_left _ hp'))
  · exact hp'.2.1.trans_le (h.local_fit.trans h.records_fit)
  · exact hp'.2.1.trans_le (h.persistent_fit.trans h.records_fit)

theorem core_input (v : String → Nat) (h : Layout v) (x : Nat) :
    ∀ p ∈ core v true x 0 0, p ∈ inputCells v x := by
  have hr := h.residue_helper
  have hc : v "cb" + firstSize v ≤ localEnd v := by unfold localEnd; omega
  intro p hp
  simp only [core, List.mem_append] at hp
  simp only [inputCells, List.mem_append]
  rcases hp with (hp | hp) | ((hp | hp) | hp)
  · tauto
  · tauto
  · have hz : p ∈ zeros (v "resBase") (v "helpBase") := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      rw [mem_zeros]
      change v "resBase" ≤ v "resBase" + 1 + 3 * j ∧
        v "resBase" + 1 + 3 * j < v "helpBase" ∧ (0 : Nat).testBit j = false
      simp only [Nat.zero_testBit, and_true]; omega
    tauto
  · tauto
  · have hz : p ∈ zeros (v "cb") (localEnd v) := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      rw [mem_zeros]
      change v "cb" ≤ v "cb" + 1 * j ∧ v "cb" + 1 * j < localEnd v ∧
        (0 : Nat).testBit j = false
      simp only [Nat.zero_testBit, and_true]; omega
    tauto

theorem frame_input (v : String → Nat) (x : Nat) :
    ∀ p ∈ frame v, p ∈ inputCells v x := by
  intro p hp
  simp only [frame, List.mem_append] at hp
  simp only [inputCells, List.mem_append]
  rcases hp with ((hp | hp) | hp) | hp
  · have hz := (List.mem_filter.mp hp).1; tauto
  · tauto
  · have hz : p ∈ zeros (v "cb") (localEnd v) := by
      rw [mem_zeros] at hp ⊢
      exact ⟨by omega, hp.2.1, hp.2.2⟩
    tauto
  · tauto


#verify_clean input_fit
#verify_clean core_input

end FormalRV.Audit.Gidney2025.HoareLoop3InitFrame
