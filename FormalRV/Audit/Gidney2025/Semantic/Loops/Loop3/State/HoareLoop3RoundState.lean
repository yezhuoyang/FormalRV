import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3FutureFit
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3InnerState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3RoundCalls

/-!
# Round-boundary view of the third-loop inner state

A reordered view of the existing inner state isolates the two value rails exchanged at a round boundary. This
is only cell-list bookkeeping: `helperValue`, `helperKeep`, `common` and `boundary` split the cells,
`inner_assertion` shows that the view and the inner state hold on the same states, and `future_after` places
the future records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RoundState

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3Layout (Layout localEnd)
open HoareLoop3InnerState (inner future)
open HoareLoop3InitState (exponent address products residue)
open HoareLoop3InitFrame (padding mem_zeros)
open HoareLoop1CopyCells (wordCells)
open FormalRV.QParamSpec.BasisRail

def helperValue (v : String → Nat) (b : Nat) :=
  wordCells (v "helpBase" + 1) 3 (v "ell" + 1) b
def helperKeep (v : String → Nat) :=
  [(v "helpBase" + ModAddBackRow.flagW (v "ell"), false)] ++
    (wordCells (v "helpBase") 3 (v "ell" + 1) 0 ++
      wordCells (v "helpBase" + 2) 3 (v "ell" + 1) 0)
noncomputable def common (v : String → Nat) (x : Nat) :=
  ((exponent v x ++ address v 0) ++ products v) ++ (padding v ++ helperKeep v)
noncomputable def boundary (v : String → Nat) (j k x r b : Nat) :=
  ((common v x ++ residue v r) ++ helperValue v b) ++ future v j k

theorem helper_mem (v : String → Nat) (b : Nat) (p : Nat × Bool) :
    p ∈ HoareLoop3State.data v b ↔ p ∈ helperKeep v ∨ p ∈ helperValue v b := by
  simp only [HoareLoop3State.data, HoareModAddBackPlacement.output,
    HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells,
    HoareAddNoCarry.rail, helperKeep, helperValue, wordCells, List.map_append, List.map_map,
    Function.comp_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Nat.add_zero]
  simp only [Nat.add_assoc, Nat.add_comm]
  tauto

theorem boundary_mem (v : String → Nat) (j k x r b : Nat) (p : Nat × Bool) :
    p ∈ inner v j k x r b ↔ p ∈ boundary v j k x r b := by
  change p ∈ (HoareLoop3InnerState.stable v x r ++ HoareLoop3State.data v b) ++
    future v j k ↔ _
  rw [HoareLoop3InnerState.stable_shape]
  simp only [boundary, common, List.mem_append, helper_mem]
  tauto

theorem common_outside (v : String → Nat) (h : Layout v) (x : Nat) :
    ∀ p ∈ common v x, p.1 < v "cb" ∧ ∀ i < v "ell" + 1,
      p.1 ≠ v "resBase" + 1 + 3 * i ∧ p.1 ≠ v "helpBase" + 1 + 3 * i := by
  have hd := h.dlog_residue; have hr := h.residue_helper
  have hh := h.helper_address; have ha := h.address_product; have hc := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hc
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp <;>
        have hi := List.mem_range.mp hi
      all_goals refine ⟨?_, ?_⟩
      all_goals dsimp; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi := List.mem_range.mp hi
      refine ⟨by dsimp; omega, ?_⟩
      intro k hk; dsimp; constructor <;> omega
  · rcases List.mem_append.mp hp with hp | hp
    · have hz := (mem_zeros _ _ _).mp (List.mem_filter.mp hp).1
      have ho := of_decide_eq_true (List.mem_filter.mp hp).2
      refine ⟨by omega, ?_⟩
      intro i hi
      exact ⟨fun he ↦ ho (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩), by omega⟩
    · rcases List.mem_append.mp hp with hp | hp
      · have he : p = (v "helpBase" + ModAddBackRow.flagW (v "ell"), false) := by
          simpa using! hp
        subst p; unfold ModAddBackRow.flagW
        refine ⟨by dsimp; omega, ?_⟩
        intro i hi; dsimp; constructor <;> omega
      · rcases List.mem_append.mp hp with hp | hp <;>
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp <;>
          have hi := List.mem_range.mp hi
        all_goals refine ⟨by dsimp; omega, ?_⟩
        all_goals intro k hk; dsimp; constructor <;> omega

theorem common_fit (v : String → Nat) (h : Layout v) (x : Nat) :
    ∀ p ∈ common v x, p.1 < v "dim" := by
  have he : v "cb" ≤ localEnd v := by unfold localEnd; omega
  exact fun p hp ↦ (common_outside v h x p hp).1.trans_le
    (he.trans (h.local_fit.trans h.records_fit))

theorem boundary_fit (v : String → Nat) (h : Layout v) (j k x r b : Nat) :
    ∀ p ∈ boundary v j k x r b, p.1 < v "dim" := by
  have hs := HoareLoop3RoundCalls.swap_geometry v h
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact common_fit v h x p hp
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        exact hs.control_fit i (List.mem_range.mp hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact hs.target_fit i (List.mem_range.mp hi)
  · exact HoareLoop3InnerHandoff.future_fit v h j k p hp

theorem inner_assertion (v : String → Nat) (h : Layout v) (j k x r b : Nat) :
    satCells (v "dim") (inner v j k x r b) = satCells (v "dim") (boundary v j k x r b) := by
  funext ρ
  apply propext
  constructor
  · exact satCells_of_sub _ _ _
      (fun p hp ↦ boundary_fit v h j k x r b p ((boundary_mem v j k x r b p).mp hp))
      (fun p hp ↦ (boundary_mem v j k x r b p).mpr hp) ρ
  · exact satCells_of_sub _ _ _ (boundary_fit v h j k x r b)
      (fun p hp ↦ (boundary_mem v j k x r b p).mp hp) ρ

theorem future_after (v : String → Nat) (h : Layout v) (j k : Nat) :
    ∀ p ∈ future v j k, v "cb" ≤ p.1 := by
  have he : v "cb" ≤ localEnd v := by unfold localEnd; omega
  have hl := h.local_before_persistent
  intro p hp
  rcases List.mem_append.mp hp with hp | hp <;> have hz := (mem_zeros _ _ _).mp hp
  · unfold HoareLoop3Layout.stepBase at hz; omega
  · unfold HoareLoop3Layout.slot at hz; omega

#verify_clean inner_assertion
#verify_clean common_outside

end FormalRV.Audit.Gidney2025.HoareLoop3RoundState
