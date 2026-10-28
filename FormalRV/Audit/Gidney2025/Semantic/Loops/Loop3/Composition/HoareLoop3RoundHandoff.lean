import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3RoundState

/-!
# Residue handoff through the swap and readout of a round

The actual swap/readout sequence turns the inner product into the next outer iteration's residue, with all
required workspace and record handoffs. `cleanup` shows that the product replaces the old residue and that the
helper readout supplies the next outer input and consumes precisely its own record interval; `swap_boundary`,
`readout_boundary` and `next_future` are its handoff steps.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RoundHandoff

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (Layout localEnd slot stepBase)
open HoareLoop3RoundCalls (swapValues recordBase record_geometry record_partition)
open HoareLoop3InnerState (inner future)
open HoareLoop3InitState (residue)
open HoareLoop3InitFrame (mem_zeros)
open HoareLoop3RoundState
open HoareLoop1CopyCells (extend_cells)
open ResourceProof (gDefs gGadgets)

theorem after_swap_avoids (v : String → Nat) (h : Layout v) (q : Nat) (hq : v "cb" ≤ q) :
    ComAvoids q (HoareSwapContracts.command (swapValues v)) := by
  have hr := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  apply HoareSwapCells.command_avoids <;> intro i hi <;> change i < v "ell" + 1 at hi
  · change q ≠ v "resBase" + 1 + 3 * i; omega
  · change q ≠ v "helpBase" + 1 + 3 * i; omega

theorem swap_boundary (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j k x r b : Nat) (hr : r < 2 ^ (v "ell" + 1)) (hb : b < 2 ^ (v "ell" + 1)) :
    CellStep (v "dim") (HoareSwapContracts.command (swapValues v))
      (boundary v j k x r b) (boundary v j k x b r) := by
  have step := HoareLoop3RoundCalls.swap_cells F c v h r b hr hb
  change CellStep (v "dim") _ (residue v r ++ helperValue v b)
    (residue v b ++ helperValue v r) at step
  unfold CellStep
  refine extend_cells step (boundary_fit v h j k x r b)
    (HoareCascadeCells.cells_fit _ (HoareLoop3RoundCalls.swap_geometry v h) b r) ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    · exact List.mem_append_left _ (List.mem_append_right _ hp)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · refine Or.inr ⟨List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ hp)), ?_⟩
          exact HoareSwapCells.command_avoids _ p.1
            (fun i hi ↦ (common_outside v h x p hp).2 i hi |>.1)
            (fun i hi ↦ (common_outside v h x p hp).2 i hi |>.2)
        · exact Or.inl (List.mem_append_left _ hp)
      · exact Or.inl (List.mem_append_right _ hp)
    · exact Or.inr ⟨List.mem_append_right _ hp,
        after_swap_avoids v h p.1 (future_after v h j k p hp)⟩

theorem next_future (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") :
    ∀ p ∈ future v (j + 1) 0,
      p ∈ future v j (v "W3b") ∧ recordBase v j + (v "ell" + 1) ≤ p.1 := by
  have he := record_partition v j hj0
  have hg := record_geometry v h j hj0 hj
  have hl := h.local_before_persistent
  intro p hp
  rcases List.mem_append.mp hp with hp | hp <;> have hz := (mem_zeros _ _ _).mp hp
  · have hq : recordBase v j + (v "ell" + 1) ≤ p.1 := by omega
    have hlo : recordBase v j ≤ p.1 := by omega
    exact ⟨List.mem_append_left _ ((mem_zeros _ _ _).mpr ⟨hlo, hz.2⟩), hq⟩
  · have hq : v "recBase" ≤ p.1 := by unfold slot at hz; omega
    refine ⟨List.mem_append_right _ ?_, by omega⟩
    rw [mem_zeros]
    exact ⟨by rw [he.2]; exact hz.1, hz.2⟩

theorem readout_boundary (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j x r b : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") :
    CellStep (v "dim") (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
      (recordBase v j) (v "ell" + 1))
      (boundary v j (v "W3b") x r b) (boundary v (j + 1) 0 x r 0) := by
  have step := HoareLoop3RoundCalls.readout_cells F c v h j b hj0 hj
  change CellStep (v "dim") _ (zeroBandCells (recordBase v j) (v "ell" + 1) ++
    helperValue v b) (helperValue v 0) at step
  have hg := record_geometry v h j hj0 hj
  have hs := HoareLoop3RoundCalls.swap_geometry v h
  have hrh := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  unfold CellStep
  refine extend_cells step (boundary_fit v h j (v "W3b") x r b) ?_ ?_ ?_
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact hs.target_fit i (List.mem_range.mp hi)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      apply List.mem_append_right
      apply List.mem_append_left
      rw [mem_zeros]
      exact ⟨by change recordBase v j ≤ recordBase v j + i; omega,
        by dsimp; omega, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _ hp)
  · intro p hp'
    rcases List.mem_append.mp hp' with hp' | hp'
    · rcases List.mem_append.mp hp' with hp' | hp'
      · rcases List.mem_append.mp hp' with hp' | hp'
        · refine Or.inr ⟨List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ hp')), ?_⟩
          have ho := common_outside v h x p hp'
          apply HoareReadoutFrame.mx_avoids
          intro i hi
          exact ⟨(ho.2 i hi).2, by omega⟩
        · refine Or.inr ⟨List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hp')), ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
          have hi := List.mem_range.mp hi
          apply HoareReadoutFrame.mx_avoids
          intro k hk; dsimp; constructor <;> omega
      · exact Or.inl hp'
    · have hn := next_future v h j hj0 hj p hp'
      refine Or.inr ⟨List.mem_append_right _ hn.1, ?_⟩
      apply HoareReadoutFrame.mx_avoids
      intro i hi; constructor <;> omega

/-- The product replaces the old residue; helper readout supplies the next
outer input and consumes precisely its own record interval. -/
theorem cleanup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j x r b : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a")
    (hr : r < 2 ^ (v "ell" + 1)) (hb : b < 2 ^ (v "ell" + 1)) :
    Triple (satCells (v "dim") (inner v j (v "W3b") x r b))
      (HoareLoop3RoundCalls.command v j)
      (satCells (v "dim") (inner v (j + 1) 0 x b 0)) := by
  rw [inner_assertion v h, inner_assertion v h]
  exact Triple.seq (swap_boundary F c v h j (v "W3b") x r b hr hb)
    (readout_boundary F c v h j x b r hj0 hj)

#verify_clean cleanup

end FormalRV.Audit.Gidney2025.HoareLoop3RoundHandoff
