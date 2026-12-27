import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume

/-!
# Conditional-adder row at placement `0` for callers

This module instantiates the conditional-adder row at placement `0` and retains a caller's future records.
The row is coherent and spectator-scoped (`HoareConstAddCoherent`); the basis cells the add-back chain
consumes are read off the row through `cells_of_placed`, at the row's own `assumes` and `ensures` with a
one-label amplitude, never through the child chain (`source_cells`, `input_facts`, `output_facts`,
`output_no_record`, `frame`). The row places the flag below the record band, so the caller supplies
`flag < cb` (`layoutAt_of_layout`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareConstAddCaller

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open HoareConstAddChain HoarePrepCallCells
open HoareAddNoCarry (rail)
open HoareConstAddCoherent (LayoutAt labIn_of_facts labOut_flag labOut_rail0 labOut_rail1
  labOut_rail2 cells_of_placed commandAt_zero context context_values)
open HoareConstAddConsume (placed_masked)
open ResourceProof (gDefs)

/-- the chain module's layout, with the flag below the record band, is the row's geometry at
placement `0` -/
theorem layoutAt_of_layout (dim W cb flag : Nat) (h : Layout true dim W cb flag)
    (hfl : flag < cb) : LayoutAt true dim 0 W cb flag :=
  ⟨h.width, by have := h.records_after; omega, h.records_fit,
    fun _ ↦ ⟨(h.flag_geometry rfl).1, by omega⟩⟩

/-- the input cells pin the flag, the three rails and the record band -/
theorem input_facts (W cb flag s x : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ state true W cb flag s 0 x true, f p.1 = p.2) :
    f flag = s.testBit 0 ∧ (∀ i, i < W → f (3 * i) = false) ∧
    (∀ i, i < W → f (3 * i + 1) = x.testBit i) ∧ (∀ i, i < W → f (3 * i + 2) = false) ∧
    (∀ k, k < W - 1 → f (cb + k) = false) := by
  simp only [state, tail, flags, ite_true, HoarePrepContracts.readCells, rail, List.mem_append,
    List.mem_singleton, List.mem_map, List.mem_range, mem_zeroBandCells] at hf
  refine ⟨hf _ (Or.inl (Or.inl rfl)), fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun k hk ↦ ?_⟩
  · have := hf (3 * i, (0 : Nat).testBit i) (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    simpa [Nat.zero_testBit] using! this
  · exact hf (3 * i + 1, x.testBit i) (Or.inr (Or.inl (Or.inl ⟨i, hi, rfl⟩)))
  · have := hf (3 * i + 2, (0 : Nat).testBit i) (Or.inr (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
    simpa [Nat.zero_testBit] using! this
  · exact hf (cb + k, false) (Or.inr (Or.inr ⟨k, hk, rfl⟩))

/-- the output cells are read off the row's output label -/
theorem output_facts (dim W cb flag d z s x : Nat) (h : Layout true dim W cb flag) :
    ∀ p ∈ state true W cb flag s 0 ((x + s * d) % 2 ^ W) false,
      HoareConstAddCoherent.labOut true 0 W cb flag d z s x p.1 = p.2 := by
  intro p hp
  simp only [state, tail, flags, ite_true, Bool.false_eq_true, ite_false, List.append_nil,
    HoarePrepContracts.readCells, rail, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_range] at hp
  rcases hp with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> dsimp only
  · simpa using! labOut_flag 0 W cb flag d z s x (h.flag_geometry rfl).1
  · simpa [Nat.zero_testBit] using! labOut_rail0 true 0 W cb flag d z s x i hi
  · simpa [amount] using! labOut_rail1 true 0 W cb flag d z s x i hi
  · simpa [Nat.zero_testBit] using! labOut_rail2 true 0 W cb flag d z s x i hi

/-- the output cells lie off the record band -/
theorem output_no_record (dim W cb flag s x' : Nat) (h : Layout true dim W cb flag)
    (hfl : flag < cb) :
    ∀ p ∈ state true W cb flag s 0 x' false, ¬ (cb ≤ p.1 ∧ p.1 < cb + (W - 1)) := by
  have := h.records_after
  intro p hp
  simp only [state, tail, flags, ite_true, Bool.false_eq_true, ite_false, List.append_nil,
    HoarePrepContracts.readCells, rail, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_range] at hp
  rcases hp with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> dsimp only <;> omega

/-- the parsed row at placement `0`, read at one basis label: the cells the add-back chain
consumes.  Through the row alone (`cells_of_placed`), never through the child chain. -/
theorem source_cells (dim W cb d flag s x : Nat) (c : Ctx)
    (h : Layout true dim W cb flag) (hfl : flag < cb) (hs : s < 2) (hx : x < 2 ^ W) :
    CellStep dim (command true dim W cb d flag) (state true W cb flag s 0 x true)
      (state true W cb flag s 0 ((x + s * d) % 2 ^ W) false) := by
  have hL := layoutAt_of_layout dim W cb flag h hfl
  have hB := placed_masked 0 (context c dim 0 W cb d flag) dim 0 W cb d flag
    (context_values c dim 0 W cb d flag)
  rw [commandAt_zero] at hB
  refine cells_of_placed true 0 _ dim 0 W cb d flag (context_values c dim 0 W cb d flag) hL s x
    hs (fun e ↦ by cases e) hx _ _ (state_fit true dim W cb flag s 0 x true h) ?_
    (state_fit true dim W cb flag s 0 _ false h) (output_no_record dim W cb flag s _ h hfl)
    (fun z _ ↦ output_facts dim W cb flag d z s x h) _ hB
  intro f hf
  obtain ⟨hflag, h0, h1, h2, hrec⟩ := input_facts W cb flag s x f hf
  exact labIn_of_facts true dim 0 W cb flag s x f (fun _ ↦ by simpa using! hflag)
    (fun i hi ↦ by simpa using! h0 i hi) (fun i hi ↦ by simpa using! h1 i hi)
    (fun i hi ↦ by simpa using! h2 i hi) hrec

/-- Future records survive all three stages; the adder's owned scratch is consumed once. -/
theorem frame (dim W cb d flag : Nat) (L : List (Nat × Bool))
    (h : Layout true dim W cb flag) (hL : ∀ p ∈ L, p.1 < dim)
    (hdata : ∀ p ∈ L, 3*W ≤ p.1)
    (hrec : ∀ p ∈ L, ∀ i < W-1, p.1 ≠ cb+i) :
    CellStep dim (command true dim W cb d flag) (L ++ zeroBandCells cb (W-1)) L := by
  have hp := HoarePrepCallCells.frame true dim W d flag (L ++ zeroBandCells cb (W-1))
    h.data_fit h.prep_flag (by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hL p hp
      · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        have := h.records_fit; omega) (by
      intro p hp i hi
      rcases List.mem_append.mp hp with hp | hp
      · have := hdata p hp; omega
      · obtain ⟨j, hj, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        have := h.records_after; dsimp; omega)
  have hn : W-2+2 = W := by have := h.width; omega
  have hr : W-2+1 = W-1 := by have := h.width; omega
  have ha := HoareAddNoCarry.frame_contract_at dim 0 (W-2) cb L
    (by simpa [hn] using! h.records_after) (by simpa [hr] using! h.records_fit)
    hL (by intro p hp; right; simpa [hn] using! hdata p hp)
    (by simpa [hr] using! hrec)
  rw [hn, hr, ConstAdders.addNoCarryComAt_zero] at ha
  have hu := HoarePrepCallCells.frame true dim W d flag L h.data_fit h.prep_flag hL
    (by intro p hp i hi; have := hdata p hp; omega)
  exact Triple.seq hp (Triple.seq ha hu)

#verify_clean source_cells
#verify_clean frame

end FormalRV.Audit.Gidney2025.HoareConstAddCaller
