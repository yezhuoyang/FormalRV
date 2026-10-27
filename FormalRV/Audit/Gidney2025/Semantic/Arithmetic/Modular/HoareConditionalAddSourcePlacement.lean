import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareConditionalAddPlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume

/-!
# Conditional-adder source row at an embedded call

This module reads the `conditionalAddPNC` source row at an embedded call. The row is coherent,
spectator-scoped and stated at its placement (`∀ base < dim . ∀α .`, `HoareConstAddCoherent`); its placed
pre/post contract at one basis label is read off the row (`cells_of_placed`, the row's `assumes` and
`ensures` at the one-label amplitude): `source_contract`, `source_cells`. It also gives the layout, input
and output facts (`layoutAt_of_layout`, `input_facts`, `output_facts`, `output_no_record`) and the frame
consequences `frame_outside` and `frame`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareConditionalAddSourcePlacement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open HoareConditionalAddPlacement
open HoarePrepCallCells (flags amount)
open HoareAddNoCarry (rail dataCells dataCellsAt)
open HoareConstAddCoherent (LayoutAt labIn_of_facts labOut_flag labOut_rail0 labOut_rail1
  labOut_rail2 cells_of_placed context context_values maskedRow family input output ampCtx)
open HoareConstAddConsume (placed_masked)
open ResourceProof (gDefs gGadgets)

/-- the placement layout is the row's geometry -/
theorem layoutAt_of_layout (dim off W cb flag : Nat) (h : Layout dim off W cb flag) :
    LayoutAt true dim off W cb flag :=
  ⟨h.width, h.data_before, h.records_fit, fun _ ↦ ⟨h.flag_after, h.flag_before⟩⟩

/-- the placed body is the row's placed command -/
theorem command_eq (dim off W cb d flag : Nat) :
    command dim off W cb d flag = HoareConstAddCoherent.commandAt true dim off W cb d flag := rfl

/-- the input cells pin the flag, the three rails and the record band -/
theorem input_facts (off W cb flag s x : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ state off W cb flag s 0 x true, f p.1 = p.2) :
    f (off + flag) = s.testBit 0 ∧ (∀ i, i < W → f (off + 3 * i) = false) ∧
    (∀ i, i < W → f (off + (3 * i + 1)) = x.testBit i) ∧
    (∀ i, i < W → f (off + (3 * i + 2)) = false) ∧
    (∀ k, k < W - 1 → f (cb + k) = false) := by
  simp only [state_data, records, if_true, dataCellsAt, dataCells, rail, List.mem_cons,
    List.mem_append, List.mem_map, List.mem_range, mem_zeroBandCells] at hf
  refine ⟨hf _ (Or.inl (Or.inl rfl)), fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun k hk ↦ ?_⟩
  · have := hf (off + (3 * i + 0), (0 : Nat).testBit i)
      (Or.inl (Or.inr ⟨(3 * i + 0, (0 : Nat).testBit i), Or.inl (Or.inl ⟨i, hi, rfl⟩), rfl⟩))
    simpa [Nat.zero_testBit] using this
  · exact hf (off + (3 * i + 1), x.testBit i)
      (Or.inl (Or.inr ⟨(3 * i + 1, x.testBit i), Or.inl (Or.inr ⟨i, hi, rfl⟩), rfl⟩))
  · have := hf (off + (3 * i + 2), (0 : Nat).testBit i)
      (Or.inl (Or.inr ⟨(3 * i + 2, (0 : Nat).testBit i), Or.inr ⟨i, hi, rfl⟩, rfl⟩))
    simpa [Nat.zero_testBit] using this
  · exact hf (cb + k, false) (Or.inr ⟨k, hk, rfl⟩)

/-- the output cells are read off the row's output label -/
theorem output_facts (dim off W cb flag d z s x : Nat) (h : Layout dim off W cb flag) :
    ∀ p ∈ state off W cb flag s 0 ((x + s * d) % 2 ^ W) false,
      HoareConstAddCoherent.labOut true off W cb flag d z s x p.1 = p.2 := by
  intro p hp
  simp only [state_data, records, Bool.false_eq_true, if_false, List.append_nil, dataCellsAt,
    dataCells, rail, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | ⟨q, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩, rfl⟩ <;> dsimp only
  · exact labOut_flag off W cb flag d z s x h.flag_after
  · simpa [Nat.zero_testBit] using labOut_rail0 true off W cb flag d z s x i hi
  · simpa [amount] using labOut_rail1 true off W cb flag d z s x i hi
  · simpa [Nat.zero_testBit] using labOut_rail2 true off W cb flag d z s x i hi

/-- the output cells lie off the record band -/
theorem output_no_record (dim off W cb flag s x' : Nat) (h : Layout dim off W cb flag) :
    ∀ p ∈ state off W cb flag s 0 x' false, ¬ (cb ≤ p.1 ∧ p.1 < cb + (W - 1)) := by
  have := h.data_before; have := h.flag_before
  intro p hp
  simp only [state_data, records, Bool.false_eq_true, if_false, List.append_nil, dataCellsAt,
    dataCells, rail, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | ⟨q, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩, rfl⟩ <;> dsimp only <;>
    omega

/-- the input cells fit the machine -/
theorem input_fit (dim off W cb flag s x : Nat) (h : Layout dim off W cb flag) :
    ∀ p ∈ state off W cb flag s 0 x true, p.1 < dim := by
  have := h.data_before; have := h.flag_before; have := h.records_fit; have := h.width
  intro p hp
  simp only [state_data, records, if_true, dataCellsAt, dataCells, rail, List.mem_cons,
    List.mem_append, List.mem_map, List.mem_range, mem_zeroBandCells] at hp
  rcases hp with (rfl | ⟨q, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩, rfl⟩) | ⟨k, hk, rfl⟩ <;>
    dsimp only <;> omega

theorem output_fit (dim off W cb flag s x : Nat) (h : Layout dim off W cb flag) :
    ∀ p ∈ state off W cb flag s 0 x false, p.1 < dim := by
  have := h.data_before; have := h.flag_before; have := h.records_fit; have := h.width
  intro p hp
  simp only [state_data, records, Bool.false_eq_true, if_false, List.append_nil, dataCellsAt,
    dataCells, rail, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | ⟨q, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩, rfl⟩ <;> dsimp only <;>
    omega

/-- A placed instance of the exact source row: its parsed fields, its `requires` at every
amplitude of the placed context, and its basis reading at one label — through the row alone. -/
theorem source_contract (F dim off W cb d flag s x : Nat) (c : Ctx)
    (h : Layout dim off W cb flag) (hs : s < 2) (hx : x < 2 ^ W) :
    maskedRow.assumes = some { ket := family true (input true) } ∧
    maskedRow.ensures = some { ket := family true (output true) } ∧
    (∀ α : ℕ → ℂ, SProp'.holds gDefs F (ampCtx (context c dim off W cb d flag) α)
      maskedRow.requires) ∧
    CellStep dim (command dim off W cb d flag) (state off W cb flag s 0 x true)
      (state off W cb flag s 0 ((x + s * d) % 2 ^ W) false) := by
  have hL := layoutAt_of_layout dim off W cb flag h
  refine ⟨(HoareConstAddCoherent.source_fields true).1,
    (HoareConstAddCoherent.source_fields true).2, fun α ↦ ?_, ?_⟩
  · exact HoareConstAddCoherent.requires_of_layout true F _ dim off W cb d flag
      (HoareConstAddCoherent.values_amps _ dim off W cb d flag
        (context_values c dim off W cb d flag) α) hL
  rw [command_eq]
  refine cells_of_placed true F _ dim off W cb d flag (context_values c dim off W cb d flag) hL
    s x hs (fun e ↦ by cases e) hx _ _ (input_fit dim off W cb flag s x h) ?_
    (output_fit dim off W cb flag s _ h) (output_no_record dim off W cb flag s _ h)
    (fun z _ ↦ output_facts dim off W cb flag d z s x h) _
    (placed_masked F _ dim off W cb d flag (context_values c dim off W cb d flag))
  intro f hf
  obtain ⟨hflag, h0, h1, h2, hrec⟩ := input_facts off W cb flag s x f hf
  exact labIn_of_facts true dim off W cb flag s x f (fun _ ↦ hflag) h0 h1 h2 hrec

/-- Use the placed source contract at the compact state interface needed by callers. -/
theorem source_cells (dim off W cb d flag s x : Nat) (c : Ctx)
    (h : Layout dim off W cb flag) (hs : s < 2) (hx : x < 2^W) :
    CellStep dim (command dim off W cb d flag) (state off W cb flag s 0 x true)
      (state off W cb flag s 0 ((x+s*d)%2^W) false) :=
  (source_contract 0 dim off W cb d flag s x c h hs hx).2.2.2

/-- Preserve cells on either side of the placed data, using the same child frame proofs. -/
theorem frame_outside (dim off W cb d flag : Nat) (L : List (Nat × Bool))
    (h : Layout dim off W cb flag) (hL : ∀ p ∈ L, p.1 < dim)
    (hdata : ∀ p ∈ L, p.1 < off ∨ off+3*W ≤ p.1)
    (hrec : ∀ p ∈ L, ∀ i < W-1, p.1 ≠ cb+i) :
    CellStep dim (command dim off W cb d flag) (L ++ zeroBandCells cb (W-1)) L := by
  have hw := h.width; have hd := h.data_before; have hf := h.flag_before
  have hr := h.records_fit; have ha := h.flag_after
  have hflag : true = true → off+flag < dim ∧ ∀ i < W, flag ≠ 3*i := by
    intro _; exact ⟨by omega,by intro i hi; omega⟩
  have hp := HoarePrepPlacement.frame true dim off W d flag (L ++ zeroBandCells cb (W-1))
    (by omega) (by omega) hflag (by
      intro p hp; rcases List.mem_append.mp hp with hp | hp
      · exact hL p hp
      · obtain ⟨i,hi,rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp; omega) (by
      intro p hp i hi; rcases List.mem_append.mp hp with hp | hp
      · rcases hdata p hp with hlo | hhi <;> omega
      · obtain ⟨j,hj,rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp; omega)
  have hn : W-2+2 = W := by omega
  have hn1 : W-2+1 = W-1 := by omega
  have hm := HoareAddNoCarry.frame_contract_at dim off (W-2) cb L
    (by simpa only [hn] using hd) (by simpa only [hn1] using hr)
    hL (by simpa only [hn] using hdata)
    (by simpa only [hn1] using hrec)
  rw [hn,hn1] at hm
  have hu := HoarePrepPlacement.frame true dim off W d flag L
    (by omega) (by omega) hflag hL (by
      intro p hp i hi; rcases hdata p hp with hlo | hhi <;> omega)
  exact Triple.seq hp (Triple.seq hm hu)

/-- The later persistent record survives every child call. -/
theorem frame (dim off W cb d flag : Nat) (L : List (Nat × Bool))
    (h : Layout dim off W cb flag) (hL : ∀ p ∈ L, p.1 < dim)
    (hdata : ∀ p ∈ L, off+3*W ≤ p.1)
    (hrec : ∀ p ∈ L, ∀ i < W-1, p.1 ≠ cb+i) :
    CellStep dim (command dim off W cb d flag) (L ++ zeroBandCells cb (W-1)) L :=
  frame_outside dim off W cb d flag L h hL (fun p hp ↦ Or.inr (hdata p hp)) hrec

#verify_clean source_contract
#verify_clean source_cells
#verify_clean frame
#verify_clean frame_outside

end FormalRV.Audit.Gidney2025.HoareConditionalAddSourcePlacement
