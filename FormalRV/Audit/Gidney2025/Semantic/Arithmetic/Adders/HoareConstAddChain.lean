import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepCallCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryPlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryRow

/-!
# Constant adder as a preparation, adder, unpreparation chain

This module composes the constant adder from its three source contracts: preparation, carry-free adder and
unpreparation. It states the `Layout`, the intermediate states with explicit addend, target, carry and
record assertions (`state`, `tail`), the steps `prep_step`, `adder_step` and `xor_unprepare`, and the
composite `command` with `sequence`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareConstAddChain

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open HoarePrepCallCells
open HoarePrepContracts (readCells)
open HoareAddNoCarry ConstAdders
open ResourceProof (gDefs)

structure Layout (masked : Bool) (dim W cb flag : Nat) : Prop where
  width : 2 ≤ W
  records_after : 3*W ≤ cb
  records_fit : cb+(W-1) ≤ dim
  flag_geometry : masked = true →
    3*W ≤ flag ∧ flag < dim ∧ (flag < cb ∨ cb+(W-1) ≤ flag)

theorem Layout.data_fit {masked : Bool} {dim W cb flag : Nat}
    (h : Layout masked dim W cb flag) : 3*W ≤ dim := by
  have := h.records_after; have := h.records_fit; omega

theorem Layout.prep_flag {masked : Bool} {dim W cb flag : Nat}
    (h : Layout masked dim W cb flag) :
    masked = true → flag < dim ∧ ∀ i < W, flag ≠ 3*i := by
  intro hm
  obtain ⟨hlo, hfit, _⟩ := h.flag_geometry hm
  exact ⟨hfit, by intro i hi; omega⟩

def tail (W cb x : Nat) (fresh : Bool) : List (Nat × Bool) :=
  (rail W 1 x ++ rail W 2 0) ++ if fresh then zeroBandCells cb (W-1) else []

def state (masked : Bool) (W cb flag s a x : Nat) (fresh : Bool) : List (Nat × Bool) :=
  (flags masked flag s ++ readCells W a) ++ tail W cb x fresh

theorem read_rail (W a : Nat) : readCells W a = rail W 0 a := by
  simp only [readCells, rail, Nat.add_zero]

theorem tail_fit (masked : Bool) (dim W cb flag x : Nat) (fresh : Bool)
    (h : Layout masked dim W cb flag) : ∀ p ∈ tail W cb x fresh, p.1 < dim := by
  intro p hp
  simp only [tail, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi; have := h.data_fit; dsimp; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi; have := h.data_fit; dsimp; omega
  · cases fresh with
    | false => simp at hp
    | true =>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells cb (W-1) p).mp hp
      have := h.records_fit; omega

theorem flags_fit (masked : Bool) (dim W cb flag s : Nat)
    (h : Layout masked dim W cb flag) : ∀ p ∈ flags masked flag s, p.1 < dim := by
  cases masked with
  | false => simp [flags]
  | true => simpa [flags] using (h.flag_geometry rfl).2.1

theorem state_fit (masked : Bool) (dim W cb flag s a x : Nat) (fresh : Bool)
    (h : Layout masked dim W cb flag) :
    ∀ p ∈ state masked W cb flag s a x fresh, p.1 < dim := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.mem_append.mp hp).elim (flags_fit _ _ _ _ _ _ h p)
      (HoarePrepContracts.readCells_fit _ _ _ h.data_fit p)
  · exact tail_fit _ _ _ _ _ _ fresh h p hp

/-- Prepare (or clear) the addend while retaining the rest of the actual caller state. -/
theorem prep_step (masked : Bool) (dim W cb d flag s a x : Nat) (fresh : Bool)
    (c : Ctx) (h : Layout masked dim W cb flag) (hs : s < 2) (ha : a < 2^W) :
    CellStep dim (gateCom dim (prepGate masked W d flag))
      (state masked W cb flag s a x fresh)
      (state masked W cb flag s (xorNN W a (amount masked s d)) x fresh) := by
  have hc := source_cells masked dim W d flag s a c hs ha h.data_fit h.prep_flag
  have hf := HoarePrepCallCells.frame masked dim W d flag (tail W cb x fresh)
    h.data_fit h.prep_flag (tail_fit _ _ _ _ _ _ fresh h) (by
      intro p hp j hj
      simp only [tail, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; dsimp; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; dsimp; omega
      · cases fresh with
        | false => simp at hp
        | true =>
          obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells cb (W-1) p).mp hp
          have := h.records_after; omega)
  intro ρ hρ
  have hfit := state_fit masked dim W cb flag s a x fresh h
  exact satCells_append
    (hc ρ (satCells_of_sub _ _ _ hfit (fun p hp ↦ List.mem_append_left _ hp) ρ hρ))
    (hf ρ (satCells_of_sub _ _ _ hfit (fun p hp ↦ List.mem_append_right _ hp) ρ hρ))

/-- The adder's coherent row, read at the one-member amplitude table of the prepared addend
and current target (`HoareAddNoCarryRow.cells_of_row`). -/
theorem adder_source_cells (dim W cb a x : Nat) (c : Ctx)
    (hW : 2 ≤ W) (hcb : 3*W ≤ cb) (hfit : cb+(W-1) ≤ dim)
    (ha : a < 2^W) (hx : x < 2^W) :
    CellStep dim (addNoCarryCom dim W cb) (inputCells W cb a x)
      (dataCells W a ((a+x)%2^W)) :=
  HoareAddNoCarryRow.cells_of_row dim W cb a x c hW hcb hfit ha hx

/-- The measured adder consumes its complete input and preserves the separate control flag. -/
theorem adder_step (masked : Bool) (dim W cb flag s a x : Nat) (c : Ctx)
    (h : Layout masked dim W cb flag) (ha : a < 2^W) (hx : x < 2^W) :
    CellStep dim (addNoCarryCom dim W cb) (state masked W cb flag s a x true)
      (state masked W cb flag s a ((a+x)%2^W) false) := by
  have hc := adder_source_cells dim W cb a x c h.width h.records_after h.records_fit ha hx
  have hn : W-2+2 = W := by have := h.width; omega
  have hf := frame_contract_at dim 0 (W-2) cb (flags masked flag s)
    (by simpa [hn] using h.records_after) (by have := h.records_fit; omega)
    (flags_fit _ _ _ _ _ _ h) (by
      intro p hp
      cases masked with
      | false => simp [flags] at hp
      | true =>
        have hp' : p = (flag, s.testBit 0) := by simpa [flags] using hp
        subst p; right; have := (h.flag_geometry rfl).1; dsimp; omega)
    (by
      intro p hp i hi
      cases masked with
      | false => simp [flags] at hp
      | true =>
        have hp' : p = (flag, s.testBit 0) := by simpa [flags] using hp
        subst p
        have := (h.flag_geometry rfl).2.2; dsimp; omega)
  rw [hn, addNoCarryComAt_zero] at hf
  have hrec : W-2+1 = W-1 := by have := h.width; omega
  rw [hrec] at hf
  intro ρ hρ
  have hfit := state_fit masked dim W cb flag s a x true h
  have hd := hc ρ (satCells_of_sub _ _ _ hfit (by
    intro p hp
    simpa only [state, tail, inputCells, dataCells, read_rail, if_true,
      List.mem_append, or_assoc] using Or.inr hp) ρ hρ)
  have hflag := hf ρ (satCells_of_sub _ _ _ hfit (by
    intro p hp
    simp only [state, tail, if_true, List.mem_append] at *
    aesop) ρ hρ)
  have hall := satCells_append hflag hd
  apply satCells_of_sub dim (flags masked flag s ++ dataCells W a ((a+x)%2^W)) _ ?_ ?_ _ hall
  · intro p hp
    exact (List.mem_append.mp hp).elim (flags_fit _ _ _ _ _ _ h p)
      (fun hp ↦ (dataCells_bound _ _ _ p hp).trans_le h.data_fit)
  · intro p hp
    simpa only [state, tail, Bool.false_eq_true, if_false, List.append_nil, dataCells, read_rail,
      List.mem_append, or_assoc] using hp

theorem xor_zero_mod (W d : Nat) : xorNN W 0 d = d%2^W := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · simp [testBit_xorNN _ _ W i hi, Nat.testBit_mod_two_pow, hi]
  · have hb := Nat.testBit_eq_false_of_lt ((xorNN_lt W 0 d).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))
    simp [Nat.testBit_mod_two_pow, hi, hb]

theorem xor_unprepare (W d : Nat) : xorNN W (d%2^W) d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · simp [testBit_xorNN _ _ W i hi, Nat.testBit_mod_two_pow, hi]
  · simpa only [Nat.zero_testBit] using Nat.testBit_eq_false_of_lt ((xorNN_lt W (d%2^W) d).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))

noncomputable def command (masked : Bool) (dim W cb d flag : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (prepGate masked W d flag))
    (Com.useq (addNoCarryCom dim W cb) (gateCom dim (prepGate masked W d flag)))

/-- All three child postconditions are used, with their state handoffs supplied here. -/
theorem sequence (masked : Bool) (dim W cb d flag s x : Nat) (c : Ctx)
    (h : Layout masked dim W cb flag) (hs : s < 2) (hx : x < 2^W) :
    CellStep dim (command masked dim W cb d flag)
      (state masked W cb flag s 0 x true)
      (state masked W cb flag s 0 ((x+amount masked s d)%2^W) false) := by
  let a := amount masked s d
  have ha : a%2^W < 2^W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hprep := prep_step masked dim W cb d flag s 0 x true c h hs (Nat.two_pow_pos _)
  rw [xor_zero_mod] at hprep
  have hadd := adder_step masked dim W cb flag s (a%2^W) x c h ha hx
  have hclear := prep_step masked dim W cb d flag s (a%2^W) ((a%2^W+x)%2^W)
    false c h hs ha
  change CellStep _ _ _ (state masked W cb flag s (xorNN W (a%2^W) a) _ false) at hclear
  rw [xor_unprepare] at hclear
  have hsum : (a%2^W+x)%2^W = (x+a)%2^W := by
    rw [Nat.mod_add_mod, Nat.add_comm]
  rw [hsum] at hadd hclear
  exact Triple.seq hprep (Triple.seq hadd hclear)

#verify_clean sequence

end FormalRV.Audit.Gidney2025.HoareConstAddChain
