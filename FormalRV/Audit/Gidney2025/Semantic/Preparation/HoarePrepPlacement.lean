import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepCallCells
import FormalRV.Arithmetic.GateShift

/-!
# Placing the preparation contracts at a caller base

This module places the existing preparation source contracts using the maintained gate-shift law and
cell-support rules; no preparation arithmetic is reproved here. `gate_contract_at` transports a gate
contract through its classical shift law, `source_cells` consumes the actual source Block at its local
coordinates and places its input and output assertions, including the conditional preparation's control
flag, and `frame` shows that the placed preparation changes only its placed read rail, so later physical
records and the conditional flag survive preparation and unpreparation.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoarePrepPlacement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open HoarePrepCallCells HoarePrepContracts

def shiftCells (off : Nat) (L : List (Nat × Bool)) : List (Nat × Bool) :=
  L.map (fun p ↦ (off+p.1, p.2))

theorem shift_fit (dim off inner : Nat) (L : List (Nat × Bool))
    (hfit : off+inner ≤ dim) (hL : ∀ p ∈ L, p.1 < inner) :
    ∀ p ∈ shiftCells off L, p.1 < dim := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := hL q hq
  dsimp; omega

/-- Transport an existing gate contract through its existing classical shift law.
The final support rule permits arbitrary matrices on all unnamed caller wires. -/
theorem gate_contract_at (dim off inner : Nat) (g : Gate) (L M : List (Nat × Bool))
    (hwt : Gate.WellTyped inner g) (hfit : off+inner ≤ dim)
    (hL : ∀ p ∈ L, p.1 < inner) (hM : ∀ p ∈ M, p.1 < inner)
    (h : CellStep inner (gateCom inner g) L M) :
    CellStep dim (gateCom dim (shiftGate off g)) (shiftCells off L) (shiftCells off M) := by
  have hshift : Gate.WellTyped dim (shiftGate off g) :=
    Gate.WellTyped.mono (shiftGate_wellTyped off inner g hwt) hfit
  apply CellStep.ofMeet _ _ (IsPairChannel.gateCom _ _ hshift) _ _
    (shift_fit dim off inner L hfit hL) (shift_fit dim off inner M hfit hM)
  intro f hf
  rw [cellsInd_eq_one_iff] at hf ⊢
  let down : BasisFn := fun i ↦ f (off+i)
  have hin : satCells inner L (pureOf inner down) := satCells_pure_of_meets _ _ hL down (by
    intro p hp
    exact hf (off+p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have hout := h _ hin
  rw [c_eval_gateCom g hwt down] at hout
  have hm := meets_of_satCells_pure inner M hM (Gate.applyNat g down) hout
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change Gate.applyNat (shiftGate off g) f (off+q.1) = q.2
  rw [Nat.add_comm off q.1, applyNat_shiftGate_at]
  simpa only [down, Nat.add_comm] using! hm q hq

theorem prep_wellTyped (masked : Bool) (dim W d flag : Nat)
    (hdim : 0 < dim) (hW : 3*W ≤ dim)
    (hflag : masked = true → flag < dim ∧ ∀ i < W, flag ≠ 3*i) :
    Gate.WellTyped dim (prepGate masked W d flag) := by
  cases masked with
  | false => exact prepareConstRead_wt_at dim W d hdim hW
  | true =>
    exact prepareMaskedConstRead_wt_at dim W d flag hdim hW
      (hflag rfl).1 (hflag rfl).2

/-- Consume the actual source Block at its local coordinates, then place its entire
input and output assertions, including the conditional preparation's control flag. -/
theorem source_cells (masked : Bool) (dim off W d flag s x : Nat) (c : Ctx)
    (hs : s < 2) (hx : x < 2^W) (hoff : off < dim) (hW : off+3*W ≤ dim)
    (hflag : masked = true → off+flag < dim ∧ ∀ i < W, flag ≠ 3*i) :
    CellStep dim (gateCom dim (shiftGate off (prepGate masked W d flag)))
      (shiftCells off (flags masked flag s ++ readCells W x))
      (shiftCells off (flags masked flag s ++ readCells W (xorNN W x (amount masked s d)))) := by
  have hw : 3*W ≤ dim-off := by omega
  have hf : masked = true → flag < dim-off ∧ ∀ i < W, flag ≠ 3*i := by
    intro hm; obtain ⟨hf,hs⟩ := hflag hm; exact ⟨by omega,hs⟩
  have fit (a : Nat) : ∀ p ∈ flags masked flag s ++ readCells W a, p.1 < dim-off := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · cases masked with
      | false => simp [flags] at hp
      | true =>
        have he : p = (flag,s.testBit 0) := by simpa [flags] using! hp
        subst p; exact (hf rfl).1
    · exact readCells_fit _ _ _ hw p hp
  exact gate_contract_at dim off (dim-off) _ _ _
    (prep_wellTyped masked _ W d flag (by omega) hw hf) (by omega) (fit _) (fit _)
    (HoarePrepCallCells.source_cells masked (dim-off) W d flag s x c hs hx hw hf)

/-- The placed preparation changes only its placed read rail. In particular, later
physical records and the conditional flag survive preparation and unpreparation. -/
theorem frame (masked : Bool) (dim off W d flag : Nat) (L : List (Nat × Bool))
    (hoff : off < dim) (hW : off+3*W ≤ dim)
    (hflag : masked = true → off+flag < dim ∧ ∀ i < W, flag ≠ 3*i)
    (hL : ∀ p ∈ L, p.1 < dim)
    (hread : ∀ p ∈ L, ∀ i < W, p.1 ≠ off+3*i) :
    CellStep dim (gateCom dim (shiftGate off (prepGate masked W d flag))) L L := by
  have hw : Gate.WellTyped (dim-off) (prepGate masked W d flag) :=
    prep_wellTyped masked _ W d flag (by omega) (by omega) (by
      intro hm; obtain ⟨hf,hs⟩ := hflag hm; exact ⟨by omega,hs⟩)
  have hs : Gate.WellTyped dim (shiftGate off (prepGate masked W d flag)) :=
    Gate.WellTyped.mono (shiftGate_wellTyped off (dim-off) _ hw) (by omega)
  apply CellStep.ofMeet _ _ (IsPairChannel.gateCom _ _ hs) L L hL hL
  intro f hf
  rw [cellsInd_eq_one_iff] at hf ⊢
  intro p hp
  rw [applyNat_shiftGate]
  by_cases hbase : off ≤ p.1
  · rw [ite_eq_left hbase]
    have hdis : ∀ i < W, p.1-off ≠ 3*i := by
      intro i hi; have := hread p hp i hi; omega
    cases masked with
    | false =>
      rw [show prepGate false W d flag = prepareConstRead W d from rfl,
        prepareConstRead_preserves_outside W d _ _ hdis, Nat.sub_add_cancel hbase]
      exact hf p hp
    | true =>
      rw [show prepGate true W d flag = prepareMaskedConstRead W d flag from rfl,
        prepareMaskedConstRead_preserves_outside W d flag _ _ hdis, Nat.sub_add_cancel hbase]
      exact hf p hp
  · rw [ite_eq_right hbase]; exact hf p hp

#verify_clean source_cells
#verify_clean frame

end FormalRV.Audit.Gidney2025.HoarePrepPlacement
