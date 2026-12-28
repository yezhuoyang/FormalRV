import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Prefix
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.BasisRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ExpMeasureRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ReadoutRow

/-!
# Statements 7-8 of `ge2021Ideal`: the two measuring rows

This module proves `top_meas`, the two measuring statements of `ge2021Ideal` on the retained state.
Each measuring call enters through its per-word row and its command's well-formedness only. On any
positive state with clear copy band and record bands, the exponent records after both statements
read the exponent band's distribution before them, the exponent band and the scratch cells end
clear, and the trace is kept.
-/

set_option autoImplicit false

/-! ## `ge2021Ideal`, statements 7-8: the two measuring rows on the retained state

Each measuring call enters through its per-word row and its command's well-formedness only. On any
positive state with clear copy band and record bands, the exponent records after both statements
read the exponent band's distribution before them, the exponent band and the scratch cells end
clear, and the trace is kept. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

theorem cells_zeroBand {x b n : Nat} :
    Cells (zeroBandCells b n) x ↔ ∀ i, i < n → x.testBit (b + i) = false := by
  constructor
  · intro h i hi
    exact h (b + i, false) ((mem_zeroBandCells _ _ _).mpr ⟨i, hi, rfl⟩)
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    exact h i hi

theorem zeroBand_lt {b n dim : Nat} (h : b + n ≤ dim) : ∀ p ∈ zeroBandCells b n, p.1 < dim := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

theorem cells_append {L M : List (Nat × Bool)} {x : Nat} :
    Cells (L ++ M) x ↔ Cells L x ∧ Cells M x := by
  constructor
  · intro h; exact ⟨fun p hp ↦ h p (List.mem_append_left _ hp),
      fun p hp ↦ h p (List.mem_append_right _ hp)⟩
  · rintro ⟨h1, h2⟩ p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h1 p hp
    · exact h2 p hp

/-- statements 7 and 8 on the retained state -/
theorem top_meas {dim n xw rb cb7 cb8 RW ab : Nat} (Zc : List (Nat × Bool))
    (hxr : xw + n ≤ rb) (hrc : rb + n ≤ cb7) (hcc : cb7 + n ≤ cb8) (hfit : cb8 + RW ≤ dim)
    (hab : ab + RW ≤ cb7)
    (hZ : ∀ p ∈ Zc, p.1 < dim ∧ (p.1 < xw ∨ xw + n ≤ p.1) ∧ p.1 < cb8 ∧
      (p.1 < rb ∨ rb + n ≤ p.1) ∧ (p.1 < cb7 ∨ cb7 + n ≤ p.1))
    (C7 C8 : BaseCom dim) (hOK7 : ComOK C7) (hOK8 : ComOK C8)
    (a7 : ∀ z, z < 2 ^ dim →
      c_eval C7 (word dim (emPN rb cb7 n z) * (word dim (emPN rb cb7 n z))ᴴ) =
        word dim (emQN xw rb cb7 n z) * (word dim (emQN xw rb cb7 n z))ᴴ)
    (a8 : ∀ z, z < 2 ^ dim → c_eval C8 (word dim (roPN cb8 RW z) * (word dim (roPN cb8 RW z))ᴴ) =
      word dim (roQN ab cb8 RW z) * (word dim (roQN ab cb8 RW z))ᴴ)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hL : satCells dim (zeroBandCells rb n ++ zeroBandCells cb7 n ++ zeroBandCells cb8 RW ++ Zc)
      ρ) :
    (∀ w, w < 2 ^ n → bandReadsProb dim (strideWires cb7 1 n) w (c_eval C8 (c_eval C7 ρ)) =
      bandReadsProb dim (strideWires xw 1 n) w ρ) ∧
    satCells dim (zeroBandCells xw n ++ Zc) (c_eval C8 (c_eval C7 ρ)) ∧
    Matrix.trace (c_eval C8 (c_eval C7 ρ)) = Matrix.trace ρ ∧
    (c_eval C8 (c_eval C7 ρ)).PosSemidef := by
  have hZlt : ∀ p ∈ Zc, p.1 < dim := fun p hp ↦ (hZ p hp).1
  set L7 := zeroBandCells rb n ++ zeroBandCells cb7 n with hL7
  set L8 := zeroBandCells cb8 RW with hL8
  have lt7 : ∀ p ∈ L7, p.1 < dim := fit_app (zeroBand_lt (by omega)) (zeroBand_lt (by omega))
  have lt8 : ∀ p ∈ L8, p.1 < dim := zeroBand_lt hfit
  have ltE : ∀ p ∈ zeroBandCells xw n, p.1 < dim := zeroBand_lt (by omega)
  -- statement 7 on its admitted words
  have h7 : ∀ x, x < 2 ^ dim → Cells L7 x →
      c_eval C7 (word dim x * (word dim x)ᴴ) = word dim (emQN xw rb cb7 n x) *
        (word dim (emQN xw rb cb7 n x))ᴴ := by
    intro x hx hc
    obtain ⟨hr, hcb⟩ := cells_append.mp hc
    have hp : emPN rb cb7 n x = x := by
      unfold emPN
      rw [setRegN_zero_self (fun S hS ↦ by
          rw [testBit_setRegN, ite_eq_right (by omega)]; exact (cells_zeroBand.mp hcb) S hS),
        setRegN_zero_self (fun S hS ↦ (cells_zeroBand.mp hr) S hS)]
    rw [← a7 x hx, hp]
  have q7 : ∀ x q, (emQN xw rb cb7 n x).testBit q = if cb7 ≤ q ∧ q < cb7 + n then
      x.testBit (xw + (q - cb7)) else if rb ≤ q ∧ q < rb + n then x.testBit (xw + (q - rb))
      else if xw ≤ q ∧ q < xw + n then false else x.testBit q := fun x q ↦ emQN_bit hxr hrc
  -- statement 8 on its admitted words
  have h8 : ∀ x, x < 2 ^ dim → Cells L8 x →
      c_eval C8 (word dim x * (word dim x)ᴴ) = word dim (roQN ab cb8 RW x) *
        (word dim (roQN ab cb8 RW x))ᴴ := by
    intro x hx hc
    have hp : roPN cb8 RW x = x := setRegN_zero_self (fun S hS ↦ (cells_zeroBand.mp hc) S hS)
    rw [← a8 x hx, hp]
  have q8 : ∀ x q, (q < cb8 ∨ cb8 + RW ≤ q) → (roQN ab cb8 RW x).testBit q = x.testBit q :=
    fun x q hq ↦ by unfold roQN; exact testBit_setRegN_out hq
  -- the state after statement 7
  have hρL7 : satCells dim L7 ρ := satCells_of_sub dim _ _
    (fit_app (fit_app lt7 lt8) hZlt) (fun p hp ↦ List.mem_append_left _
      (List.mem_append_left _ hp)) ρ hL
  have hρ7 := c_eval_psd_preserving C7 ρ hρ
  have S7 : satCells dim (L8 ++ zeroBandCells xw n ++ Zc) (c_eval C7 ρ) := by
    apply cells_of_wordAction (L7 ++ L8 ++ Zc) _ (fit_app (fit_app lt7 lt8) hZlt)
      (fit_app (fit_app lt8 ltE) hZlt) C7 (emQN xw rb cb7 n) _ _ ρ hρ hL
    · intro x hx hc
      exact h7 x hx (cells_append.mp (cells_append.mp hc).1).1
    · intro x hx hc
      obtain ⟨h78, hz⟩ := cells_append.mp hc
      obtain ⟨_, h8c⟩ := cells_append.mp h78
      refine cells_append.mpr ⟨cells_append.mpr ⟨?_, ?_⟩, ?_⟩
      · refine cells_zeroBand.mpr (fun i hi ↦ ?_)
        rw [q7, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (cells_zeroBand.mp h8c) i hi
      · refine cells_zeroBand.mpr (fun i hi ↦ ?_)
        rw [q7, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · intro p hp
        have := hZ p hp
        rw [q7, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hz p hp
  refine ⟨fun w hw ↦ ?_, ?_, ?_, c_eval_psd_preserving C8 _ hρ7⟩
  · -- the exponent records: statement 8 keeps them, statement 7 copies the exponent band
    rw [marginal_of_wordAction (B := cb7) (by omega) (by omega) L8 lt8 C8 hOK8
        (roQN ab cb8 RW) h8 (fun x _ _ i hi ↦ q8 x _ (by omega)) _
        (satCells_of_sub dim _ _ (fit_app (fit_app lt8 ltE) hZlt)
          (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) _ S7) w hw,
      marginal_of_wordAction (B := xw) (by omega) (by omega) L7 lt7 C7 hOK7
        (emQN xw rb cb7 n) h7 (fun x _ _ i hi ↦ by
          rw [q7, ite_eq_left (by omega)]; congr 1; omega) ρ hρL7 w hw]
  · apply cells_of_wordAction (L8 ++ zeroBandCells xw n ++ Zc) _
      (fit_app (fit_app lt8 ltE) hZlt) (fit_app ltE hZlt) C8 (roQN ab cb8 RW) _ _
      (c_eval C7 ρ) hρ7 S7
    · intro x hx hc
      exact h8 x hx (cells_append.mp (cells_append.mp hc).1).1
    · intro x hx hc
      obtain ⟨h8e, hz⟩ := cells_append.mp hc
      obtain ⟨_, he⟩ := cells_append.mp h8e
      refine cells_append.mpr ⟨cells_zeroBand.mpr (fun i hi ↦ ?_), fun p hp ↦ ?_⟩
      · rw [q8 x _ (by omega)]; exact (cells_zeroBand.mp he) i hi
      · have := hZ p hp
        rw [q8 x _ (by omega)]; exact hz p hp
  · rw [c_eval_trace_preserving hOK8, c_eval_trace_preserving hOK7]

#verify_clean top_meas

end FormalRV.Audit.SharedGadgets.FullState
