import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra

/-!
# Reordering operations around measurement records

This module reorders operations around explicit physical measurement records using the wire-avoidance
and fold rules: `c_eval_app1_comm_of_avoids`, `c_eval_writeCell_comm_of_avoids` and
`c_eval_xRead_comm_of_avoids` commute avoiding commands, `ComAvoids.ascCom` and `ComAvoids.czGridCom`
give avoidance facts, and `two_sweeps_fuse` fuses two sweeps. No measurement or circuit semantics is
defined here.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open Matrix

/-- A command avoiding a wire commutes with a one-qubit operation on that wire. -/
theorem c_eval_app1_comm_of_avoids {dim q : Nat} {C : BaseCom dim}
    (h : ComAvoids q C) (u : BaseUnitary 1) (ρ : DensityMat dim) :
    c_eval C (c_eval (Com.embedU (UCom.app1 u q)) ρ) =
      c_eval (Com.embedU (UCom.app1 u q)) (c_eval C ρ) := by
  cases u with
  | R a b c => exact c_eval_pad_conj_of_avoids h (rotation a b c) ρ

/-- Explicit record-writing measurement commutes with a command avoiding both wires. -/
theorem c_eval_writeCell_comm_of_avoids {dim q r : Nat} {C : BaseCom dim}
    (hq : ComAvoids q C) (hr : ComAvoids r C) (ρ : DensityMat dim) :
    c_eval C (c_eval (writeCell dim q r) ρ) =
      c_eval (writeCell dim q r) (c_eval C ρ) := by
  have hP (b : Bool) (σ : DensityMat dim) :
      c_eval C (BaseUCom.proj q dim b * σ * (BaseUCom.proj q dim b)ᴴ) =
        BaseUCom.proj q dim b * c_eval C σ * (BaseUCom.proj q dim b)ᴴ :=
    c_eval_pad_conj_of_avoids hq (BaseUCom.bool_to_matrix b) σ
  have hX (σ : DensityMat dim) :
      c_eval C (c_eval (Com.embedU (BaseUCom.X r)) σ) =
        c_eval (Com.embedU (BaseUCom.X r)) (c_eval C σ) :=
    c_eval_app1_comm_of_avoids hr _ σ
  change c_eval C
      (c_eval (Com.embedU (BaseUCom.X r))
        (BaseUCom.proj q dim true * ρ * (BaseUCom.proj q dim true)ᴴ) +
        BaseUCom.proj q dim false * ρ * (BaseUCom.proj q dim false)ᴴ) = _
  rw [c_eval_add, hX, hP, hP]
  rfl

/-- The Hadamard and subsequent write keep the data wire and record wire distinct. -/
theorem c_eval_xRead_comm_of_avoids {dim q r : Nat} {C : BaseCom dim}
    (hq : ComAvoids q C) (hr : ComAvoids r C) (ρ : DensityMat dim) :
    c_eval C (c_eval (Com.useq (Com.embedU (BaseUCom.H q)) (writeCell dim q r)) ρ) =
      c_eval (Com.useq (Com.embedU (BaseUCom.H q)) (writeCell dim q r)) (c_eval C ρ) := by
  change c_eval C (c_eval (writeCell dim q r) (c_eval (Com.embedU (BaseUCom.H q)) ρ)) = _
  have hH : c_eval C (c_eval (Com.embedU (BaseUCom.H q)) ρ) =
      c_eval (Com.embedU (BaseUCom.H q)) (c_eval C ρ) :=
    c_eval_app1_comm_of_avoids hq _ ρ
  rw [c_eval_writeCell_comm_of_avoids hq hr, hH]
  rfl

/-- An ascending product avoids a wire when each executed cell avoids it. -/
theorem ComAvoids.ascCom {dim q : Nat} (cell : Nat → BaseCom dim) (n : Nat)
    (h : ∀ i, i < n → ComAvoids q (cell i)) :
    ComAvoids q (FormalRV.QParamSpec.BasisAsc.ascCom dim cell n) := by
  induction n with
  | zero => exact .cskip
  | succ n ih => exact .useq (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- The existing masked CZ grid touches only its two input bands. -/
theorem ComAvoids.czGridCom {dim q : Nat} (msk : Nat → Nat → Bool)
    (lo hi : Nat → Nat) (nL nH : Nat)
    (hl : ∀ i, i < nL → q ≠ lo i) (hh : ∀ j, j < nH → q ≠ hi j) :
    ComAvoids q (FormalRV.QParamSpec.BasisCZ.czGridCom dim msk lo hi nL nH) := by
  apply ComAvoids.ascCom
  intro i hi'
  apply ComAvoids.ascCom
  intro j hj
  unfold FormalRV.QParamSpec.BasisCZ.czCell
  split
  · apply ComAvoids.embedU
    change (q ≠ lo i) ∧ ((q ≠ lo i ∧ q ≠ hi j) ∧
      ((q ≠ hi j) ∧ ((q ≠ lo i ∧ q ≠ hi j) ∧ (q ≠ hi j))))
    exact ⟨hl i hi', ⟨⟨hl i hi', hh j hj⟩, ⟨hh j hj, ⟨⟨hl i hi', hh j hj⟩, hh j hj⟩⟩⟩⟩
  · exact .cskip

/-- Two sweeps are the existing three-sweep rule with an empty final action. -/
theorem two_sweeps_fuse {dim : Nat} (M C F : Nat → BaseCom dim)
    (l : List Nat) (hnd : l.Nodup)
    (hf : ∀ i ∈ l, c_equiv (Com.useq (M i) (C i)) (F i))
    (hcm : ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
      c_equiv (Com.useq (C i) (M j)) (Com.useq (M j) (C i))) :
    c_equiv (Com.useq (blockProd M l) (blockProd C l)) (blockProd F l) := by
  have hid (l : List Nat) (ρ : DensityMat dim) :
      c_eval (blockProd (fun _ => (Com.cskip : BaseCom dim)) l) ρ = ρ := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [blockProd_cons_at]; exact ih
  have h := three_sweeps_fuse M C (fun _ => Com.cskip) F l hnd
    (fun i hi => hf i hi) hcm (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  funext ρ
  have he := at_state h ρ
  change c_eval (blockProd (fun _ => Com.cskip) l)
    (c_eval (blockProd C l) (c_eval (blockProd M l) ρ)) = _ at he
  rw [hid] at he
  exact he

#verify_clean c_eval_app1_comm_of_avoids
#verify_clean c_eval_writeCell_comm_of_avoids
#verify_clean c_eval_xRead_comm_of_avoids
#verify_clean ComAvoids.czGridCom
#verify_clean two_sweeps_fuse

end FormalRV.QParamSpec.Hoare
