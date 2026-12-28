import FormalRV.QParamSpec.Basis.MeasBasis

/-!
# Generic record-writing readout sweep

This module defines the generic record-writing sweep shared by the GE2021 and Cain–Xu readout proofs
as their semantic backbone. A single `writeCell` assigns a clean slot (`writeCell_assign`); the
classical fold `roFold` (step `roAct`) copies each wire's bit into its slot and leaves the data band
untouched (`roFold_wire`, `roFold_slot`, `roFold_slot_above`); the channel `roChain` is that fold
(`roChan`), and `roChain_eq_foldl` identifies the lowered body with `roChain`.
-/

set_option autoImplicit false
namespace FormalRV.QParamSpec.BasisReadout
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell writeCell_pureOf)

/-! ## §1  One cell — the flip is an assignment when the slot is clean. -/

/-- **A single `writeCell` assigns**, given the slot starts at `|0⟩`. -/
theorem writeCell_assign (dim j r : Nat) (hj : j < dim) (hr : r < dim) (f : BasisFn)
    (hrec : f r = false) :
    c_eval (writeCell dim j r) (pureOf dim f) = pureOf dim (update f r (f j)) := by
  -- `pureOf` is declared twice (`Corpus/Rail` and `CircTwoRailBridge`); `writeCell_pureOf` is
  --   stated over the second and this goal carries the first.  They are defeq, so an ascribed
  --   `have` takes it and `rw` then matches syntactically.
  have hwc : c_eval (writeCell dim j r) (pureOf dim f)
      = pureOf dim (if f j then update f r (!f r) else f) :=
    writeCell_pureOf dim j r hj hr f
  rw [hwc]
  by_cases h : f j = true
  · rw [ite_eq_left h, hrec, h]
    rfl
  · rw [ite_eq_right h]
    have hfj : f j = false := by cases hh : f j with
      | true => exact absurd hh h
      | false => rfl
    rw [hfj, ← hrec, update_self]

/-! ## §2  The fold, and the three facts.

Every fact is stated inside a fixed total width `N`, because the separation the `requires`
supplies is itself bounded (`∀ i j < N`). -/

/-- trip `k`: the slot takes the wire's bit.  the wire is untouched — that is the whole
difference from `mzAct`. -/
def roAct (B cb k : Nat) (g : BasisFn) : BasisFn := update g (cb + k) (g (B + k))

def roFold (B cb : Nat) (W : Nat) (f : BasisFn) : BasisFn :=
  (List.range W).foldl (fun g k => roAct B cb k g) f

theorem roFold_succ (B cb W : Nat) (f : BasisFn) :
    roFold B cb (W + 1) f = roAct B cb W (roFold B cb W f) := by
  unfold roFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- a slot the sweep has not reached yet still holds its input bit. -/
theorem roFold_slot_above (B cb : Nat) : ∀ (W : Nat) (f : BasisFn) (i : Nat), W ≤ i →
    roFold B cb W f (cb + i) = f (cb + i) := by
  intro W
  induction W with
  | zero => intro _ _ _; rfl
  | succ M ih =>
      intro f i hi
      rw [roFold_succ]
      show update (roFold B cb M f) (cb + M) _ (cb + i) = _
      rw [update_neq _ _ _ _ (by omega), ih f i (by omega)]

/-- the data band is untouched — this is where the `requires`' separation is spent. -/
theorem roFold_wire (B cb N : Nat) (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn) (k : Nat), k < N →
      roFold B cb W f (B + k) = f (B + k) := by
  intro W
  induction W with
  | zero => intro _ _ _ _; rfl
  | succ M ih =>
      intro hM f k hk
      rw [roFold_succ]
      show update (roFold B cb M f) (cb + M) _ (B + k) = _
      rw [update_neq _ _ _ _ (fun he => hsep k M hk (by omega) he), ih (by omega) f k hk]

/-- **A slot the sweep has reached holds its wire's input bit.** -/
theorem roFold_slot (B cb N : Nat) (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn) (i : Nat), i < W →
      roFold B cb W f (cb + i) = f (B + i) := by
  intro W
  induction W with
  | zero => intro _ _ _ hi; omega
  | succ M ih =>
      intro hM f i hi
      rw [roFold_succ]
      show update (roFold B cb M f) (cb + M) (roFold B cb M f (B + M)) (cb + i) = _
      by_cases him : i = M
      · subst him
        rw [update_eq]
        exact roFold_wire B cb N hsep i (by omega) f i (by omega)
      · rw [update_neq _ _ _ _ (by omega)]
        exact ih (by omega) f i (by omega)

/-! ## §3  The channel. -/

/-- the lowered body: one `writeCell` per trip. -/
noncomputable def roChain (dim B cb : Nat) : Nat → BaseCom dim
  | 0 => Com.cskip
  | n + 1 => Com.useq (roChain dim B cb n) (writeCell dim (B + n) (cb + n))

/-- **The chain is the fold.**  Its one invariant is that the slot trip `M` is about to
write is still clean, which `roFold_slot_above` supplies at every step. -/
theorem roChan (dim B cb N : Nat)
    (hwd : ∀ k : Nat, k < N → B + k < dim) (hcd : cb + N ≤ dim) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn), (∀ i : Nat, i < N → f (cb + i) = false) →
      c_eval (roChain dim B cb W) (pureOf dim f) = pureOf dim (roFold B cb W f) := by
  intro W
  induction W with
  | zero => intro _ f _; rfl
  | succ M ih =>
      intro hM f hf
      show c_eval (writeCell dim (B + M) (cb + M))
        (c_eval (roChain dim B cb M) (pureOf dim f)) = _
      rw [ih (by omega) f hf, roFold_succ]
      have hclean : roFold B cb M f (cb + M) = false := by
        rw [roFold_slot_above B cb M f M (le_refl M)]
        exact hf M (by omega)
      exact writeCell_assign dim (B + M) (cb + M) (hwd M (by omega)) (by omega) _ hclean


/-! ## §4  The lowering — the parsed body is `roChain`. -/

theorem roChain_eq_foldl (dim B cb : Nat) : ∀ n : Nat,
    roChain dim B cb n
      = (List.range n).foldl
          (fun acc k => Com.useq acc (writeCell dim (B + k) (cb + k))) Com.cskip := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      show Com.useq (roChain dim B cb m) (writeCell dim (B + m) (cb + m)) = _
      rw [ih, List.range_succ, List.foldl_append]
      rfl


end FormalRV.QParamSpec.BasisReadout
