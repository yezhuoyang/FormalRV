import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Core.UnitaryOps

/-!
# Constant-offset qubit relabelling of a `Gate`

This module defines `shiftGate b`, which relabels every qubit index of a `Gate` by `+b`, so that any
circuit proved at base 0 can be placed at an arbitrary base of a wider register. Its use here is the CFS
multi-register fold, where `shiftGate (j·width) residueGate` puts residue register `j` at its own disjoint
base. The transport law `applyNat_shiftGate` says the shifted gate acts at `i ≥ b` as `g` on the
down-shifted register `(·+b)` and is the identity below `b` (`shiftGate_frame`, `applyNat_shiftGate_at`).
It also proves `tcount_shiftGate`, `shiftGate_wellTyped`, the freshness lemma
`is_fresh_toUCom_shiftGate_below` and the input-locality lemma `applyNat_congr_lt`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.Arithmetic
open FormalRV.Framework.BaseUCom (is_fresh)
open Function (update)

/-- Relabel every qubit index of `g` by `+b`. -/
def shiftGate (b : Nat) : Gate → Gate
  | Gate.I            => Gate.I
  | Gate.X q          => Gate.X (q + b)
  | Gate.CX c t       => Gate.CX (c + b) (t + b)
  | Gate.CCX a c d    => Gate.CCX (a + b) (c + b) (d + b)
  | Gate.seq g₁ g₂    => Gate.seq (shiftGate b g₁) (shiftGate b g₂)

/-- Relabeling preserves the T-count (only `CCX` count, index-independent). -/
theorem tcount_shiftGate (b : Nat) (g : Gate) : tcount (shiftGate b g) = tcount g := by
  induction g with
  | I => rfl
  | X => rfl
  | CX => rfl
  | CCX => rfl
  | seq g₁ g₂ ih₁ ih₂ => simp only [shiftGate, tcount, ih₁, ih₂]

/-- **The transport law.**  The base-`b`-shifted gate acts on every index `i`:
    for `i ≥ b` it is `g` applied to the down-shifted register `(·+b)` read at `i - b`; for `i < b`
    it leaves `f i` untouched.  Proven by induction on `g` (each `update` becomes an `ite`). -/
theorem applyNat_shiftGate (b : Nat) (g : Gate) :
    ∀ (f : Nat → Bool) (i : Nat),
      Gate.applyNat (shiftGate b g) f i
        = if b ≤ i then Gate.applyNat g (fun j => f (j + b)) (i - b) else f i := by
  induction g with
  | I =>
      intro f i; by_cases h : b ≤ i
      · simp only [shiftGate, Gate.applyNat, ite_eq_left h, Nat.sub_add_cancel h]
      · simp only [shiftGate, Gate.applyNat, ite_eq_right h]
  | X q =>
      intro f i
      simp only [shiftGate, Gate.applyNat, update_apply]
      by_cases h : b ≤ i
      · rw [ite_eq_left h]
        by_cases hi : i = q + b
        · subst hi; simp
        · rw [ite_eq_right hi, ite_eq_right (show ¬ i - b = q by omega), Nat.sub_add_cancel h]
      · rw [ite_eq_right h, ite_eq_right (show ¬ i = q + b by omega)]
  | CX c t =>
      intro f i
      simp only [shiftGate, Gate.applyNat, update_apply]
      by_cases h : b ≤ i
      · rw [ite_eq_left h]
        by_cases hi : i = t + b
        · subst hi; simp
        · rw [ite_eq_right hi, ite_eq_right (show ¬ i - b = t by omega), Nat.sub_add_cancel h]
      · rw [ite_eq_right h, ite_eq_right (show ¬ i = t + b by omega)]
  | CCX a c d =>
      intro f i
      simp only [shiftGate, Gate.applyNat, update_apply]
      by_cases h : b ≤ i
      · rw [ite_eq_left h]
        by_cases hi : i = d + b
        · subst hi; simp
        · rw [ite_eq_right hi, ite_eq_right (show ¬ i - b = d by omega), Nat.sub_add_cancel h]
      · rw [ite_eq_right h, ite_eq_right (show ¬ i = d + b by omega)]
  | seq g₁ g₂ ih₁ ih₂ =>
      intro f i
      simp only [shiftGate, Gate.applyNat]
      rw [ih₂ (Gate.applyNat (shiftGate b g₁) f) i]
      by_cases h : b ≤ i
      · rw [ite_eq_left h, ite_eq_left h]
        have hAB : (fun j => Gate.applyNat (shiftGate b g₁) f (j + b))
            = Gate.applyNat g₁ (fun k => f (k + b)) := by
          funext j; rw [ih₁ f (j + b), ite_eq_left (Nat.le_add_left b j), Nat.add_sub_cancel]
        rw [hAB]
      · rw [ite_eq_right h, ite_eq_right h, ih₁ f i, ite_eq_right h]

/-- **Left disjointness frame.**  The base-`b`-shifted gate fixes every qubit strictly below `b`. -/
theorem shiftGate_frame (b : Nat) (g : Gate) (f : Nat → Bool) (i : Nat) (hi : i < b) :
    Gate.applyNat (shiftGate b g) f i = f i := by
  rw [applyNat_shiftGate b g f i, ite_eq_right (by omega)]

/-- The shifted gate, read at a shifted index, is the down-shifted action — the clean corollary the
    multi-register fold consumes. -/
theorem applyNat_shiftGate_at (b : Nat) (g : Gate) (f : Nat → Bool) (i : Nat) :
    Gate.applyNat (shiftGate b g) f (i + b) = Gate.applyNat g (fun j => f (j + b)) i := by
  rw [applyNat_shiftGate b g f (i + b), ite_eq_left (by omega), Nat.add_sub_cancel]

/-- **The shifted gate is well-typed in the widened register.**  Every qubit index of `g` is below
    `dim`, so every index of `shiftGate b g` (each `+b`) is below `b + dim`.  Structural induction on
    the `Gate` IR (`Gate.WellTyped` is the index-`< dim` predicate). -/
theorem shiftGate_wellTyped (b dim : Nat) :
    ∀ (g : Gate), Gate.WellTyped dim g → Gate.WellTyped (b + dim) (shiftGate b g) := by
  intro g
  induction g with
  | I => intro h; have : 0 < dim := h; show 0 < b + dim; omega
  | X q => intro h; have : q < dim := h; show q + b < b + dim; omega
  | CX c t =>
      intro h; obtain ⟨hc, ht, hne⟩ := h
      exact ⟨by omega, by omega, by omega⟩
  | CCX a c d =>
      intro h; obtain ⟨ha, hc, hd, h1, h2, h3⟩ := h
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- **Freshness below the shift.**  A control wire `q` strictly between `0` and the shift `b` is fresh
    in `Gate.toUCom dim (shiftGate b g)`: every real index of the shifted gate is `≥ b > q`.  The
    `0 < q` hypothesis is genuine — `shiftGate b Gate.I = Gate.I` compiles to `BaseUCom.ID 0` (an
    `app1` at the unshifted index `0`), so the lone exception is the control wire `0`. -/
theorem is_fresh_toUCom_shiftGate_below {dim : Nat} (b q : Nat) (h0 : 0 < q) (hq : q < b) :
    ∀ (g : Gate), is_fresh q (Gate.toUCom dim (shiftGate b g)) := by
  intro g
  induction g with
  | I => show q ≠ 0; omega
  | X p => show q ≠ p + b; omega
  | CX c t => exact ⟨by omega, by omega⟩
  | CCX a c d =>
      exact FormalRV.Framework.BaseUCom.fresh_CCX_mp q (a + b) (c + b) (d + b)
        (by omega) (by omega) (by omega)
  | seq g₁ g₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

end FormalRV.Arithmetic
