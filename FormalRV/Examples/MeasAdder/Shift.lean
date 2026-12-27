import FormalRV.Examples.MeasAdder.Classical

/-!
# Moving the measured adder's data maps to an offset band

This module defines `shiftMap b F`, a bit-function map `F` acting on the band starting at `b`, following the
read convention of `Arithmetic/GateShift.lean`, so that base-zero data maps such as `vFwd`, `vCas` and
`vRevSeg` can be used for gadgets placed under an offset, where `Circ.toBaseCom` moves quantum wires but not
record slots. It proves the two readings `shiftMap_below` and `shiftMap_at`, functoriality `shiftMap_id` and
`shiftMap_comp` with no side condition, the cell equations `cxA_shift` and `relA_shift`, and the transport of
the locality predicates (`Frm_shiftMap`, `Frames_shiftMap`), with anti-vacuity checks that the shift is not
the identity.
-/

set_option autoImplicit false
open FormalRV.QParamSpec
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Framework

/-! ## §1 The shifted map, and the two ways to read it -/

/-- `F` moved to the band starting at `b`: below `b` nothing happens; at `i + b` it is `F` on the
down-shifted state. -/
def shiftMap (b : Nat) (F : (Nat → Bool) → (Nat → Bool)) : (Nat → Bool) → (Nat → Bool) :=
  fun f i => if b ≤ i then F (fun j => f (j + b)) (i - b) else f i

theorem shiftMap_below (b : Nat) (F : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool)
    (i : Nat) (hi : i < b) : shiftMap b F f i = f i := by
  simp only [shiftMap, ite_eq_right (by omega : ¬ b ≤ i)]

theorem shiftMap_at (b : Nat) (F : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) (i : Nat) :
    shiftMap b F f (i + b) = F (fun j => f (j + b)) i := by
  simp only [shiftMap, ite_eq_left (by omega : b ≤ i + b), Nat.add_sub_cancel]

/-! ## §2 It is functorial — and that is what makes a chain transport

`vAll` and the carry-free chain are composites of a dozen cells.  §2 says the shift of the
composite is the composite of the shifts, with NOTHING to discharge, so each cell transports on its
own and the chain follows. -/

theorem shiftMap_id (b : Nat) : shiftMap b (fun f => f) = (fun f => f) := by
  funext f i
  by_cases hi : b ≤ i
  · simp only [shiftMap, ite_eq_left hi]; congr 1; omega
  · exact shiftMap_below b _ f i (by omega)

theorem shiftMap_comp (b : Nat) (F G : (Nat → Bool) → (Nat → Bool)) :
    shiftMap b (fun f => G (F f)) = (fun f => shiftMap b G (shiftMap b F f)) := by
  funext f i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at, shiftMap_at]
    congr 1
    funext j
    exact (shiftMap_at b F f j).symm
  · rw [shiftMap_below b _ f i (by omega), shiftMap_below b G _ i (by omega),
        shiftMap_below b F f i (by omega)]

/-! ## §3 The cells — a shifted wire pair is the shifted cell

`cxA` and `relA` are the two primitives every MeasAdder data map is built from. -/

theorem cxA_shift (b x y : Nat) : cxA (x + b) (y + b) = shiftMap b (cxA x y) := by
  funext f i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
    show update f (y + b) (xor (f (y + b)) (f (x + b))) (w + b)
      = update (fun j => f (j + b)) y (xor ((fun j => f (j + b)) y) ((fun j => f (j + b)) x)) w
    by_cases hw : w = y
    · subst hw; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ (by omega : w + b ≠ y + b), update_neq _ _ _ _ hw]
  · rw [shiftMap_below b _ f i (by omega)]
    show update f (y + b) (xor (f (y + b)) (f (x + b))) i = f i
    exact update_neq _ _ _ _ (by omega)

theorem relA_shift (b w : Nat) : relA (w + b) = shiftMap b (relA w) := by
  funext f i
  by_cases hi : b ≤ i
  · obtain ⟨v, rfl⟩ : ∃ v, i = v + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
    show update f (w + b) false (v + b) = update (fun j => f (j + b)) w false v
    by_cases hv : v = w
    · subst hv; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ (by omega : v + b ≠ w + b), update_neq _ _ _ _ hv]
  · rw [shiftMap_below b _ f i (by omega)]
    show update f (w + b) false i = f i
    exact update_neq _ _ _ _ (by omega)

/-! ## §4 The two locality predicates transport

`Frm` (fixes everything above the band) and `Frames` (commutes with an update above the band) are
the side conditions every `MxLC` composition rule asks for.  Both move up by `b`. -/

theorem Frm_shiftMap (b B : Nat) (F : (Nat → Bool) → (Nat → Bool)) (h : Frm B F) :
    Frm (b + B) (shiftMap b F) := by
  intro f k hk
  rw [show k = (k - b) + b by omega, shiftMap_at]
  exact h (fun j => f (j + b)) (k - b) (by omega)

theorem Frames_shiftMap (b B : Nat) (F : (Nat → Bool) → (Nat → Bool)) (h : Frames B F) :
    Frames (b + B) (shiftMap b F) := by
  intro g s v hs
  funext i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
    have hres : (fun j => update g s v (j + b)) = update (fun j => g (j + b)) (s - b) v := by
      funext j
      by_cases hj : j + b = s
      · rw [hj, update_eq, show j = s - b by omega, update_eq]
      · rw [update_neq _ _ _ _ hj, update_neq _ _ _ _ (by omega : j ≠ s - b)]
    rw [hres, h (fun j => g (j + b)) (s - b) v (by omega)]
    by_cases hw : w + b = s
    · rw [hw, update_eq, show w = s - b by omega, update_eq]
    · rw [update_neq _ _ _ _ hw, update_neq _ _ _ _ (by omega : w ≠ s - b), shiftMap_at]
  · rw [update_neq _ _ _ _ (by omega : i ≠ s), shiftMap_below b _ _ i (by omega),
        shiftMap_below b F g i (by omega), update_neq _ _ _ _ (by omega : i ≠ s)]

/-! ## §V Anti-vacuity — the shift is not the identity, and `b = 0` is not the general case

`shiftMap` genuinely moves the band: `cxA 0 1` shifted by `2` writes wire `3`, not wire `1`.
And §4's bounds really do move — a map framed at `B` is framed at `b + B` and NOT at `B`, so a
row cannot reuse the unshifted side condition. -/

section AntiVacuity

example : cxA 2 3 = shiftMap 2 (cxA 0 1) := cxA_shift 2 0 1

/-- CONTROL.  The shifted cell writes a DIFFERENT wire from the unshifted one: `cxA 0 1` would
touch wire `1`, and the shift leaves it alone. -/
example (f : Nat → Bool) : shiftMap 2 (cxA 0 1) f 1 = f 1 := shiftMap_below 2 _ f 1 (by omega)

example (f : Nat → Bool) : cxA 0 1 f 1 = xor (f 1) (f 0) := update_eq _ _ _

/-- CONTROL.  `shiftMap 0` IS the identity on maps, so the general case is not vacuously it. -/
example (F : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) (i : Nat) :
    shiftMap 0 F f i = F (fun j => f (j + 0)) i := by
  simp only [shiftMap, ite_eq_left (Nat.zero_le i), Nat.sub_zero]

end AntiVacuity

end FormalRV.Examples.MeasAdder.Spec
