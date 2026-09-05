/-
  FormalRV.Examples.MeasAdder.Shift — **A DATA MAP MOVED TO A BASE.**

  `70_Gidney2025.prog` writes five step gadgets under an offset (`@ shift(dlogBase)`), and
  `Circ.toBaseCom` applies it with its own accumulator: every QUANTUM wire becomes `off + q`, while
  the RECORD index deliberately does not move (`toBaseCom`'s `.measure` arm says so).  So an
  offset gadget's channel is the base-zero one on a moved band, with the same record slots.

  The circuit side of that is already offset-ready: `fpCell dim off k`, `ncCell dim off N CB k`,
  `ma_cx_chan dim a b` and `mxInto_chan_mixture dim j s` all take arbitrary wires, and
  `MxLC_revLoop` is generic over the cell.  What is base-zero is the **DATA MAPS** — `vFwd`, `vCas`,
  `vRevSeg`, `vMFirst` are built from `cxA 2 3`, `relA 2` and friends, with absolute indices.

  `shiftMap b F` is the missing half: `F` acting on the band starting at `b`.

  ★★ **THE CONVENTION IS `Arithmetic/GateShift.lean`'s, DELIBERATELY.**  That file already shifts a
  `Gate` (`shiftGate b`, `applyNat_shiftGate`), and it reads a shifted state as `fun j => f (j + b)`
  at index `i - b` under `b ≤ i`.  ⚠ There is ALSO a `QParam.GateLang.gateShift` with the OPPOSITE
  argument order (`off + q`), so index expressions from the two lanes are not syntactically equal.
  Matching `GateShift` keeps this file on one side of that split rather than inventing a third.

  ⚠ **§2's `shiftMap_comp` NEEDS NO SIDE CONDITION**, which is the fact that makes the whole
  approach work: a composite map shifts by shifting each factor, so `vAll`-style chains transport
  factor by factor with nothing to discharge.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.MeasAdder.Classical
set_option autoImplicit false
open FormalRV.QParamSpec
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Framework

/-! ## §1 THE SHIFTED MAP, AND THE TWO WAYS TO READ IT -/

/-- `F` moved to the band starting at `b`: below `b` nothing happens; at `i + b` it is `F` on the
down-shifted state. -/
def shiftMap (b : Nat) (F : (Nat → Bool) → (Nat → Bool)) : (Nat → Bool) → (Nat → Bool) :=
  fun f i => if b ≤ i then F (fun j => f (j + b)) (i - b) else f i

theorem shiftMap_below (b : Nat) (F : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool)
    (i : Nat) (hi : i < b) : shiftMap b F f i = f i := by
  simp only [shiftMap, if_neg (by omega : ¬ b ≤ i)]

theorem shiftMap_at (b : Nat) (F : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) (i : Nat) :
    shiftMap b F f (i + b) = F (fun j => f (j + b)) i := by
  simp only [shiftMap, if_pos (by omega : b ≤ i + b), Nat.add_sub_cancel]

/-! ## §2 IT IS FUNCTORIAL — and that is what makes a CHAIN transport

`vAll` and the carry-free chain are composites of a dozen cells.  §2 says the shift of the
composite is the composite of the shifts, with NOTHING to discharge, so each cell transports on its
own and the chain follows. -/

theorem shiftMap_id (b : Nat) : shiftMap b (fun f => f) = (fun f => f) := by
  funext f i
  by_cases hi : b ≤ i
  · simp only [shiftMap, if_pos hi]; congr 1; omega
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

/-! ## §3 THE CELLS — a shifted wire pair IS the shifted cell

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

/-! ## §4 THE TWO LOCALITY PREDICATES TRANSPORT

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

/-! ## §V ANTI-VACUITY — the shift is not the identity, and `b = 0` is not the general case

★ `shiftMap` genuinely moves the band: `cxA 0 1` shifted by `2` writes wire `3`, not wire `1`.
★ And §4's bounds really do move — a map framed at `B` is framed at `b + B` and NOT at `B`, so a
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
  simp only [shiftMap, if_pos (Nat.zero_le i), Nat.sub_zero]

end AntiVacuity

end FormalRV.Examples.MeasAdder.Spec
