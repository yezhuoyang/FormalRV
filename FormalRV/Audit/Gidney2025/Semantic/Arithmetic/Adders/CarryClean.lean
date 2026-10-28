import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdders

/-!
# The carry-free adder chain leaves the carry band clean

This module proves that the carry-free measured adder chain of Gidney 2025 returns a clean carry band
(`ncChain_carry_clean`): a clean carry band in, a clean carry band out. `gLoop2Step` runs two measured
adders in sequence, and the second one's arithmetic (`condAddGate_state_eq_tight`) needs an input whose
carries are zero, so the first one's output carries must be pinned. The proof reads the definitions:
`vFwd J` writes carries `0 … J` (`vFwd_carry_above`), `vCas W` writes target wires only (`vCas_carry`),
`vRevSeg J J` clears its own carries (`vRevSeg_carry_cleared`, via `vMInt_carry_self`), and `vMFirst` clears
carry `0` (`vMFirst_carry_zero`); carry `J+1`, never computed, keeps its input value (`ncChain_carry_top`).
The zero-carry input hypothesis is required: with arbitrary input carries, 32 of the 64 width-2 states come
out with a dirty carry band (§V). It is what `basisOf` prepares, since a row's `assumes` names only the
target band.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.CarryClean

open FormalRV.Framework
open FormalRV.Arithmetic (carry_idx)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Examples.MeasAdder.Spec

/-! ## §1 The two measured cells, at the carry band -/

theorem vMInt_carry_self (i : Nat) (g : BasisFn) : vMInt i g (carry_idx i) = false := by
  show relA (3 * i + 2) _ (carry_idx i) = false
  show update _ (3 * i + 2) false (carry_idx i) = false
  rw [show carry_idx i = 3 * i + 2 from rfl, update_eq]

theorem vMInt_carry_other (i j : Nat) (g : BasisFn) (h : j ≠ i) :
    vMInt i g (carry_idx j) = g (carry_idx j) := by
  show relA (3 * i + 2)
      (cxA (3 * (i - 1) + 2) (3 * i + 2)
        (cxA (3 * i + 2) (3 * (i + 1)) (cxA (3 * i + 2) (3 * (i + 1) + 1) g))) (carry_idx j)
    = g (carry_idx j)
  have e : carry_idx j = 3 * j + 2 := rfl
  rw [e]
  show update _ (3 * i + 2) false (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * i + 2)]
  show update _ (3 * i + 2) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * i + 2)]
  show update _ (3 * (i + 1)) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * (i + 1))]
  show update _ (3 * (i + 1) + 1) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * (i + 1) + 1)]

theorem vMFirst_carry_zero (g : BasisFn) : vMFirst g (carry_idx 0) = false := by
  show relA 2 _ (carry_idx 0) = false
  show update _ 2 false (carry_idx 0) = false
  rw [show carry_idx 0 = 2 from rfl, update_eq]

theorem vMFirst_carry_other (j : Nat) (g : BasisFn) (h : j ≠ 0) :
    vMFirst g (carry_idx j) = g (carry_idx j) := by
  show relA 2 (cxA 2 3 (cxA 2 4 g)) (carry_idx j) = g (carry_idx j)
  have e : carry_idx j = 3 * j + 2 := rfl
  rw [e]
  show update _ 2 false (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 2)]
  show update _ 3 _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3)]
  show update _ 4 _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 4)]

/-! ## §2 The forward half never touches the top carry

`vFwd J`'s last cell is `vInt J`, which writes carry `J` and cell `J+1`'s read/target — never
carry `J+1`.  `vCas` writes target wires only. -/

theorem vInt_carry_other (i j : Nat) (g : BasisFn) (h : j ≠ i) :
    vInt i g (carry_idx j) = g (carry_idx j) := by
  show cxA (3 * i + 2) (3 * (i + 1) + 1)
      (cxA (3 * i + 2) (3 * (i + 1))
        (cxA (3 * (i - 1) + 2) (3 * i + 2) (ccxA (3 * i) (3 * i + 1) (3 * i + 2) g)))
      (carry_idx j) = g (carry_idx j)
  have e : carry_idx j = 3 * j + 2 := rfl
  rw [e]
  show update _ (3 * (i + 1) + 1) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * (i + 1) + 1)]
  show update _ (3 * (i + 1)) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * (i + 1))]
  show update _ (3 * i + 2) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * i + 2)]
  show update _ (3 * i + 2) _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * i + 2)]

theorem vFirst_carry_other (j : Nat) (g : BasisFn) (h : j ≠ 0) :
    vFirst g (carry_idx j) = g (carry_idx j) := by
  show cxA 2 4 (cxA 2 3 (ccxA 0 1 2 g)) (carry_idx j) = g (carry_idx j)
  have e : carry_idx j = 3 * j + 2 := rfl
  rw [e]
  show update _ 4 _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 4)]
  show update _ 3 _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3)]
  show update _ 2 _ (3 * j + 2) = _
  rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 2)]

theorem vFwd_carry_above (J : Nat) : ∀ (j : Nat), J < j → ∀ (g : BasisFn),
    vFwd J g (carry_idx j) = g (carry_idx j) := by
  induction J with
  | zero => intro j hj g; exact vFirst_carry_other j g (by omega)
  | succ M ih =>
      intro j hj g
      show vInt (M + 1) (vFwd M g) (carry_idx j) = _
      rw [vInt_carry_other (M + 1) j _ (by omega), ih j (by omega) g]

theorem vCas_carry (W : Nat) : ∀ (j : Nat) (g : BasisFn),
    vCas W g (carry_idx j) = g (carry_idx j) := by
  induction W with
  | zero => intro _ _; rfl
  | succ M ih =>
      intro j g
      show cxA (3 * M) (3 * M + 1) (vCas M g) (carry_idx j) = _
      have e : carry_idx j = 3 * j + 2 := rfl
      rw [e]
      show update _ (3 * M + 1) _ (3 * j + 2) = _
      rw [update_neq _ _ _ _ (by omega : 3 * j + 2 ≠ 3 * M + 1)]
      exact ih j g

/-! ## §3 The reverse sweep clears its own carries

After `vRevSeg J m` the carries `J-m+1 … J` are false, and nothing above `J` is touched.  Both
halves are one induction each. -/

theorem vRevSeg_carry_cleared (J : Nat) : ∀ (m : Nat), m ≤ J → ∀ (g : BasisFn) (i : Nat),
    J - m < i → i ≤ J → vRevSeg J m g (carry_idx i) = false := by
  intro m
  induction m with
  | zero => intro _ _ i h1 h2; omega
  | succ M ih =>
      intro hm g i h1 h2
      show vMInt (J - M) (vRevSeg J M g) (carry_idx i) = false
      by_cases hi : i = J - M
      · rw [hi]; exact vMInt_carry_self (J - M) _
      · rw [vMInt_carry_other (J - M) i _ hi]
        exact ih (by omega) g i (by omega) (by omega)

theorem vRevSeg_carry_above (J : Nat) : ∀ (m : Nat), ∀ (g : BasisFn) (i : Nat), J < i →
    vRevSeg J m g (carry_idx i) = g (carry_idx i) := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ M ih =>
      intro g i hi
      show vMInt (J - M) (vRevSeg J M g) (carry_idx i) = _
      rw [vMInt_carry_other (J - M) i _ (by omega), ih g i hi]

/-! ## §4 The chain is carry-clean

`ConstAdders`' data map, at the carry band.  Carries `0 … J` come out false unconditionally; carry
`J+1` — the one a CARRY-FREE adder never computes — is untouched, so it inherits the input's. -/

theorem ncChain_carry_low (J : Nat) (g : BasisFn) (i : Nat) (hi : i ≤ J) :
    vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g))) (carry_idx i) = false := by
  by_cases h0 : i = 0
  · rw [h0]; exact vMFirst_carry_zero _
  · rw [vMFirst_carry_other i _ h0]
    exact vRevSeg_carry_cleared J J (le_refl J) _ i (by omega) hi

theorem ncChain_carry_top (J : Nat) (g : BasisFn) (i : Nat) (hi : J < i) :
    vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g))) (carry_idx i) = g (carry_idx i) := by
  rw [vMFirst_carry_other i _ (by omega), vRevSeg_carry_above J J _ i hi,
      vCas_carry (J + 2) i _, vFwd_carry_above J i hi g]

/-- **THE FORM A COMPOSITION CONSUMES.**  A clean carry band in, a clean carry band out. -/
theorem ncChain_carry_clean (J : Nat) (g : BasisFn) (hg : ∀ i, g (carry_idx i) = false)
    (i : Nat) : vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g))) (carry_idx i) = false := by
  by_cases hi : i ≤ J
  · exact ncChain_carry_low J g i hi
  · rw [ncChain_carry_top J g i (by omega)]; exact hg i

/-! ## §V Anti-vacuity — the clean-in hypothesis is required

Measured, not asserted: with ARBITRARY input carries, `#eval` finds **32 of the 64** width-2
basis states whose output carry band is DIRTY.  So `ncChain_carry_clean`'s `hg` cannot be dropped,
and §4's two halves are genuinely different statements — `ncChain_carry_low` needs no hypothesis,
`ncChain_carry_top` is a pure frame fact and inherits whatever was there.

And the two halves do not overlap: `low` covers `i ≤ J`, `top` covers `J < i`, so a reader cannot
mistake either for the whole claim. -/

section AntiVacuity

/-- CONTROL.  The top carry is NOT cleared — it is inherited.  At `J = 0`, carry `1` is wire `5`,
and a state with wire `5` set comes out with it still set. -/
example (g : BasisFn) (hg : g (carry_idx 1) = true) :
    vMFirst (vRevSeg 0 0 (vCas 2 (vFwd 0 g))) (carry_idx 1) = true := by
  rw [ncChain_carry_top 0 g 1 (by omega)]; exact hg

/-- CONTROL.  …while the low carries are cleared with no hypothesis at all. -/
example (g : BasisFn) : vMFirst (vRevSeg 0 0 (vCas 2 (vFwd 0 g))) (carry_idx 0) = false :=
  ncChain_carry_low 0 g 0 (le_refl 0)

end AntiVacuity

end FormalRV.Audit.Gidney2025.CarryClean
