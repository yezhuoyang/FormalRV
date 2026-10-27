/-
  FormalRV.QParamSpec.Basis.AscGateFrame — a loop of gate cells read wire by wire, for any cells.

  `CcxLevelBasis` computes one loop of `CX`/`CCX` cells whose wires are affine in the trip. A loop
  of loops (a fan-out tree) and a loop whose wires are not affine (`cBase + 2^j - 1`) are outside
  it. The two facts here ask nothing of the cells but which wires they touch:

    - a wire no trip touches keeps its value                                 (`ascGate_off`),
    - a wire only trip `k₀` touches holds that trip's value on the loop's
      input, when no earlier trip touches what the trip reads               (`ascGate_at`),
    - a loop whose trips carry a sequence of states carries the first to
      the last                                                              (`ascGate_states`).

  A loop of loops is read by nesting them. `cxAsc_off`/`cxAsc_at` are the two facts for one loop
  of `CX`s with arbitrary wire maps; `cxLevel_off`/`cxLevel_at` are their affine case.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisAscFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.Arithmetic

/-- a wire no trip touches keeps its value -/
theorem ascGate_off (gt : Nat → Gate) (q : Nat) :
    ∀ n, (∀ k, k < n → ∀ f : BasisFn, Gate.applyNat (gt k) f q = f q) →
      ∀ f : BasisFn, Gate.applyNat (ascGate gt n) f q = f q := by
  intro n
  induction n with
  | zero => intro _ f; rfl
  | succ m ih =>
      intro h f
      rw [applyNat_ascGate_succ, h m (Nat.lt_succ_self m),
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- a wire only trip `k0` touches: the trip's value on the loop's input. `R` are the wires the
trip reads to compute it; no earlier trip may touch them. -/
theorem ascGate_at (gt : Nat → Gate) (q k0 : Nat) (R : Nat → Prop)
    (hread : ∀ f f' : BasisFn, (∀ r, R r → f r = f' r) →
      Gate.applyNat (gt k0) f q = Gate.applyNat (gt k0) f' q) :
    ∀ n, k0 < n →
      (∀ k, k < n → k ≠ k0 → ∀ f : BasisFn, Gate.applyNat (gt k) f q = f q) →
      (∀ k, k < k0 → ∀ r, R r → ∀ f : BasisFn, Gate.applyNat (gt k) f r = f r) →
      ∀ f : BasisFn, Gate.applyNat (ascGate gt n) f q = Gate.applyNat (gt k0) f q := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro hk0 hoff hpre f
      rw [applyNat_ascGate_succ]
      by_cases hm : m = k0
      · subst hm
        exact hread _ _ (fun r hr => ascGate_off gt r m (fun k hk => hpre k hk r hr) f)
      · rw [hoff m (Nat.lt_succ_self m) hm]
        exact ih (by omega) (fun k hk hne => hoff k (by omega) hne) hpre f

/-- a loop whose trip `k` carries state `st k` to state `st (k + 1)` -/
theorem ascGate_states (gt : Nat → Gate) (st : Nat → BasisFn) :
    ∀ n, (∀ k, k < n → Gate.applyNat (gt k) (st k) = st (k + 1)) →
      Gate.applyNat (ascGate gt n) (st 0) = st n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [applyNat_ascGate_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h m (Nat.lt_succ_self m)]

/-! ### One loop of `CX`s, any wire maps -/

/-- a wire that is no trip's target keeps its value -/
theorem cxAsc_off (c t : Nat → Nat) (q : Nat) :
    ∀ n, (∀ k, k < n → q ≠ t k) → ∀ f : BasisFn,
      Gate.applyNat (ascGate (fun k => Gate.CX (c k) (t k)) n) f q = f q :=
  fun n h => ascGate_off _ q n (fun k hk f => by
    show update f (t k) _ q = f q
    exact update_neq _ _ _ _ (h k hk))

/-- a target holds the XOR of its control, when no control is a target and the targets are
distinct -/
theorem cxAsc_at (c t : Nat → Nat) :
    ∀ n, (∀ i, i < n → ∀ j, j < n → c i ≠ t j) →
      (∀ i, i < n → ∀ j, j < n → i ≠ j → t i ≠ t j) →
      ∀ i, i < n → ∀ f : BasisFn,
        Gate.applyNat (ascGate (fun k => Gate.CX (c k) (t k)) n) f (t i)
          = xor (f (t i)) (f (c i)) := by
  intro n hct htt i hi f
  rw [ascGate_at (fun k => Gate.CX (c k) (t k)) (t i) i (fun r => r = t i ∨ r = c i)
    (fun g g' h => by
      show update g (t i) _ (t i) = update g' (t i) _ (t i)
      rw [update_eq, update_eq, h (t i) (Or.inl rfl), h (c i) (Or.inr rfl)])
    n hi
    (fun k hk hne g => by
      show update g (t k) _ (t i) = g (t i)
      exact update_neq _ _ _ _ (htt i hi k hk (Ne.symm hne)))
    (fun k hk r hr g => by
      show update g (t k) _ r = g r
      rcases hr with rfl | rfl
      · exact update_neq _ _ _ _ (htt i hi k (by omega) (by omega))
      · exact update_neq _ _ _ _ (hct i hi k (by omega))) f]
  show update f (t i) _ (t i) = _
  rw [update_eq]

/-- ANTI-VACUITY: the hypotheses are met by a real loop, and the rule computes — trip `1` of
`CX(j, j + 2)` is the only one to write wire `3`, and trip `0` writes neither `3` nor `1`. -/
theorem cxAsc_at_is_satisfiable (f : BasisFn) :
    Gate.applyNat (ascGate (fun j => Gate.CX j (j + 2)) 2) f 3 = xor (f 3) (f 1) :=
  cxAsc_at (fun j => j) (fun j => j + 2) 2 (fun i hi j hj => by show i ≠ j + 2; omega)
    (fun i hi j hj hij => by show i + 2 ≠ j + 2; omega) 1 (by omega) f

end FormalRV.QParamSpec.BasisAscFrame
