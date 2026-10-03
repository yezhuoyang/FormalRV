import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Contracts

/-!
# Gidney2025 admission: arithmetic helpers

The facts the loop obligations need beyond linear arithmetic: block stepping (`k·s + s ≤ n·s`),
powers of two (`x < 2^x`, the two halves of an address), and the monotone record counts of the
second loop and its reversal.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open Lean Meta Elab Tactic in
/-- Record `x < 2 ^ x` for every power of two in the goal and the hypotheses. -/
elab "pow_self" : tactic => withMainContext do
  let mut exprs : Array Expr := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      exprs := exprs.push (← instantiateMVars d.type)
  let mut xs : Array Expr := #[]
  for e in exprs do
    xs := FormalRV.Descent.Passes.collectPow2 e xs
  let mut g ← getMainGoal
  let mut seen : Array Expr := #[]
  for x in xs do
    unless x.hasLooseBVars || seen.contains x do
      seen := seen.push x
      let pf ← mkAppOptM ``Nat.lt_two_pow_self #[some x]
      let (_, g') ← g.note `hpowself pf
      g := g'
  replaceMainGoal [g]

/-- `obl` with `x < 2^x` for every power: conjunctions, binders, leaf runs, then `omega`. -/
scoped macro "obl'" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try (pow_pos; pow_self; (try split_ifs at *) <;> omega))))

/-- A block below the last is followed by a whole block. -/
theorem mul_step {k n : Nat} (s : Nat) (h : k < n) : k * s + s ≤ n * s := by
  have := Nat.mul_le_mul_right s (show k + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  exact this

theorem mul_le_of_le {k n : Nat} (s : Nat) (h : k ≤ n) : k * s ≤ n * s :=
  Nat.mul_le_mul_right s h

theorem two_pow_succ_le {i k : Nat} (h : i + 1 ≤ k) : 2 * 2 ^ i ≤ 2 ^ k := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  rw [pow_succ] at this
  linarith

theorem two_pow_le {i k : Nat} (h : i ≤ k) : 2 ^ i ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by norm_num) h

/-- The two halves of a `w`-bit address fit in the whole's phase products. -/
theorem pow_halves {w : Nat} (h : 2 ≤ w) : 2 ^ (w / 2) + 2 ^ (w - w / 2) ≤ 2 ^ w := by
  have ha : 2 ≤ 2 ^ (w / 2) := by
    have := two_pow_le (show 1 ≤ w / 2 by omega); simpa using this
  have hb : 2 ≤ 2 ^ (w - w / 2) := by
    have := two_pow_le (show 1 ≤ w - w / 2 by omega); simpa using this
  have e : 2 ^ w = 2 ^ (w / 2) * 2 ^ (w - w / 2) := by rw [← pow_add]; congr 1; omega
  rw [e]
  nlinarith

/-- Two `w3`-bit halves fit in a `2·w3`-bit address's phase products. -/
theorem pow_double {w : Nat} (h : 1 ≤ w) : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
  have := two_pow_succ_le (show w + 1 ≤ 2 * w by omega)
  omega

/-- The second loop's records through step `u`. -/
theorem loop2_rec {u Dn cl : Nat} (hu : u < Dn - cl) (hcl : 2 ≤ cl) :
    u * (2 * Dn - 2 - u) + 2 * (Dn - 1 - u) - 1 ≤ (Dn - cl) * (Dn + cl - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, Dn = cl + u + 1 + t := ⟨Dn - cl - u - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, cl = c + 2 := ⟨cl - 2, by omega⟩
  have e1 : 2 * (c + 2 + u + 1 + t) - 2 - u = 2 * c + u + 2 * t + 4 := by omega
  have e2 : c + 2 + u + 1 + t - 1 - u = c + 2 + t := by omega
  have e3 : c + 2 + u + 1 + t - (c + 2) = u + 1 + t := by omega
  have e4 : c + 2 + u + 1 + t + (c + 2) - 2 = 2 * c + u + t + 3 := by omega
  rw [e1, e2, e3, e4]
  have : u * (2 * c + u + 2 * t + 4) + 2 * (c + 2 + t) ≤ (u + 1 + t) * (2 * c + u + t + 3) + 1 := by
    nlinarith
  omega

/-- The reverse second loop's records through step `u`. -/
theorem unloop2_rec {u Dn cl : Nat} (hu : u < Dn - cl) (hcl : 2 ≤ cl) :
    u * (2 * cl + u - 2) + 2 * (cl + u) - 1 ≤ (Dn - cl) * (Dn + cl - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, Dn = cl + u + 1 + t := ⟨Dn - cl - u - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, cl = c + 2 := ⟨cl - 2, by omega⟩
  have e1 : 2 * (c + 2) + u - 2 = 2 * c + u + 2 := by omega
  have e3 : c + 2 + u + 1 + t - (c + 2) = u + 1 + t := by omega
  have e4 : c + 2 + u + 1 + t + (c + 2) - 2 = 2 * c + u + t + 3 := by omega
  rw [e1, e3, e4]
  have : u * (2 * c + u + 2) + 2 * (c + 2 + u) ≤ (u + 1 + t) * (2 * c + u + t + 3) + 1 := by
    nlinarith
  omega

#verify_clean mul_step
#verify_clean mul_le_of_le
#verify_clean two_pow_succ_le
#verify_clean two_pow_le
#verify_clean pow_halves
#verify_clean pow_double
#verify_clean loop2_rec
#verify_clean unloop2_rec

end FormalRV.Audit.Gidney2025.Compilation.Admission
