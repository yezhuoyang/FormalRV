import FormalRV.Descent.Passes.Budget.BitReadoutBudget
import FormalRV.Descent.Passes.Budget.RecycledReadoutBudget

/-!
# The printed synthesis budget of the bit-serial readout, from above

`BitReadoutBudget.bitBound_ge_weight` bounds the budget a bit-serial readout prints
(`gIdealIQFTRead` at `wExp = 1` over `nE` exponent bits) from below, which is what the printed row
needs: the actual synthesis error is at most the printed `E`. A success probability at a point needs
the other direction, the size of `E`:

* `bitBound_value`: the printed budget is exactly `windowWeight` of the context's `synthEps` table
  at one bit per window;
* `bitWeight_le`: that weight is at most `nE · 3 · C` when every bit's prefix sum of weights is at
  most `C` (bit `p` requests three rotations of each depth from `3` to `p mod nA + 2`);
* `bitBound_le_cert`: with the context's table the certified Clifford+T policy's per-depth error,
  `E ≤ nE · 3 · (29·10⁻⁹ + 2⁻²⁸)` (`RecycledReadoutBudget.ctDepthEps_prefix_le`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.BasisRail (toN_cast)
open FormalRV.Descent.Passes.CliffordT (ctDepthEps ctDepthEps_nonneg)

/-- ★★ **The printed bit-serial budget is the depth weight of the context's `synthEps` table.** -/
theorem bitBound_value (de : DefEnv) (fuel : Nat) (c : Ctx) (nE : SExpr) (ne na : Nat)
    (hne : toN (SExpr.evalF de fuel c nE) = ne) (hna : c.lookupVar "nA" = (na : ℂ)) :
    (SExpr.evalF de fuel c (bitBound nE)).re =
      windowWeight (fun k ↦ (c.lookupArr "synthEps" k).re) ne 1 na := by
  unfold bitBound windowWeight
  rw [evalF_sum_re, hne]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  set cp := c.withVar "rv_p" ((p : ℕ) : ℂ)
  rw [evalF_sum_re, evalF_lit_any, toN_cast]
  refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
  set ci := cp.withVar "rv_i" ((i : ℕ) : ℂ)
  have hi : ci.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by simp [ci, lookupVar_withVar]
  have hp : ci.lookupVar "rv_p" = ((p : ℕ) : ℂ) := by simp [ci, cp, lookupVar_withVar]
  have hna_i : ci.lookupVar "nA" = (na : ℂ) := by
    simp only [ci, cp, lookupVar_withVar]
    rw [if_neg (by decide), if_neg (by decide), hna]
  have hlo : SExpr.evalF de fuel ci (.mul (.var "nA") (.fdiv (.var "rv_p") (.var "nA"))) =
      ((na * (p / na) : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hna_i])
      (evalF_fdiv_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hp]) (by rw [evalF_var_any, hna_i]))
  have hhi : SExpr.evalF de fuel ci (.add (.var "rv_i") (.var "rv_p")) = ((i + p : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hi]) (by rw [evalF_var_any, hp])
  have hle : na * (p / na) ≤ i + p := (Nat.mul_div_le p na).trans (Nat.le_add_left _ _)
  have hn := evalF_sub_nat _ _ _ _ _ _ _ hle hhi hlo
  simp only [Nat.mul_one]
  rw [evalF_sum_re, hn, toN_cast]
  refine congrArg List.sum (List.map_congr_left fun u hu ↦ ?_)
  have hu : u < i + p - na * (p / na) := List.mem_range.mp hu
  set cu := ci.withVar "rv_u" ((u : ℕ) : ℂ)
  have hvu : ∀ s x, s ≠ "rv_u" → ci.lookupVar s = x → cu.lookupVar s = x := by
    intro s x h1 h
    simp only [cu, lookupVar_withVar]
    rw [if_neg (Ne.symm h1), h]
  have hu' : cu.lookupVar "rv_u" = ((u : ℕ) : ℂ) := by simp [cu, lookupVar_withVar]
  have hlo' : SExpr.evalF de fuel cu (.mul (.var "nA") (.fdiv (.var "rv_p") (.var "nA"))) =
      ((na * (p / na) : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hvu _ _ (by decide) hna_i])
      (evalF_fdiv_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hvu _ _ (by decide) hp])
        (by rw [evalF_var_any, hvu _ _ (by decide) hna_i]))
  have hhi' : SExpr.evalF de fuel cu (.add (.var "rv_i") (.var "rv_p")) = ((i + p : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hvu _ _ (by decide) hi])
      (by rw [evalF_var_any, hvu _ _ (by decide) hp])
  have hlu : SExpr.evalF de fuel cu
      (.add (.mul (.var "nA") (.fdiv (.var "rv_p") (.var "nA"))) (.var "rv_u")) =
        ((na * (p / na) + u : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ hlo' (by rw [evalF_var_any, hu'])
  have hidx : SExpr.evalF de fuel cu
      (.add (.sub (.add (.var "rv_i") (.var "rv_p"))
        (.add (.mul (.var "nA") (.fdiv (.var "rv_p") (.var "nA"))) (.var "rv_u"))) (.lit 2)) =
        ((i + p - (na * (p / na) + u) + 2 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_sub_nat _ _ _ _ _ _ _ (by omega) hhi' hlu)
      (by rw [evalF_lit_any])
  rw [evalF_mul_any, evalF_lit_any, evalF_idx_any, hidx, toN_cast,
    lookupArr_withVar, lookupArr_withVar, lookupArr_withVar,
    show (((3 : ℕ)) : ℂ) = (((3 : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

/-- A sum over `List.range` is the `Finset` sum. -/
theorem list_range_sum (n : Nat) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- ★ **The bit-serial weight is at most `nE · 3 · C`** when the weights are nonnegative and every
prefix sum `Σ k < x . w (k + 2)` is at most `C`: bit `p`'s depths `3` to `p mod nA + 2` are a prefix
of `2, 3, …` with its first term dropped. -/
theorem bitWeight_le (w : Nat → ℝ) (C : ℝ) (hw : ∀ k, 0 ≤ w k)
    (hC : ∀ x, ((List.range x).map (fun k ↦ w (k + 2))).sum ≤ C) (ne na : Nat) :
    windowWeight w ne 1 na ≤ ne * (3 * C) := by
  unfold windowWeight
  have hbit : ∀ m, ((List.range 1).map (fun i ↦ ((List.range (i + m * 1 - na * (m * 1 / na))).map
      (fun j ↦ 3 * w (i + m * 1 - (na * (m * 1 / na) + j) + 2))).sum)).sum ≤ 3 * C := by
    intro m
    simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zero_add, Nat.mul_one]
    set r := m - na * (m / na)
    have hr : ∀ j ∈ List.range r, 3 * w (m - (na * (m / na) + j) + 2) = 3 * w ((r - 1 - j) + 3) := by
      intro j hj
      have := List.mem_range.mp hj
      congr 2
      omega
    rw [List.map_congr_left hr, list_range_sum,
      Finset.sum_range_reflect (fun k ↦ 3 * w (k + 3)) r, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hs := hC (r + 1)
    rw [list_range_sum, Finset.sum_range_succ'] at hs
    have h2 := hw 2
    simp only [zero_add] at hs
    calc ∑ k ∈ Finset.range r, w (k + 3) = ∑ k ∈ Finset.range r, w (k + 1 + 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
      _ ≤ C := by linarith
  calc _ ≤ ((List.range ne).map (fun _ ↦ 3 * C)).sum := List.sum_le_sum fun m _ ↦ hbit m
    _ = ne * (3 * C) := by simp [List.sum_replicate, nsmul_eq_mul]

/-- ★★ **The printed bit-serial budget under the certified Clifford+T policy is at most
`nE · 3 · (29·10⁻⁹ + 2⁻²⁸)`**, when the context's `synthEps` table is the policy's per-depth error. -/
theorem bitBound_le_cert (de : DefEnv) (fuel : Nat) (c : Ctx) (nE : SExpr) (ne na : Nat)
    (hne : toN (SExpr.evalF de fuel c nE) = ne) (hna : c.lookupVar "nA" = (na : ℂ))
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k) :
    (SExpr.evalF de fuel c (bitBound nE)).re ≤ ne * (3 * (29 / 10 ^ 9 + 1 / 2 ^ 28)) := by
  rw [bitBound_value de fuel c nE ne na hne hna,
    show (fun k ↦ (c.lookupArr "synthEps" k).re) = ctDepthEps from funext hsynEq]
  exact bitWeight_le ctDepthEps _ ctDepthEps_nonneg ctDepthEps_prefix_le ne na

#verify_clean bitBound_value
#verify_clean bitWeight_le
#verify_clean bitBound_le_cert

end FormalRV.Descent.Passes
