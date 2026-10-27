import FormalRV.Descent.Passes.Budget.WindowBudget
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The printed synthesis budget of the recycled-window readout

A driver that reads each exponent window right after its multiplication, and then reuses the
window's wires (Zhou et al. 2025, Fig. 5(a)), runs the semiclassical inverse QFT inside the window
loop.  At window `m` it reads the `min(wExp, nE − m·wExp)` bits of the window; before measuring
bit `i` it rotates it by every earlier bit of the same `nA`-aligned register, so
`(i + m·wExp) % nA` classically controlled rotations, one synthesis request each, the `d`-th of
depth `d + 1`.  Here `nE = ehL + nA` is the number of exponent bits.

* `recycledWeight w nM wE nE nA`: the depth-weighted budget.
* `recycledLoopR`: the loop's symbolic budget (`RequestBudget`), as the pass reads it off the
  artifact; `recycledLoopR_eval` evaluates it.
* `recycledBound`: the budget the artifact prints, as the spec reader parses it;
  `recycledBound_value`: it is the weight of the context's `synthEps` table, and
  `recycledBound_ge_weight`: when `synthEps[k] ≥ w k` at every depth, it is at least the weight.
* `recycledWeight_le`: at most `nE·C` when every bit's prefix sum is at most `C`; under the certified
  Clifford+T policy `C = 29·10⁻⁹ + 2⁻²⁸` (`ctDepthEps_prefix_le`: the 29 certified words of depths
  4 to 32 at `10⁻⁹` each, then the dropped rotations' geometric tail).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.BasisRail (toN_cast)

/-- The depth-weighted synthesis budget of the recycled-window readout: window `m`, bit `i`, and
the `k`-th earlier bit of the register, a request of depth `k + 2`. -/
noncomputable def recycledWeight (w : Nat → ℝ) (nM wE nE nA : Nat) : ℝ :=
  ((List.range nM).map (fun m ↦
    ((List.range (min wE (nE - m * wE))).map (fun i ↦
      ((List.range ((i + m * wE) % nA)).map (fun k ↦ w (k + 2))).sum)).sum)).sum

/-! ## The budget, depth by depth -/

/-- The readout's symbolic budget: `m < numMults`, `i < min(wExp, ehL + nA − m·wExp)`, and one
request of depth `d + 1` for each `d` from `1` to `(i + m·wExp) % nA`. -/
def recycledLoopR : ReqE :=
  .loop "m" (.lit 0) (.var "numMults")
    (.loop "i" (.lit 0)
      (.ifLt (.var "wExp") (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "m") (.var "wExp")))
        (.var "wExp") (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "m") (.var "wExp"))))
      (.loop "d" (.lit 1)
        (.add (.mod (.add (.var "i") (.mul (.var "m") (.var "wExp"))) (.var "nA")) (.lit 1))
        (.req (.add (.var "d") (.lit 1)))))

theorem ite_lt_eq_min (a b : Nat) : (if a < b then a else b) = min a b := by
  split <;> omega

/-- ★ **The readout's symbolic budget reads `recycledWeight w nM wE (L + nA) nA`.** -/
theorem recycledLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (nM wE L nA : Nat)
    (hnm : (GExpr.var "numMults").eval env ae = nM) (hwe : (GExpr.var "wExp").eval env ae = wE)
    (hL : (GExpr.var "ehL").eval env ae = L) (hna : (GExpr.var "nA").eval env ae = nA) :
    recycledLoopR.eval w ae env = recycledWeight w nM wE (L + nA) nA := by
  have e : ∀ s x, (GExpr.var s).eval env ae = x →
      (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = x :=
    fun s x h ↦ by simpa [nexpr_eval] using h
  simp only [recycledLoopR, recycledWeight, ReqE.eval]
  simp [nexpr_eval, e _ _ hnm, e _ _ hwe, e _ _ hL, e _ _ hna, ite_lt_eq_min]
  refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
  refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
  refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
  congr 1
  omega

/-! ## The printed budget -/

/-- `Σ rv_m < numMults . Σ rv_i < (if wExp < ehL+nA-rv_m·wExp then wExp else ehL+nA-rv_m·wExp) .
Σ rv_d < (rv_i+rv_m·wExp)%nA . synthEps[rv_d+2]`, as the spec reader parses it. -/
def recycledBound : SExpr :=
  .sum "rv_m" (.var "numMults") (.sum "rv_i"
    (.iteCmp .lt (.var "wExp")
      (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "rv_m") (.var "wExp")))
      (.var "wExp") (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "rv_m") (.var "wExp"))))
    (.sum "rv_d" (.mod (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp"))) (.var "nA"))
      (.idx "synthEps" (.add (.var "rv_d") (.lit 2)))))

theorem recycledWeight_mono {w w' : Nat → ℝ} (h : ∀ k, w k ≤ w' k) (nM wE nE nA : Nat) :
    recycledWeight w nM wE nE nA ≤ recycledWeight w' nM wE nE nA := by
  unfold recycledWeight
  refine List.sum_le_sum fun m _ ↦ List.sum_le_sum fun i _ ↦ List.sum_le_sum fun k _ ↦ h _

/-- ★★ **The printed recycled-window budget is the weight of the context's `synthEps` table**,
when no window starts past the last exponent bit. -/
theorem recycledBound_value (de : DefEnv) (fuel : Nat) (c : Ctx) (nM wE L nA : Nat)
    (hnm : c.lookupVar "numMults" = (nM : ℂ)) (hwe : c.lookupVar "wExp" = (wE : ℂ))
    (hL : c.lookupVar "ehL" = (L : ℂ)) (hna : c.lookupVar "nA" = (nA : ℂ)) (hna0 : 0 < nA)
    (hfit : ∀ m < nM, m * wE ≤ L + nA) :
    (SExpr.evalF de fuel c recycledBound).re =
      recycledWeight (fun k ↦ (c.lookupArr "synthEps" k).re) nM wE (L + nA) nA := by
  unfold recycledBound recycledWeight
  rw [evalF_sum_re, evalF_var_any, hnm, toN_cast]
  refine congrArg List.sum (List.map_congr_left fun m hm ↦ ?_)
  have hm : m < nM := List.mem_range.mp hm
  set cm := c.withVar "rv_m" ((m : ℕ) : ℂ)
  have lm : ∀ s x, s ≠ "rv_m" → c.lookupVar s = x → cm.lookupVar s = x := by
    intro s x h1 h
    simp only [cm, lookupVar_withVar]
    rw [if_neg (Ne.symm h1), h]
  have hmw : SExpr.evalF de fuel cm (.mul (.var "rv_m") (.var "wExp")) = ((m * wE : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [cm, lookupVar_withVar])
      (by rw [evalF_var_any, lm _ _ (by decide) hwe])
  have hnE : SExpr.evalF de fuel cm (.add (.var "ehL") (.var "nA")) = ((L + nA : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, lm _ _ (by decide) hL])
      (by rw [evalF_var_any, lm _ _ (by decide) hna])
  have hsub := evalF_sub_nat _ _ _ _ _ _ _ (hfit m hm) hnE hmw
  have hite : toN (SExpr.evalF de fuel cm (.iteCmp .lt (.var "wExp")
      (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "rv_m") (.var "wExp")))
      (.var "wExp") (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "rv_m") (.var "wExp"))))) =
      min wE (L + nA - m * wE) := by
    have hw : SExpr.evalF de fuel cm (.var "wExp") = ((wE : ℕ) : ℂ) := by
      rw [evalF_var_any, lm _ _ (by decide) hwe]
    have hi : ∀ (l r a b : SExpr), SExpr.evalF de fuel cm (.iteCmp .lt l r a b) =
        if cmpHolds .lt (SExpr.evalF de fuel cm l) (SExpr.evalF de fuel cm r)
        then SExpr.evalF de fuel cm a else SExpr.evalF de fuel cm b := by
      intro l r a b
      cases fuel <;> simp only [SExpr.evalF]
    rw [hi, hw, hsub, ← ite_lt_eq_min]
    simp only [cmpHolds, Complex.natCast_re, Nat.cast_lt, decide_eq_true_eq]
    split <;> exact toN_cast _
  rw [evalF_sum_re, hite]
  refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
  set ci := cm.withVar "rv_i" ((i : ℕ) : ℂ)
  have li : ∀ s x, s ≠ "rv_i" → cm.lookupVar s = x → ci.lookupVar s = x := by
    intro s x h1 h
    simp only [ci, lookupVar_withVar]
    rw [if_neg (Ne.symm h1), h]
  have hmod : SExpr.evalF de fuel ci
      (.mod (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp"))) (.var "nA")) =
        (((i + m * wE) % nA : ℕ) : ℂ) :=
    evalF_mod_nat _ _ _ _ _ _ _ hna0
      (evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [ci, lookupVar_withVar])
        (evalF_mul_nat _ _ _ _ _ _ _
          (by rw [evalF_var_any, li "rv_m" ((m : ℕ) : ℂ) (by decide)
            (by simp [cm, lookupVar_withVar])])
          (by rw [evalF_var_any, li _ _ (by decide) (lm _ _ (by decide) hwe)])))
      (by rw [evalF_var_any, li _ _ (by decide) (lm _ _ (by decide) hna)])
  rw [evalF_sum_re, hmod, toN_cast]
  refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
  set ck := ci.withVar "rv_d" ((k : ℕ) : ℂ)
  have hidx : SExpr.evalF de fuel ck (.add (.var "rv_d") (.lit 2)) = ((k + 2 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [ck, lookupVar_withVar])
      (by rw [evalF_lit_any])
  rw [evalF_idx_any, hidx, toN_cast, lookupArr_withVar, lookupArr_withVar, lookupArr_withVar]

/-- ★★ **The printed recycled-window budget is at least the depth-weighted budget**, when every
`synthEps[k]` is at least `w k` and no window starts past the last exponent bit. -/
theorem recycledBound_ge_weight (de : DefEnv) (fuel : Nat) (c : Ctx) (nM wE L nA : Nat)
    (w : Nat → ℝ) (hnm : c.lookupVar "numMults" = (nM : ℂ)) (hwe : c.lookupVar "wExp" = (wE : ℂ))
    (hL : c.lookupVar "ehL" = (L : ℂ)) (hna : c.lookupVar "nA" = (nA : ℂ)) (hna0 : 0 < nA)
    (hfit : ∀ m < nM, m * wE ≤ L + nA)
    (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    recycledWeight w nM wE (L + nA) nA ≤ (SExpr.evalF de fuel c recycledBound).re := by
  rw [recycledBound_value de fuel c nM wE L nA hnm hwe hL hna hna0 hfit]
  exact recycledWeight_mono hsyn _ _ _ _

/-! ## The budget's size -/

/-- The windows `[m·wE, (m + 1)·wE) ∩ [0, nE)` for `m < n` hold `min(nE, n·wE)` bits. -/
theorem windows_cover (wE nE : Nat) :
    ∀ n, ((List.range n).map (fun m ↦ min wE (nE - m * wE))).sum = min nE (n * wE)
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, windows_cover wE nE n, Nat.succ_mul]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega

/-- ★ **The recycled-window budget is at most `nE·C`** when every bit's prefix sum of weights is at
most `C`: each window reads at most its share of the `nE` bits. -/
theorem recycledWeight_le (w : Nat → ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x, ((List.range x).map (fun k ↦ w (k + 2))).sum ≤ C) (nM wE nE nA : Nat) :
    recycledWeight w nM wE nE nA ≤ nE * C := by
  unfold recycledWeight
  have hconst : ∀ n : Nat, ((List.range n).map (fun _ ↦ C)).sum = n * C := by
    intro n; simp [List.sum_replicate, nsmul_eq_mul]
  calc _ ≤ ((List.range nM).map (fun m ↦ ((min wE (nE - m * wE) : Nat) : ℝ) * C)).sum := by
        refine List.sum_le_sum fun m _ ↦ ?_
        calc _ ≤ ((List.range (min wE (nE - m * wE))).map (fun _ ↦ C)).sum :=
              List.sum_le_sum fun i _ ↦ hC _
          _ = _ := hconst _
    _ = (((List.range nM).map (fun m ↦ min wE (nE - m * wE))).sum : Nat) * C := by
        rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
        rfl
    _ ≤ nE * C := by
        rw [windows_cover]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) hC0

open FormalRV.Descent.Passes.CliffordT (ctDepthEps ctDepthEps_nonneg certEps cert_eps)
open FormalRV.Descent.Passes.CliffordTCerts (cert)

/-- A certified word of depth `e ≤ 32` costs at most `10⁻⁹`. -/
theorem ctDepthEps_le_word (e : Nat) (h : e ≤ 32) : ctDepthEps e ≤ 1 / 10 ^ 9 := by
  unfold ctDepthEps
  split_ifs with h3
  · positivity
  · have hb : ∀ neg, certEps e neg ≤ 1 / 10 ^ 9 := by
      intro neg
      unfold certEps
      cases hc : cert e neg with
      | none => simp only [Option.map_none, Option.getD_none]; positivity
      | some w => simpa using cert_eps e neg w hc
    have hm : max (certEps e false) (certEps e true) ≤ (1 / 10 ^ 9 : ℚ) := max_le (hb _) (hb _)
    have hm' : ((max (certEps e false) (certEps e true) : ℚ) : ℝ) ≤ ((1 / 10 ^ 9 : ℚ) : ℝ) := by
      exact_mod_cast hm
    simpa using hm'

/-- A dropped rotation of depth `e > 32` costs at most `16·2^{−e}`. -/
theorem ctDepthEps_le_drop (e : Nat) (h : 32 < e) : ctDepthEps e ≤ 16 * (1 / 2) ^ e := by
  unfold ctDepthEps
  rw [if_neg (by omega), if_neg (by omega)]
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have he : (2 : ℝ) ^ 33 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx : Real.pi / 2 ^ e ≤ 4 * (1 / 2) ^ e := by
    rw [one_div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right hpi (by positivity)
  have hx1 : Real.pi / 2 ^ e ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [show (16 : ℝ) ≤ 2 ^ 33 by norm_num]
  have hx0 : 0 ≤ Real.pi / 2 ^ e := by positivity
  nlinarith

/-- ★★ **One bit's readout under the certified Clifford+T policy costs at most
`29·10⁻⁹ + 2⁻²⁸`**, whatever its number of earlier bits: the depths 2 and 3 are exact, the 29
depths from 4 to 32 are certified words, and the deeper rotations are dropped. -/
theorem ctDepthEps_prefix_le (x : Nat) :
    ((List.range x).map (fun k ↦ ctDepthEps (k + 2))).sum ≤ 29 / 10 ^ 9 + 1 / 2 ^ 28 := by
  have conv : ∀ (n : Nat) (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  rw [conv]
  have h0 : ∀ k, 0 ≤ ctDepthEps (k + 2) := fun k ↦ ctDepthEps_nonneg _
  have hhead : ∑ k ∈ Finset.range 31, ctDepthEps (k + 2) ≤ 29 / 10 ^ 9 := by
    have hk : ∀ k ∈ Finset.range 31, ctDepthEps (k + 2) ≤ if k < 2 then 0 else 1 / 10 ^ 9 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      split_ifs with h2
      · unfold ctDepthEps; rw [if_pos (by omega)]
      · exact ctDepthEps_le_word _ (by omega)
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    simp [Finset.sum_range_succ]
    norm_num
  by_cases hx : x ≤ 31
  · calc ∑ k ∈ Finset.range x, ctDepthEps (k + 2) ≤ ∑ k ∈ Finset.range 31, ctDepthEps (k + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hx) (fun k _ _ ↦ h0 k)
      _ ≤ 29 / 10 ^ 9 := hhead
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · obtain ⟨y, rfl⟩ : ∃ y, x = 31 + y := ⟨x - 31, by omega⟩
    rw [Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range y, ctDepthEps (31 + j + 2) ≤ 1 / 2 ^ 28 := by
      calc ∑ j ∈ Finset.range y, ctDepthEps (31 + j + 2)
          ≤ ∑ j ∈ Finset.range y, 16 * (1 / 2 : ℝ) ^ 33 * (1 / 2) ^ j :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [show 31 + j + 2 = 33 + j by omega]
              have := ctDepthEps_le_drop (33 + j) (by omega)
              rw [pow_add] at this
              simpa [mul_assoc] using this
        _ = 16 * (1 / 2 : ℝ) ^ 33 * ∑ j ∈ Finset.range y, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
        _ ≤ 16 * (1 / 2 : ℝ) ^ 33 * 2 :=
            mul_le_mul_of_nonneg_left (sum_geometric_two_le y) (by positivity)
        _ = 1 / 2 ^ 28 := by norm_num
    linarith

#verify_clean recycledLoopR_eval
#verify_clean recycledBound_value
#verify_clean recycledBound_ge_weight
#verify_clean recycledWeight_le
#verify_clean ctDepthEps_prefix_le

end FormalRV.Descent.Passes
