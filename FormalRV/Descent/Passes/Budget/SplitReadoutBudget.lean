import FormalRV.Descent.Passes.Budget.RecycledReadoutBudget

/-!
# The printed synthesis budget of a recycled-window readout with its last window apart

A driver that runs its `numFullExp` full exponent windows in one loop and its last, partial window
after it (Gouzien and Sangouard's windowed exponentiation as Jacinto et al. 2026 write it) splits
the readout of `RecycledReadoutBudget` the same way: in the loop, window `m` reads its `wExp` bits;
after it, the last window reads the remaining `ehL + nA − numFullExp·wExp`.  Before measuring bit
`i` of window `m` it rotates it by every earlier bit of the same `nA`-aligned register, so
`(i + m·wExp) % nA` classically controlled rotations, the `d`-th of depth `d + 1`.

* `splitWeight w nF wE nE nA`: the full windows' weight plus the last window's; when the full
  windows fit (`nF·wE ≤ nE ≤ nF·wE + wE`) it is `recycledWeight w (nF + 1) wE nE nA`
  (`splitWeight_eq`), so `recycledWeight_le` bounds it;
* `splitLoopR`, `splitLoopR_eval`: the budget the pass reads off such a driver;
* `splitBound`, `splitBound_value`, `splitBound_ge_weight`: the budget the artifact prints.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.BasisRail (toN_cast)

/-- The depth-weighted budget of the split readout: the `nF` full windows of `wE` bits, then the
last window's `nE − nF·wE` bits; bit `i` of window `m` and the `k`-th earlier bit of its register,
a request of depth `k + 2`. -/
noncomputable def splitWeight (w : Nat → ℝ) (nF wE nE nA : Nat) : ℝ :=
  ((List.range nF).map (fun m ↦
    ((List.range wE).map (fun i ↦
      ((List.range ((i + m * wE) % nA)).map (fun k ↦ w (k + 2))).sum)).sum)).sum +
  ((List.range (nE - nF * wE)).map (fun i ↦
    ((List.range ((i + nF * wE) % nA)).map (fun k ↦ w (k + 2))).sum)).sum

/-- ★ **The split readout is the recycled readout at one more window**, when the full windows
fit. -/
theorem splitWeight_eq (w : Nat → ℝ) (nF wE nE nA : Nat) (h1 : nF * wE ≤ nE)
    (h2 : nE ≤ nF * wE + wE) :
    splitWeight w nF wE nE nA = recycledWeight w (nF + 1) wE nE nA := by
  unfold splitWeight recycledWeight
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun m hm ↦ ?_)
    have hm := List.mem_range.mp hm
    have hle : m * wE + wE ≤ nF * wE := by
      have := Nat.mul_le_mul_right wE (show m + 1 ≤ nF by omega)
      rwa [Nat.succ_mul] at this
    rw [show min wE (nE - m * wE) = wE by omega]
  · rw [show min wE (nE - nF * wE) = nE - nF * wE by omega]

/-! ## The budget, depth by depth -/

/-- The readout's symbolic budget: `m < numFullExp`, `i < wExp`, then `i < ehL + nA −
numFullExp·wExp`, and one request of depth `d + 1` for each `d` from `1` to the bit's earlier bits
of its register. -/
def splitLoopR : ReqE :=
  .add
    (.loop "m" (.lit 0) (.var "numFullExp")
      (.loop "i" (.lit 0) (.var "wExp")
        (.loop "d" (.lit 1)
          (.add (.mod (.add (.var "i") (.mul (.var "m") (.var "wExp"))) (.var "nA")) (.lit 1))
          (.req (.add (.var "d") (.lit 1))))))
    (.loop "i" (.lit 0)
      (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "numFullExp") (.var "wExp")))
      (.loop "d" (.lit 1)
        (.add (.mod (.add (.var "i") (.mul (.var "numFullExp") (.var "wExp"))) (.var "nA"))
          (.lit 1))
        (.req (.add (.var "d") (.lit 1)))))

/-- ★ **The split readout's symbolic budget reads `splitWeight w nF wE (L + nA) nA`.** -/
theorem splitLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (nF wE L nA : Nat)
    (hnf : (GExpr.var "numFullExp").eval env ae = nF) (hwe : (GExpr.var "wExp").eval env ae = wE)
    (hL : (GExpr.var "ehL").eval env ae = L) (hna : (GExpr.var "nA").eval env ae = nA) :
    splitLoopR.eval w ae env = splitWeight w nF wE (L + nA) nA := by
  have e : ∀ s x, (GExpr.var s).eval env ae = x →
      (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = x :=
    fun s x h ↦ by simpa [nexpr_eval] using h
  simp only [splitLoopR, splitWeight, ReqE.eval]
  simp [nexpr_eval, e _ _ hnf, e _ _ hwe, e _ _ hL, e _ _ hna]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    congr 1
    omega
  · refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    congr 1
    omega

/-! ## The printed budget -/

/-- `(Σ rv_i < ehL+nA-numFullExp·wExp . Σ rv_d < (numFullExp·wExp+rv_i)%nA . synthEps[rv_d+2])
+ (Σ rv_m < numFullExp . Σ rv_i < wExp . Σ rv_d < (rv_i+rv_m·wExp)%nA . synthEps[rv_d+2])`, as the
spec reader parses it. -/
def splitBound : SExpr :=
  .add
    (.sum "rv_i" (.sub (.add (.var "ehL") (.var "nA")) (.mul (.var "numFullExp") (.var "wExp")))
      (.sum "rv_d" (.mod (.add (.mul (.var "numFullExp") (.var "wExp")) (.var "rv_i")) (.var "nA"))
        (.idx "synthEps" (.add (.var "rv_d") (.lit 2)))))
    (.sum "rv_m" (.var "numFullExp")
      (.sum "rv_i" (.var "wExp")
        (.sum "rv_d" (.mod (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp"))) (.var "nA"))
          (.idx "synthEps" (.add (.var "rv_d") (.lit 2))))))

theorem splitWeight_mono {w w' : Nat → ℝ} (h : ∀ k, w k ≤ w' k) (nF wE nE nA : Nat) :
    splitWeight w nF wE nE nA ≤ splitWeight w' nF wE nE nA := by
  unfold splitWeight
  refine add_le_add ?_ ?_
  · exact List.sum_le_sum fun m _ ↦ List.sum_le_sum fun i _ ↦ List.sum_le_sum fun k _ ↦ h _
  · exact List.sum_le_sum fun i _ ↦ List.sum_le_sum fun k _ ↦ h _

/-- ★★ **The printed split budget is the weight of the context's `synthEps` table**, when the
full windows start before the last exponent bit. -/
theorem splitBound_value (de : DefEnv) (fuel : Nat) (c : Ctx) (nF wE L nA : Nat)
    (hnf : c.lookupVar "numFullExp" = (nF : ℂ)) (hwe : c.lookupVar "wExp" = (wE : ℂ))
    (hL : c.lookupVar "ehL" = (L : ℂ)) (hna : c.lookupVar "nA" = (nA : ℂ)) (hna0 : 0 < nA)
    (hfit : nF * wE ≤ L + nA) :
    (SExpr.evalF de fuel c splitBound).re =
      splitWeight (fun k ↦ (c.lookupArr "synthEps" k).re) nF wE (L + nA) nA := by
  unfold splitBound splitWeight
  rw [evalF_add_any, Complex.add_re, add_comm]
  congr 1
  · rw [evalF_sum_re, evalF_var_any, hnf, toN_cast]
    refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
    set cm := c.withVar "rv_m" ((m : ℕ) : ℂ)
    have lm : ∀ s x, s ≠ "rv_m" → c.lookupVar s = x → cm.lookupVar s = x := by
      intro s x h1 h
      simp only [cm, lookupVar_withVar]
      rw [if_neg (Ne.symm h1), h]
    rw [evalF_sum_re, evalF_var_any, lm _ _ (by decide) hwe, toN_cast]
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
  · have hfw : SExpr.evalF de fuel c (.mul (.var "numFullExp") (.var "wExp")) =
        ((nF * wE : ℕ) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hnf]) (by rw [evalF_var_any, hwe])
    have hnE : SExpr.evalF de fuel c (.add (.var "ehL") (.var "nA")) = ((L + nA : ℕ) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hL]) (by rw [evalF_var_any, hna])
    rw [evalF_sum_re, evalF_sub_nat _ _ _ _ _ _ _ hfit hnE hfw, toN_cast]
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    set ci := c.withVar "rv_i" ((i : ℕ) : ℂ)
    have li : ∀ s x, s ≠ "rv_i" → c.lookupVar s = x → ci.lookupVar s = x := by
      intro s x h1 h
      simp only [ci, lookupVar_withVar]
      rw [if_neg (Ne.symm h1), h]
    have hmod : SExpr.evalF de fuel ci
        (.mod (.add (.mul (.var "numFullExp") (.var "wExp")) (.var "rv_i")) (.var "nA")) =
          (((i + nF * wE) % nA : ℕ) : ℂ) := by
      rw [evalF_mod_nat _ _ _ _ _ (nF * wE + i) nA hna0
        (evalF_add_nat _ _ _ _ _ _ _
          (evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, li _ _ (by decide) hnf])
            (by rw [evalF_var_any, li _ _ (by decide) hwe]))
          (by rw [evalF_var_any]; simp [ci, lookupVar_withVar]))
        (by rw [evalF_var_any, li _ _ (by decide) hna]), Nat.add_comm]
    rw [evalF_sum_re, hmod, toN_cast]
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    set ck := ci.withVar "rv_d" ((k : ℕ) : ℂ)
    have hidx : SExpr.evalF de fuel ck (.add (.var "rv_d") (.lit 2)) = ((k + 2 : ℕ) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [ck, lookupVar_withVar])
        (by rw [evalF_lit_any])
    rw [evalF_idx_any, hidx, toN_cast, lookupArr_withVar, lookupArr_withVar]

/-- ★★ **The printed split budget is at least the depth-weighted budget**, when every
`synthEps[k]` is at least `w k`. -/
theorem splitBound_ge_weight (de : DefEnv) (fuel : Nat) (c : Ctx) (nF wE L nA : Nat)
    (w : Nat → ℝ) (hnf : c.lookupVar "numFullExp" = (nF : ℂ)) (hwe : c.lookupVar "wExp" = (wE : ℂ))
    (hL : c.lookupVar "ehL" = (L : ℂ)) (hna : c.lookupVar "nA" = (nA : ℂ)) (hna0 : 0 < nA)
    (hfit : nF * wE ≤ L + nA) (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    splitWeight w nF wE (L + nA) nA ≤ (SExpr.evalF de fuel c splitBound).re := by
  rw [splitBound_value de fuel c nF wE L nA hnf hwe hL hna hna0 hfit]
  exact splitWeight_mono hsyn nF wE (L + nA) nA

#verify_clean splitWeight_eq
#verify_clean splitLoopR_eval
#verify_clean splitBound_value
#verify_clean splitBound_ge_weight

end FormalRV.Descent.Passes
