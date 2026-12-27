import FormalRV.Descent.Passes.Budget.RecycledReadoutBudget

/-!
# The printed synthesis budget of a recycled-window readout with its first window apart

A driver that reads a first window of `w0` exponent bits and then `nWin` windows of `wWin` bits
(the windowed double-scalar multiplication of Häner et al. 2026, whose first lookup is wider than
the others) has the readout of `RecycledReadoutBudget` in two parts: the first window's bits
`i < w0`, then bit `i` of window `m` at exponent position `i + m·wWin + w0`.  Before measuring a
bit it rotates it by every earlier bit of the same register of `nb + 1` bits, so `position %
(nb + 1)` classically controlled rotations, the `d`-th of depth `d + 1`.

* `headWeight w nW wW w0 nA`: the first window's weight plus the other windows';
* `headLoopR`, `headLoopR_eval`: the budget the pass reads off such a driver;
* `headBound`, `headBound_value`, `headBound_ge_weight`: the budget the artifact prints.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)

/-- The depth-weighted budget of the readout with its first window apart: the first window's `w0`
bits, then the `nW` windows of `wW` bits; a bit at exponent position `x` and the `k`-th earlier
bit of its register, a request of depth `k + 2`. -/
noncomputable def headWeight (w : Nat → ℝ) (nW wW w0 nA : Nat) : ℝ :=
  ((List.range w0).map (fun i ↦
    ((List.range (i % nA)).map (fun k ↦ w (k + 2))).sum)).sum +
  ((List.range nW).map (fun m ↦
    ((List.range wW).map (fun i ↦
      ((List.range ((i + m * wW + w0) % nA)).map (fun k ↦ w (k + 2))).sum)).sum)).sum

/-! ## The budget, depth by depth -/

/-- The readout's symbolic budget: `i < w0`, then `m < nWin`, `i < wWin`, and one request of depth
`d + 1` for each `d` from `1` to the bit's earlier bits of its register of `nb + 1` bits. -/
def headLoopR : ReqE :=
  .add
    (.loop "i" (.lit 0) (.var "w0")
      (.loop "d" (.lit 1) (.add (.mod (.var "i") (.add (.var "nb") (.lit 1))) (.lit 1))
        (.req (.add (.var "d") (.lit 1)))))
    (.loop "m" (.lit 0) (.var "nWin")
      (.loop "i" (.lit 0) (.var "wWin")
        (.loop "d" (.lit 1)
          (.add (.mod (.add (.add (.var "i") (.mul (.var "m") (.var "wWin"))) (.var "w0"))
            (.add (.var "nb") (.lit 1))) (.lit 1))
          (.req (.add (.var "d") (.lit 1))))))

/-- **The readout's symbolic budget reads `headWeight w nW wW w0 (nb + 1)`.** -/
theorem headLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (nW wW w0 nb : Nat)
    (hnw : (GExpr.var "nWin").eval env ae = nW) (hww : (GExpr.var "wWin").eval env ae = wW)
    (hw0 : (GExpr.var "w0").eval env ae = w0) (hnb : (GExpr.var "nb").eval env ae = nb) :
    headLoopR.eval w ae env = headWeight w nW wW w0 (nb + 1) := by
  have e : ∀ s x, (GExpr.var s).eval env ae = x →
      (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = x :=
    fun s x h ↦ by simpa [nexpr_eval] using! h
  simp only [headLoopR, headWeight, ReqE.eval]
  simp [nexpr_eval, e _ _ hnw, e _ _ hww, e _ _ hw0, e _ _ hnb]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    congr 1
    omega
  · refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    congr 1
    omega

/-! ## The printed budget -/

/-- `(Σ rv_m < nWin . Σ rv_i < wWin . Σ rv_d < (rv_i+rv_m·wWin+w0)%(nb+1) . synthEps[rv_d+2])
+ (Σ rv_i < w0 . Σ rv_d < rv_i%(nb+1) . synthEps[rv_d+2])`, as the spec reader parses it. -/
def headBound : SExpr :=
  .add
    (.sum "rv_m" (.var "nWin")
      (.sum "rv_i" (.var "wWin")
        (.sum "rv_d"
          (.mod (.add (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wWin"))) (.var "w0"))
            (.add (.var "nb") (.lit 1)))
          (.idx "synthEps" (.add (.var "rv_d") (.lit 2))))))
    (.sum "rv_i" (.var "w0")
      (.sum "rv_d" (.mod (.var "rv_i") (.add (.var "nb") (.lit 1)))
        (.idx "synthEps" (.add (.var "rv_d") (.lit 2)))))

theorem headWeight_mono {w w' : Nat → ℝ} (h : ∀ k, w k ≤ w' k) (nW wW w0 nA : Nat) :
    headWeight w nW wW w0 nA ≤ headWeight w' nW wW w0 nA := by
  unfold headWeight
  refine add_le_add ?_ ?_
  · exact List.sum_le_sum fun i _ ↦ List.sum_le_sum fun k _ ↦ h _
  · exact List.sum_le_sum fun m _ ↦ List.sum_le_sum fun i _ ↦ List.sum_le_sum fun k _ ↦ h _

/-- **The printed budget is the weight of the context's `synthEps` table.** -/
theorem headBound_value (de : DefEnv) (fuel : Nat) (c : Ctx) (nW wW w0 nb : Nat)
    (hnw : c.lookupVar "nWin" = (nW : ℂ)) (hww : c.lookupVar "wWin" = (wW : ℂ))
    (hw0 : c.lookupVar "w0" = (w0 : ℂ)) (hnb : c.lookupVar "nb" = (nb : ℂ)) :
    (SExpr.evalF de fuel c headBound).re =
      headWeight (fun k ↦ (c.lookupArr "synthEps" k).re) nW wW w0 (nb + 1) := by
  unfold headBound headWeight
  rw [evalF_add_any, Complex.add_re, add_comm]
  congr 1
  · rw [evalF_sum_re, evalF_var_any, hw0, toN_natCast]
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    set ci := c.withVar "rv_i" ((i : ℕ) : ℂ)
    have li : ∀ s x, s ≠ "rv_i" → c.lookupVar s = x → ci.lookupVar s = x := by
      intro s x h1 h
      simp only [ci, lookupVar_withVar]
      rw [ite_eq_right (Ne.symm h1), h]
    have hmod : SExpr.evalF de fuel ci (.mod (.var "rv_i") (.add (.var "nb") (.lit 1))) =
        ((i % (nb + 1) : ℕ) : ℂ) :=
      evalF_mod_nat _ _ _ _ _ _ _ (Nat.succ_pos nb)
        (by rw [evalF_var_any]; simp [ci, lookupVar_withVar])
        (evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, li _ _ (by decide) hnb])
          (by rw [evalF_lit_any]))
    rw [evalF_sum_re, hmod, toN_natCast]
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    set ck := ci.withVar "rv_d" ((k : ℕ) : ℂ)
    have hidx : SExpr.evalF de fuel ck (.add (.var "rv_d") (.lit 2)) = ((k + 2 : ℕ) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [ck, lookupVar_withVar])
        (by rw [evalF_lit_any])
    rw [evalF_idx_any, hidx, toN_natCast, lookupArr_withVar, lookupArr_withVar]
  · rw [evalF_sum_re, evalF_var_any, hnw, toN_natCast]
    refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
    set cm := c.withVar "rv_m" ((m : ℕ) : ℂ)
    have lm : ∀ s x, s ≠ "rv_m" → c.lookupVar s = x → cm.lookupVar s = x := by
      intro s x h1 h
      simp only [cm, lookupVar_withVar]
      rw [ite_eq_right (Ne.symm h1), h]
    rw [evalF_sum_re, evalF_var_any, lm _ _ (by decide) hww, toN_natCast]
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    set ci := cm.withVar "rv_i" ((i : ℕ) : ℂ)
    have li : ∀ s x, s ≠ "rv_i" → cm.lookupVar s = x → ci.lookupVar s = x := by
      intro s x h1 h
      simp only [ci, lookupVar_withVar]
      rw [ite_eq_right (Ne.symm h1), h]
    have hmod : SExpr.evalF de fuel ci
        (.mod (.add (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wWin"))) (.var "w0"))
          (.add (.var "nb") (.lit 1))) = (((i + m * wW + w0) % (nb + 1) : ℕ) : ℂ) :=
      evalF_mod_nat _ _ _ _ _ _ _ (Nat.succ_pos nb)
        (evalF_add_nat _ _ _ _ _ _ _
          (evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [ci, lookupVar_withVar])
            (evalF_mul_nat _ _ _ _ _ _ _
              (by rw [evalF_var_any, li "rv_m" ((m : ℕ) : ℂ) (by decide)
                (by simp [cm, lookupVar_withVar])])
              (by rw [evalF_var_any, li _ _ (by decide) (lm _ _ (by decide) hww)])))
          (by rw [evalF_var_any, li _ _ (by decide) (lm _ _ (by decide) hw0)]))
        (evalF_add_nat _ _ _ _ _ _ _
          (by rw [evalF_var_any, li _ _ (by decide) (lm _ _ (by decide) hnb)])
          (by rw [evalF_lit_any]))
    rw [evalF_sum_re, hmod, toN_natCast]
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    set ck := ci.withVar "rv_d" ((k : ℕ) : ℂ)
    have hidx : SExpr.evalF de fuel ck (.add (.var "rv_d") (.lit 2)) = ((k + 2 : ℕ) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any]; simp [ck, lookupVar_withVar])
        (by rw [evalF_lit_any])
    rw [evalF_idx_any, hidx, toN_natCast, lookupArr_withVar, lookupArr_withVar, lookupArr_withVar]

/-- **The printed budget is at least the depth-weighted budget**, when every `synthEps[k]` is at
least `w k`. -/
theorem headBound_ge_weight (de : DefEnv) (fuel : Nat) (c : Ctx) (nW wW w0 nb : Nat)
    (w : Nat → ℝ) (hnw : c.lookupVar "nWin" = (nW : ℂ)) (hww : c.lookupVar "wWin" = (wW : ℂ))
    (hw0 : c.lookupVar "w0" = (w0 : ℂ)) (hnb : c.lookupVar "nb" = (nb : ℂ))
    (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    headWeight w nW wW w0 (nb + 1) ≤ (SExpr.evalF de fuel c headBound).re := by
  rw [headBound_value de fuel c nW wW w0 nb hnw hww hw0 hnb]
  exact headWeight_mono hsyn nW wW w0 (nb + 1)

/-- **The budget is at most `(w0 + nW·wW)·C`** when every bit's prefix sum of weights is at most
`C`: one share for each exponent bit read. -/
theorem headWeight_le (w : Nat → ℝ) (C : ℝ)
    (hC : ∀ x, ((List.range x).map (fun k ↦ w (k + 2))).sum ≤ C) (nW wW w0 nA : Nat) :
    headWeight w nW wW w0 nA ≤ ((w0 + nW * wW : ℕ) : ℝ) * C := by
  unfold headWeight
  have hconst : ∀ (n : Nat) (x : ℝ), ((List.range n).map (fun _ ↦ x)).sum = n * x := by
    intro n x; simp [List.sum_replicate, nsmul_eq_mul]
  have h1 : ((List.range w0).map (fun i ↦
      ((List.range (i % nA)).map (fun k ↦ w (k + 2))).sum)).sum ≤ w0 * C :=
    calc _ ≤ ((List.range w0).map (fun _ ↦ C)).sum := List.sum_le_sum fun i _ ↦ hC _
      _ = _ := hconst _ _
  have h2 : ((List.range nW).map (fun m ↦
      ((List.range wW).map (fun i ↦
        ((List.range ((i + m * wW + w0) % nA)).map (fun k ↦ w (k + 2))).sum)).sum)).sum ≤
      nW * (wW * C) :=
    calc _ ≤ ((List.range nW).map (fun _ ↦ (wW : ℝ) * C)).sum :=
          List.sum_le_sum fun m _ ↦
            calc _ ≤ ((List.range wW).map (fun _ ↦ C)).sum := List.sum_le_sum fun i _ ↦ hC _
              _ = _ := hconst _ _
      _ = _ := hconst _ _
  push_cast
  linarith

#verify_clean headLoopR_eval
#verify_clean headBound_value
#verify_clean headBound_ge_weight
#verify_clean headWeight_le

end FormalRV.Descent.Passes
