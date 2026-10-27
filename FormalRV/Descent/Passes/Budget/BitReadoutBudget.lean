import FormalRV.Descent.Passes.Budget.WindowBudget

/-!
# The printed synthesis budget of the bit-serial readout

A readout that runs the semiclassical inverse QFT one exponent bit at a time (`gIdealIQFTRead` at
`wExp = 1`, bit `p` in the role of the window `m`) over `nE` exponent bits requests, at bit `p`,
three rotations for every earlier bit `u` of the current `nA`-aligned block.  Its counts are the
windowed readout's at one bit per window: `windowCount nE 1 nA` requests, of weight
`windowWeight w nE 1 nA`.

* `bitLoopE`, `bitLoopR`: the loop's symbolic count and budget (`RequestCount`, `RequestBudget`),
  as the passes read them off the artifact; `bitLoopE_eval`, `bitLoopR_eval` evaluate them.
* `bitBound nE`: the budget the artifact prints after `within ||Tr_anc(.)||_1 <=` for a loop over
  `nE` bits, as the spec reader parses it; `bitBound_ge_weight`: when `synthEps[d] ≥ w d` at every
  depth, it is at least `windowWeight w nE 1 nA`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)

/-! ## The count -/

/-- The bit-serial loop's symbolic count: `p < nE`, a call binding bit `p` as a window of width
one, `i < wExp`, and three requests per `u` from `nA·⌊m·wExp/nA⌋` to `i + m·wExp`. -/
def bitLoopE : CountE :=
  .loop "p" (.lit 0) (.var "nE")
    (.call ["wExp", "expWire", "m", "nA"] [.lit 1, .var "expWire", .var "p", .var "nA"]
      (.loop "i" (.lit 0) (.var "wExp")
        (.loop "u" (.mul (.var "nA") (.div (.mul (.var "m") (.var "wExp")) (.var "nA")))
          (.add (.var "i") (.mul (.var "m") (.var "wExp"))) (.lit 3))))

/-- ★ **The bit-serial loop requests `windowCount nE 1 nA` rotations.** -/
theorem bitLoopE_eval (ae : ArrEnv) (env : VarEnv) (ne na : Nat)
    (hne : (GExpr.var "nE").eval env ae = ne) (hna : (GExpr.var "nA").eval env ae = na) :
    bitLoopE.eval ae env = windowCount ne 1 na := by
  have hne' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "nE") env)).getD 0
      = ne := by simpa [nexpr_eval] using hne
  have hna' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "nA") env)).getD 0
      = na := by simpa [nexpr_eval] using hna
  simp only [bitLoopE, windowCount, CountE.eval]
  simp [nexpr_eval, hne', hna']
  exact congrArg List.sum (List.map_congr_left fun p _ ↦ Nat.mul_comm _ _)

/-! ## The budget, depth by depth -/

/-- The bit-serial loop's symbolic budget: three requests of depth `i + m·wExp − u + 2` per `u`. -/
def bitLoopR : ReqE :=
  .loop "p" (.lit 0) (.var "nE")
    (.call ["wExp", "expWire", "m", "nA"] [.lit 1, .var "expWire", .var "p", .var "nA"]
      (.loop "i" (.lit 0) (.var "wExp")
        (.loop "u" (.mul (.var "nA") (.div (.mul (.var "m") (.var "wExp")) (.var "nA")))
          (.add (.var "i") (.mul (.var "m") (.var "wExp")))
          (.add (.req windowDepth) (.add (.req windowDepth) (.req windowDepth))))))

/-- The bit-serial loop's symbolic budget reads `windowWeight w nE 1 nA`. -/
theorem bitLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (ne na : Nat)
    (hne : (GExpr.var "nE").eval env ae = ne) (hna : (GExpr.var "nA").eval env ae = na) :
    bitLoopR.eval w ae env = windowWeight w ne 1 na := by
  have hne' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "nE") env)).getD 0
      = ne := by simpa [nexpr_eval] using hne
  have hna' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "nA") env)).getD 0
      = na := by simpa [nexpr_eval] using hna
  simp only [bitLoopR, windowWeight, windowDepth, ReqE.eval]
  simp [nexpr_eval, hne', hna']
  simp only [List.sum_map_mul_left]
  ring

/-! ## The printed budget -/

/-- `(Σ rv_p < nE . (Σ rv_i < 1 . (Σ rv_u < rv_i+rv_p-nA·(rv_p//nA) .
3·synthEps[rv_i+rv_p-(nA·(rv_p//nA)+rv_u)+2])))`, as the spec reader parses it, over the printed
bit count `nE`. -/
def bitBound (nE : SExpr) : SExpr :=
  .sum "rv_p" nE (.sum "rv_i" (.lit 1) (.sum "rv_u"
    (.sub (.add (.var "rv_i") (.var "rv_p"))
      (.mul (.var "nA") (.fdiv (.var "rv_p") (.var "nA"))))
    (.mul (.lit 3) (.idx "synthEps"
      (.add (.sub (.add (.var "rv_i") (.var "rv_p"))
        (.add (.mul (.var "nA") (.fdiv (.var "rv_p") (.var "nA"))) (.var "rv_u")))
        (.lit 2))))))

/-- ★★ **The printed bit-serial budget is at least the depth-weighted budget**, when every
`synthEps[k]` is at least `w k`. -/
theorem bitBound_ge_weight (de : DefEnv) (fuel : Nat) (c : Ctx) (nE : SExpr) (ne na : Nat)
    (w : Nat → ℝ) (hne : toN (SExpr.evalF de fuel c nE) = ne)
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    windowWeight w ne 1 na ≤ (SExpr.evalF de fuel c (bitBound nE)).re := by
  unfold bitBound windowWeight
  refine evalF_sum_re_ge _ _ _ _ _ _ ne _ hne ?_
  intro p _
  set cp := c.withVar "rv_p" ((p : ℕ) : ℂ)
  refine evalF_sum_re_ge _ _ _ _ _ _ 1 _
    (by rw [evalF_lit_any]; exact FormalRV.QParamSpec.BasisRail.toN_cast 1) ?_
  intro i _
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
  refine evalF_sum_re_ge _ _ _ _ _ _ _ _ (by rw [hn, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro u _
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
  rw [evalF_mul_any, evalF_lit_any, evalF_idx_any, hidx, FormalRV.QParamSpec.BasisRail.toN_cast,
    lookupArr_withVar, lookupArr_withVar, lookupArr_withVar,
    show (((3 : ℕ)) : ℂ) = (((3 : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hsyn _) (by norm_num)

#verify_clean bitLoopE_eval
#verify_clean bitLoopR_eval
#verify_clean bitBound_ge_weight

end FormalRV.Descent.Passes
