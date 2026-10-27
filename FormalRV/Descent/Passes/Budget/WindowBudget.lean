import FormalRV.Descent.Passes.TraceNormSpec
import FormalRV.Descent.Passes.Budget.RequestCount
import FormalRV.Descent.Passes.Budget.RequestBudget
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.QParamSpec.Basis.Rail

/-!
# The printed synthesis budget of the windowed readout

`GE2021` and `CainXu2026` read the exponent through the same windowed semiclassical inverse
QFT: for each multiplication window `m < numMults` and each exponent bit `i < wExp`, three
rotations for every earlier bit `u` of the current `nA`-aligned block.  Its synthesis requests are
the only ones in either program.

* `windowCount nm we na`: how many there are,
  `Σ m < nm . Σ i < we . 3·((i + m·we) - na·⌊m·we/na⌋)`.
* `windowLoopE`: the symbolic count of the readout loop (`RequestCount`); it reads `windowCount`.
* `windowBound`: the budget both artifacts print after `within ||Tr_anc(.)||_1 <=` and subtract
  from the success bound, as the spec reader parses it.  When every entry of `synthEps` is at
  least `δ`, it is at least `δ · windowCount` (`windowBound_ge`).
* `windowLoopR`: the readout loop's requests with their depths (`RequestBudget`); under a weight
  `w` of each depth it reads `windowWeight w`, three `w (k + 2)` for each controlled rotation of
  order `k` (`windowLoopR_eval`).  When `synthEps[d] ≥ w d` at every depth, the printed budget is
  at least `windowWeight w` (`windowBound_ge_weight`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)

/-! ## Sums of the spec language, read in ℝ -/

theorem foldl_add_re (g : Nat → ℂ) :
    ∀ (l : List Nat) (acc : ℂ),
      (l.foldl (fun a j ↦ a + g j) acc).re = acc.re + (l.map (fun j ↦ (g j).re)).sum
  | [], acc => by simp
  | j :: l, acc => by
      rw [List.foldl_cons, foldl_add_re g l, Complex.add_re, List.map_cons, List.sum_cons]
      ring

/-- The real part of a `Σ` is the sum of the real parts of its terms. -/
theorem evalF_sum_re (de : DefEnv) (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr) :
    (SExpr.evalF de f c (.sum v bd bo)).re =
      ((List.range (toN (SExpr.evalF de f c bd))).map
        (fun j ↦ (SExpr.evalF de f (c.withVar v ((j : ℕ) : ℂ)) bo).re)).sum := by
  rw [evalF_sum_any, foldl_add_re, Complex.zero_re, zero_add]

/-- A `Σ` whose `j`-th term is at least `t j`, over `n` terms, is at least `Σ j < n . t j`. -/
theorem evalF_sum_re_ge (de : DefEnv) (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr) (n : Nat)
    (t : Nat → ℝ) (hn : toN (SExpr.evalF de f c bd) = n)
    (ht : ∀ j < n, t j ≤ (SExpr.evalF de f (c.withVar v ((j : ℕ) : ℂ)) bo).re) :
    ((List.range n).map t).sum ≤ (SExpr.evalF de f c (.sum v bd bo)).re := by
  rw [evalF_sum_re, hn]
  exact List.sum_le_sum (fun j hj ↦ ht j (List.mem_range.mp hj))

/-! ## The count -/

/-- The synthesis requests of the windowed readout. -/
def windowCount (nm we na : Nat) : Nat :=
  ((List.range nm).map (fun m ↦
    ((List.range we).map (fun i ↦ 3 * (i + m * we - na * (m * we / na)))).sum)).sum

/-- The readout loop's symbolic count: `m < numMults`, a call binding the window, `i < wExp`, and
three requests per `u` from `nA·⌊m·wExp/nA⌋` to `i + m·wExp`. -/
def windowLoopE : CountE :=
  .loop "m" (.lit 0) (.var "numMults")
    (.call ["wExp", "expWire", "m", "nA"] [.var "wExp", .var "expWire", .var "m", .var "nA"]
      (.loop "i" (.lit 0) (.var "wExp")
        (.loop "u" (.mul (.var "nA") (.div (.mul (.var "m") (.var "wExp")) (.var "nA")))
          (.add (.var "i") (.mul (.var "m") (.var "wExp"))) (.lit 3))))

theorem sum_const_three (n : Nat) : ((List.range n).map (fun _ ↦ 3)).sum = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring

/-- ★ **The readout loop requests `windowCount` rotations.** -/
theorem windowLoopE_eval (ae : ArrEnv) (env : VarEnv) (nm we na : Nat)
    (hnm : (GExpr.var "numMults").eval env ae = nm) (hwe : (GExpr.var "wExp").eval env ae = we)
    (hna : (GExpr.var "nA").eval env ae = na) :
    windowLoopE.eval ae env = windowCount nm we na := by
  have e : ∀ s x, (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = x →
      (GExpr.var s).eval env ae = x := fun s x h ↦ by simpa [nexpr_eval] using h
  have hnm' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "numMults") env)).getD 0
      = nm := by simpa [nexpr_eval] using hnm
  have hwe' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "wExp") env)).getD 0
      = we := by simpa [nexpr_eval] using hwe
  have hna' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "nA") env)).getD 0
      = na := by simpa [nexpr_eval] using hna
  clear e
  simp only [windowLoopE, windowCount, CountE.eval]
  simp [nexpr_eval, hnm', hwe', hna']
  exact congrArg List.sum (List.map_congr_left fun m _ ↦
    congrArg List.sum (List.map_congr_left fun i _ ↦ Nat.mul_comm _ _))

/-! ## The printed budget -/

/-- `(Σ rv_m < numMults . (Σ rv_i < wExp . (Σ rv_u < rv_i+rv_m·wExp-nA·((rv_m·wExp)//nA) .
3·synthEps[rv_i+rv_m·wExp-(nA·((rv_m·wExp)//nA)+rv_u)+2])))`, as the spec reader parses it. -/
def windowBound : SExpr :=
  .sum "rv_m" (.var "numMults") (.sum "rv_i" (.var "wExp") (.sum "rv_u"
    (.sub (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp")))
      (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA"))))
    (.mul (.lit 3) (.idx "synthEps"
      (.add (.sub (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp")))
        (.add (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA")))
          (.var "rv_u")))
        (.lit 2))))))

theorem lookupArr_withVar (c : Ctx) (s : String) (z : ℂ) :
    (c.withVar s z).lookupArr = c.lookupArr := rfl

/-- ★★ **The printed budget is at least `δ` per request**, when every `synthEps` entry is. -/
theorem windowBound_ge (de : DefEnv) (fuel : Nat) (c : Ctx) (nm we na : Nat) (δ : ℝ)
    (hnm : c.lookupVar "numMults" = (nm : ℂ)) (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hsyn : ∀ k, δ ≤ (c.lookupArr "synthEps" k).re) :
    δ * windowCount nm we na ≤ (SExpr.evalF de fuel c windowBound).re := by
  unfold windowBound windowCount
  rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine evalF_sum_re_ge _ _ _ _ _ _ nm _ (by rw [evalF_var_any, hnm, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro m _
  set cm := c.withVar "rv_m" ((m : ℕ) : ℂ)
  have hwe_m : cm.lookupVar "wExp" = (we : ℂ) := by
    rw [lookupVar_withVar]; simpa using hwe
  have hna_m : cm.lookupVar "nA" = (na : ℂ) := by
    rw [lookupVar_withVar]; simpa using hna
  simp only [Function.comp_apply, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine evalF_sum_re_ge _ _ _ _ _ _ we _ (by rw [evalF_var_any, hwe_m, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro i _
  set ci := cm.withVar "rv_i" ((i : ℕ) : ℂ)
  have hv : ∀ s x, s ≠ "rv_i" → s ≠ "rv_m" → c.lookupVar s = x → ci.lookupVar s = x := by
    intro s x h1 h2 h
    simp only [ci, cm, lookupVar_withVar]
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), h]
  have hi : ci.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by simp [ci, lookupVar_withVar]
  have hm : ci.lookupVar "rv_m" = ((m : ℕ) : ℂ) := by simp [ci, cm, lookupVar_withVar]
  have hwe_i := hv "wExp" _ (by decide) (by decide) hwe
  have hna_i := hv "nA" _ (by decide) (by decide) hna
  have hmw : SExpr.evalF de fuel ci (.mul (.var "rv_m") (.var "wExp")) = ((m * we : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hm]) (by rw [evalF_var_any, hwe_i])
  have hlo : SExpr.evalF de fuel ci
      (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA"))) =
        ((na * (m * we / na) : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hna_i])
      (evalF_fdiv_nat _ _ _ _ _ _ _ hmw (by rw [evalF_var_any, hna_i]))
  have hhi : SExpr.evalF de fuel ci (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp"))) =
      ((i + m * we : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hi]) hmw
  have hle : na * (m * we / na) ≤ i + m * we :=
    (Nat.mul_div_le (m * we) na).trans (Nat.le_add_left _ _)
  have hn := evalF_sub_nat _ _ _ _ _ _ _ hle hhi hlo
  have hsum : ((List.range (i + m * we - na * (m * we / na))).map (fun _ ↦ 3 * δ)).sum =
      δ * ((3 * (i + m * we - na * (m * we / na)) : ℕ) : ℝ) := by
    rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]; push_cast; ring
  rw [← hsum]
  refine evalF_sum_re_ge _ _ _ _ _ _ _ _ (by rw [hn, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro u _
  rw [evalF_mul_any, evalF_lit_any, evalF_idx_any, lookupArr_withVar, lookupArr_withVar,
    lookupArr_withVar, show (((3 : ℕ) : ℂ)) = (((3 : ℝ)) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hsyn _) (by norm_num)

/-! ## The budget, depth by depth -/

/-- The depth of the readout's request at bit `i` of window `m`, from earlier bit `u`. -/
def windowDepth : GExpr :=
  .add (.sub (.add (.var "i") (.mul (.var "m") (.var "wExp"))) (.var "u")) (.lit 2)

/-- The readout loop's symbolic budget: three requests of depth `i + m·wExp − u + 2` per `u`. -/
def windowLoopR : ReqE :=
  .loop "m" (.lit 0) (.var "numMults")
    (.call ["wExp", "expWire", "m", "nA"] [.var "wExp", .var "expWire", .var "m", .var "nA"]
      (.loop "i" (.lit 0) (.var "wExp")
        (.loop "u" (.mul (.var "nA") (.div (.mul (.var "m") (.var "wExp")) (.var "nA")))
          (.add (.var "i") (.mul (.var "m") (.var "wExp")))
          (.add (.req windowDepth) (.add (.req windowDepth) (.req windowDepth))))))

/-- ★ **The readout's budget, each request of depth `e` costing `w e`.** -/
noncomputable def windowWeight (w : Nat → ℝ) (nm we na : Nat) : ℝ :=
  ((List.range nm).map (fun m ↦ ((List.range we).map (fun i ↦
    ((List.range (i + m * we - na * (m * we / na))).map (fun j ↦
      3 * w (i + m * we - (na * (m * we / na) + j) + 2))).sum)).sum)).sum

/-- The readout loop's symbolic budget reads `windowWeight`. -/
theorem windowLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (nm we na : Nat)
    (hnm : (GExpr.var "numMults").eval env ae = nm) (hwe : (GExpr.var "wExp").eval env ae = we)
    (hna : (GExpr.var "nA").eval env ae = na) :
    windowLoopR.eval w ae env = windowWeight w nm we na := by
  have hnm' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "numMults") env)).getD 0
      = nm := by simpa [nexpr_eval] using hnm
  have hwe' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "wExp") env)).getD 0
      = we := by simpa [nexpr_eval] using hwe
  have hna' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "nA") env)).getD 0
      = na := by simpa [nexpr_eval] using hna
  simp only [windowLoopR, windowWeight, windowDepth, ReqE.eval]
  simp [nexpr_eval, hnm', hwe', hna']
  simp only [List.sum_map_mul_left]
  ring

/-- ★★ **The printed budget is at least the depth-weighted budget**, when every `synthEps[k]` is at
least `w k`. -/
theorem windowBound_ge_weight (de : DefEnv) (fuel : Nat) (c : Ctx) (nm we na : Nat) (w : Nat → ℝ)
    (hnm : c.lookupVar "numMults" = (nm : ℂ)) (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    windowWeight w nm we na ≤ (SExpr.evalF de fuel c windowBound).re := by
  unfold windowBound windowWeight
  refine evalF_sum_re_ge _ _ _ _ _ _ nm _
    (by rw [evalF_var_any, hnm, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro m _
  set cm := c.withVar "rv_m" ((m : ℕ) : ℂ)
  have hwe_m : cm.lookupVar "wExp" = (we : ℂ) := by
    rw [lookupVar_withVar]; simpa using hwe
  refine evalF_sum_re_ge _ _ _ _ _ _ we _
    (by rw [evalF_var_any, hwe_m, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro i _
  set ci := cm.withVar "rv_i" ((i : ℕ) : ℂ)
  have hv : ∀ s x, s ≠ "rv_i" → s ≠ "rv_m" → c.lookupVar s = x → ci.lookupVar s = x := by
    intro s x h1 h2 h
    simp only [ci, cm, lookupVar_withVar]
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), h]
  have hi : ci.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by simp [ci, lookupVar_withVar]
  have hm : ci.lookupVar "rv_m" = ((m : ℕ) : ℂ) := by simp [ci, cm, lookupVar_withVar]
  have hwe_i := hv "wExp" _ (by decide) (by decide) hwe
  have hna_i := hv "nA" _ (by decide) (by decide) hna
  have hmw : SExpr.evalF de fuel ci (.mul (.var "rv_m") (.var "wExp")) = ((m * we : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hm]) (by rw [evalF_var_any, hwe_i])
  have hlo : SExpr.evalF de fuel ci
      (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA"))) =
        ((na * (m * we / na) : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hna_i])
      (evalF_fdiv_nat _ _ _ _ _ _ _ hmw (by rw [evalF_var_any, hna_i]))
  have hhi : SExpr.evalF de fuel ci (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp"))) =
      ((i + m * we : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hi]) hmw
  have hle : na * (m * we / na) ≤ i + m * we :=
    (Nat.mul_div_le (m * we) na).trans (Nat.le_add_left _ _)
  have hn := evalF_sub_nat _ _ _ _ _ _ _ hle hhi hlo
  refine evalF_sum_re_ge _ _ _ _ _ _ _ _ (by rw [hn, FormalRV.QParamSpec.BasisRail.toN_cast]) ?_
  intro u hu
  set cu := ci.withVar "rv_u" ((u : ℕ) : ℂ)
  have hvu : ∀ s x, s ≠ "rv_u" → ci.lookupVar s = x → cu.lookupVar s = x := by
    intro s x h1 h
    simp only [cu, lookupVar_withVar]
    rw [if_neg (Ne.symm h1), h]
  have hu' : cu.lookupVar "rv_u" = ((u : ℕ) : ℂ) := by simp [cu, lookupVar_withVar]
  have hmw' : SExpr.evalF de fuel cu (.mul (.var "rv_m") (.var "wExp")) = ((m * we : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hvu _ _ (by decide) hm])
      (by rw [evalF_var_any, hvu _ _ (by decide) hwe_i])
  have hlo' : SExpr.evalF de fuel cu
      (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA"))) =
        ((na * (m * we / na) : ℕ) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hvu _ _ (by decide) hna_i])
      (evalF_fdiv_nat _ _ _ _ _ _ _ hmw' (by rw [evalF_var_any, hvu _ _ (by decide) hna_i]))
  have hhi' : SExpr.evalF de fuel cu (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp"))) =
      ((i + m * we : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hvu _ _ (by decide) hi]) hmw'
  have hlu : SExpr.evalF de fuel cu
      (.add (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA")))
        (.var "rv_u")) = ((na * (m * we / na) + u : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ hlo' (by rw [evalF_var_any, hu'])
  have hidx : SExpr.evalF de fuel cu
      (.add (.sub (.add (.var "rv_i") (.mul (.var "rv_m") (.var "wExp")))
        (.add (.mul (.var "nA") (.fdiv (.mul (.var "rv_m") (.var "wExp")) (.var "nA")))
          (.var "rv_u"))) (.lit 2)) =
        ((i + m * we - (na * (m * we / na) + u) + 2 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_sub_nat _ _ _ _ _ _ _ (by omega) hhi' hlu)
      (by rw [evalF_lit_any])
  rw [evalF_mul_any, evalF_lit_any, evalF_idx_any, hidx, FormalRV.QParamSpec.BasisRail.toN_cast,
    lookupArr_withVar, lookupArr_withVar, lookupArr_withVar,
    show (((3 : ℕ)) : ℂ) = (((3 : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hsyn _) (by norm_num)

#verify_clean windowLoopR_eval
#verify_clean windowBound_ge_weight

end FormalRV.Descent.Passes
