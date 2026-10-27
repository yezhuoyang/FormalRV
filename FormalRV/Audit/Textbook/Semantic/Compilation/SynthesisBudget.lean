import FormalRV.Descent.Passes.Budget.BitReadoutBudget
import FormalRV.Audit.Textbook.Resource.Logical.ErrorBudget.ApproxError
import FormalRV.Audit.Textbook.Semantic.Compilation.PrintedRow

/-!
# The synthesis budget of `Textbook.qppm` is at most the printed `E`

The only rotations of textbook Shor that are not Clifford are the controlled rotations of the
inverse Fourier transform; the pass chain replaces each by three synthesised rotations of depth
`i - s + 2`.

* `quiet_lib`, `program_budgetR`: every gadget but `qftInv` requests no synthesis, and the
  program's symbolic budget is the transform's double loop (kernel evaluations on the artifact).
* `program_budget`: at every parameter point and fuel at which the artifact instantiates, its
  certified Clifford+T budget is at most `qftWeight ctDepthEps m`.
* `qftBound_ge_weight`: the printed `E = Σ i < m . Σ s < i . 3·synthEps[i - s + 2]` is at least
  that weight when every `synthEps[k]` is at least the certified error of depth `k`.
* `qftWeight_eq`: the weight is `rowApproxError m`, which `ErrorBudget/ApproxError.lean` bounds by
  `2.44·10⁻⁴` at `m = 4096`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.Audit.Vanilla.ErrorBudget (rowApproxError)
open FormalRV.Descent.Passes.CliffordT (ctEps ctDepthEps ctEps_le_depth)

/-- The gadgets that request no synthesis: all but the inverse Fourier transform. -/
def quietGadgets : List String :=
  (vaArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "qftInv")

theorem quiet_lib : LibRotFree vaArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The depth of the request for the rotation between wires `s < i`. -/
def qftDepth : GExpr := .add (.sub (.var "i") (.var "s")) (.lit 2)

/-- The transform's symbolic budget: three requests per controlled rotation. -/
def qftLoopR : ReqE :=
  .loop "i" (.lit 0) (.var "n")
    (.loop "s" (.lit 0) (.var "i") (.add (.req qftDepth) (.add (.req qftDepth) (.req qftDepth))))

/-- The program's symbolic budget is the transform's, under its call on the `m` exponent
qubits. -/
theorem program_budgetR :
    (reqOf vaArtifact.gadgets quietGadgets 64 vaArtifact.prog).map ReqE.norm =
      some (.call ["n", "base"] [.var "m", .lit 0] qftLoopR) := by
  qppm_kernel_rfl

/-- The depth-weighted budget of the transform on `m` qubits. -/
noncomputable def qftWeight (w : Nat → ℝ) (m : Nat) : ℝ :=
  ((List.range m).map (fun i ↦ ((List.range i).map (fun s ↦ 3 * w (i - s + 2))).sum)).sum

theorem qftLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (n : Nat)
    (hn : (GExpr.var "n").eval env ae = n) : qftLoopR.eval w ae env = qftWeight w n := by
  have hn' : (Option.map (fun p ↦ p.2) (List.find? (fun p ↦ p.1 == "n") env)).getD 0 = n := by
    simpa [nexpr_eval] using hn
  simp only [qftLoopR, qftDepth, qftWeight, ReqE.eval]
  simp [nexpr_eval, hn']
  simp only [List.sum_map_mul_left]
  ring

/-- ★★ **The instantiated artifact's certified synthesis budget** is at most the transform's
depth-weighted budget, at every parameter point and fuel at which it instantiates. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (m : Nat)
    (hm : (GExpr.var "m").eval env aenv = m) {Gp : List QParamPPMAST}
    (hinst : inst vaArtifact.gadgets aenv f env vaArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤ qftWeight ctDepthEps m := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  rw [ReqE.eval]
  apply qftLoopR_eval
  simpa [nexpr_eval] using hm

/-- ★★ **The printed budget is at least the depth-weighted budget**, when every `synthEps[k]` is
at least `w k`. -/
theorem qftBound_ge_weight (de : DefEnv) (fuel : Nat) (c : Ctx) (m : Nat) (w : Nat → ℝ)
    (hm : c.lookupVar "m" = (m : ℂ)) (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    qftWeight w m ≤ (SExpr.evalF de fuel c qftBound).re := by
  unfold qftBound qftWeight
  refine evalF_sum_re_ge _ _ _ _ _ _ m _
    (by rw [evalF_var_any, hm]; exact FormalRV.QParamSpec.BasisRail.toN_cast m) ?_
  intro i _
  set ci := c.withVar "rv_i" ((i : ℕ) : ℂ)
  have hi : ci.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by simp [ci, lookupVar_withVar]
  refine evalF_sum_re_ge _ _ _ _ _ _ i _
    (by rw [evalF_var_any, hi]; exact FormalRV.QParamSpec.BasisRail.toN_cast i) ?_
  intro s hs
  set cs := ci.withVar "rv_s" ((s : ℕ) : ℂ)
  have hs' : cs.lookupVar "rv_s" = ((s : ℕ) : ℂ) := by simp [cs, lookupVar_withVar]
  have hi' : cs.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by
    simp only [cs, lookupVar_withVar]
    rw [if_neg (by decide), hi]
  have hidx : SExpr.evalF de fuel cs (.add (.sub (.var "rv_i") (.var "rv_s")) (.lit 2)) =
      ((i - s + 2 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_sub_nat _ _ _ _ _ _ _ (by omega) (by rw [evalF_var_any, hi'])
        (by rw [evalF_var_any, hs']))
      (by rw [evalF_lit_any])
  rw [evalF_mul_any, evalF_lit_any, evalF_idx_any, hidx, FormalRV.QParamSpec.BasisRail.toN_cast,
    lookupArr_withVar, lookupArr_withVar,
    show (((3 : ℕ)) : ℂ) = (((3 : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hsyn _) (by norm_num)

theorem list_range_sum (f : Nat → ℝ) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The weight at the certified errors is the row's approximation error. -/
theorem qftWeight_eq (m : Nat) : qftWeight ctDepthEps m = rowApproxError m := by
  unfold qftWeight rowApproxError
  rw [list_range_sum]
  exact Finset.sum_congr rfl fun i _ ↦ list_range_sum _ i

#verify_clean quiet_lib
#verify_clean program_budgetR
#verify_clean program_budget
#verify_clean qftBound_ge_weight
#verify_clean qftWeight_eq

end FormalRV.Audit.Vanilla.Compilation
