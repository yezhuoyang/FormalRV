import FormalRV.Descent.Passes.CliffordT.CliffordTSpec
import FormalRV.Descent.Passes.Budget.BudgetCount
import FormalRV.Descent.Passes.Ground.GroundProgram

/-!
# The pass chain's endpoint under the Clifford+T policy

`ctPolicy` synthesises every rotation request as a certified Clifford+T word (`CliffordTSpec`).
Its bodies call no gadget (`ctPolicy_callFree`), and each request with a literal depth costs at
most `2·10⁻⁹` (`ctEps_le`).  Instantiation writes every depth as a literal, so the budget of an
instantiated artifact is at most `2·10⁻⁹` per request (`ct_budget_le`).

`ground_endpoint_ct` is `ground_endpoint_synth` with the policy fixed: no synthesis hypothesis
remains.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.CliffordT

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Descent.Passes

theorem callFree_quarter (site m0 m1 : GExpr) (r : RotSym) :
    ∀ x ∈ NamedQuarterAllocation.instructions site m0 m1 r, CallFree x = true := by
  unfold NamedQuarterAllocation.instructions
  split <;> simp [CallFree]

theorem callFree_T (a b c m0 m1 m2 m3 m4 m5 : GExpr) (r : RotSym) :
    ∀ x ∈ NamedTAllocation.instructions a b c m0 m1 m2 m3 m4 m5 r, CallFree x = true := by
  have hq := callFree_seqAll _ (callFree_quarter b m2 m3 ⟨false, .lit 2, r.axis⟩)
  have hn := callFree_quarter c m4 m5 ⟨true, .lit 2, r.axis⟩
  unfold NamedTAllocation.instructions
  split <;> simp_all [CallFree]

theorem callFree_tmplList (a b c : GExpr) (m : Nat → GExpr) (r : RotSym) :
    ∀ x ∈ tmplList a b c m r, CallFree x = true := by
  unfold tmplList
  split
  · simp [CallFree]
  · exact callFree_quarter _ _ _ _
  · exact callFree_T _ _ _ _ _ _ _ _ _ _
  · simp

theorem callFree_groundBlock (env : VarEnv) (ae : ArrEnv) (σ : Cursor) :
    ∀ (n mn : Nat) (rs : List RotSym), ∀ x ∈ groundBlock env ae σ n mn rs, CallFree x = true
  | _, _, [] => by simp [groundBlock]
  | n, mn, r :: rs => by
      intro x hx
      simp only [groundBlock, List.mem_append] at hx
      rcases hx with hx | hx
      · exact callFree_tmplList _ _ _ _ _ x hx
      · exact callFree_groundBlock env ae σ _ _ rs x hx

/-- The Clifford+T policy's bodies call no gadget. -/
theorem ctPolicy_callFree (ae : ArrEnv) :
    ∀ q b, ctPolicy ae q = some b → CallFree b = true := by
  intro q b h
  unfold ctPolicy at h
  split at h <;> simp only [Option.some.injEq] at h <;> subst h
  · rfl
  · exact callFree_seqAll _ (callFree_groundBlock [] ae blockOrigin 0 0 _)
  · exact callFree_seqAll _ (callFree_groundBlock [] ae blockOrigin 0 0 _)
  · rfl

/-- ★★★ **The Clifford+T budget of an instantiated program is at most `2·10⁻⁹` per synthesis
request.** -/
theorem ct_budget_le (genv : PPMGadgetEnv) (ae : ArrEnv) (f : Nat) (env : VarEnv)
    (p : QParamPPMAST) (G : List QParamPPMAST) (h : inst genv ae f env p = some G) :
    budget (ctEps ae) G ≤ 2 / 10 ^ 9 * countAll G :=
  budget_le_count (ctEps ae) (fun q hq ↦ ctEps_le ae q hq) (by norm_num) G
    (inst_reqLit genv ae f env p G h)

/-- ★★★★★★★ **The pass chain's endpoint under the Clifford+T policy**, with no synthesis
hypothesis: once admitted and fitted, the printed artifact denotes a channel within
`budget (ctEps ae)` — at most `2·10⁻⁹` per synthesis request — of the source's, in the observable
(trace-distance) sense, up to junk on fresh resources. -/
theorem ground_endpoint_ct (gs : GadgetEnv) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    Endpoint gs (ctPolicy ae) (ctEps ae) genvC ae dim D Bmax Rmax ab mb ma env c T :=
  ground_endpoint_synth gs (ctPolicy ae) (ctEps ae) genvC ae dim D Bmax Rmax ab mb ma env c T
    (ct_cert_checked genvC ae dim D Bmax Rmax) hgs hlibC hT hshift (ctPolicy_callFree ae) hD hA hR
    hM n hadm

#verify_clean ctPolicy_callFree
#verify_clean ct_budget_le
#verify_clean ground_endpoint_ct

end FormalRV.Descent.Passes.CliffordT
