import FormalRV.QParamSpecPPM.Certificates.PendingCertificate
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation

/-!
# Actual compiler certificates and the target file's parsed approximation specification

The compiler theorem derives the completed error by certificate induction. Source and target
execution pins are separate: they compare each interpreter with its own command model, never
the source channel with the target channel. In particular successful parsing or compilation
cannot silently supply a failed call-instantiation or allocation pin.

The specification theorem retains the existing parsed `SpecBlock` and reuses the proved source
row. Its budget is exactly the target row's `within` expression under its original binders.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PendingCertifiedSpec

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PendingCertificate

/-- Construct the existing closed compiler capsule; its error is a conclusion of induction,
not a caller-supplied whole-program bound. The execution pins include source call elaboration
and target synthesis, inlining, measurement bindings, and fresh-record allocation. -/
theorem closed_of_certificate {gs : GadgetEnv} {sfuel : Nat} {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {tfuel : Nat} {cfg : Placement} {before after : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat} {site : GExpr}
    {pend : PendingRun} {src : Circ} {target : QParamPPMAST} {W : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : Certificate dim aenv (.closed site pend) env off src target W Cp Cs J ε)
    (hs : PendingCompiler.SourceAt gs sfuel aenv dim env off src Cs)
    (ht : Realizes policy genv tfuel cfg before after aenv dim env target Cp) :
    PendingCompiler.Closed gs sfuel policy genv tfuel cfg before after
      aenv dim env off site src target W Cp Cs J ε := by
  obtain ⟨tp, hp, he⟩ := h.graph
  exact ⟨⟨tp, pend, hp, he⟩, hs, ht, h.sound⟩

/-- Conditional correctness of the production compiler for any finite certified program,
including nested loops and calls. No compiler equation or final approximation is assumed. -/
theorem compiler_correct {gs : GadgetEnv} {sfuel : Nat} {policy : Synthesis.Policy}
    {rawGenv genv : PPMGadgetEnv} {tfuel : Nat} {ab mb ma : GExpr} {after : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {pend : PendingRun}
    {src : Circ} {target : QParamPPMAST} {W : List Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (hg : Synthesis.resolveGadgets policy rawGenv = some genv)
    (h : Certificate dim aenv (.closed (.lit 0) pend) env 0 src target W Cp Cs J ε)
    (hs : PendingCompiler.SourceAt gs sfuel aenv dim env 0 src Cs)
    (ht : Realizes policy genv tfuel ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after
      aenv dim env target Cp) :
    Circ.toQParamPPMAST src = some target ∧
      (FormalRV.QParam.elabAt gs aenv sfuel env src).toBaseCom aenv dim env 0 = some Cs ∧
      ∃ actual : BaseCom dim,
        Synthesis.denote policy rawGenv tfuel aenv dim ab mb ma env target = some actual ∧
        Junk.ApproxLowersUpToJunkOn W actual Cs J ε :=
  (closed_of_certificate h hs ht).correct hg

/-- The exact parsed target row's remaining obligations. No alternative error expression
or postcondition replaces the one in the `.qppm` artifact. `junkInvisible` prevents a
claimed junk map from hiding a wrong data frame from this row's assertion. -/
noncomputable def conditions (target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (pend : PendingRun)
    (src : Circ) (p : QParamPPMAST) (Cp Cs : BaseCom dim)
    (J : Ctx → DensityMat dim → DensityMat dim) (W : Ctx → List Nat) (ε : Ctx → ℝ) : Prop :=
  underBinders de fuel target.binders c (fun c' =>
    match target.assumes, target.ensures with
    | some pre, some post =>
        let ρin := QParamSpec.Hoare.PreparedState de fuel c' dim pre
        errorWellFormed de fuel c' post ∧ Junk.CleanOn dim (W c') ρin ∧
          Certificate dim aenv (.closed (.lit 0) pend) env 0 src p
            (W c') Cp Cs (J c') (ε c') ∧
          junkInvisible de fuel c' dim post (J c') (c_eval Cs ρin) ∧
          ε c' ≤ errorValue de fuel c' post
    | _, _ => False)

/-- Derive the old lowering obligations, allowing the allocator's actual command syntax
to differ from the model by an explicitly proved equality of its own channel. -/
theorem conditions.lowering {target : SpecBlock} {de : DefEnv} {fuel : Nat}
    {c : Ctx} {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {pend : PendingRun}
    {src : Circ} {p : QParamPPMAST} {Cp Cs actual : BaseCom dim}
    {J : Ctx → DensityMat dim → DensityMat dim} {W : Ctx → List Nat} {ε : Ctx → ℝ}
    (h : conditions target de fuel c dim env aenv pend src p Cp Cs J W ε)
    (heq : ∀ ρ, c_eval actual ρ = c_eval Cp ρ) :
    approxLoweringConditions target de fuel c dim actual Cs J W ε := by
  unfold conditions at h
  unfold approxLoweringConditions
  refine underBinders_mp1 de fuel target.binders c _ _ ?_ h
  intro c' hc
  cases ha : target.assumes with
  | none => simp only [ha] at hc
  | some pre =>
      cases hp : target.ensures with
      | none => simp only [ha, hp] at hc
      | some post =>
          simp only [ha, hp] at hc ⊢
          refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2.1, hc.2.2.2.2⟩
          intro ρ hρ
          rw [heq]
          exact hc.2.2.1.sound ρ hρ

/-- Reuse the already proved source quantum row and derive the target's parsed error row
from local certificates. This theorem assumes neither a composed target error nor a new
proof of the source algorithm. -/
theorem spec_of_certificates {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (pend : PendingRun)
    (src : Circ) (p : QParamPPMAST) (Cp Cs actual : BaseCom dim)
    (J : Ctx → DensityMat dim → DensityMat dim) (W : Ctx → List Nat) (ε : Ctx → ℝ)
    (hsource : specTriple source de fuel c dim Cs)
    (hcert : conditions target de fuel c dim env aenv pend src p Cp Cs J W ε)
    (heq : ∀ ρ, c_eval actual ρ = c_eval Cp ρ) :
    approxSpecTriple target de fuel c dim actual :=
  approxSpecTriple_of_approx_clean_lowering hclauses de fuel c dim actual Cs J W ε
    hsource (hcert.lowering heq)

#verify_clean FormalRV.QParamSpecPPM.PendingCertifiedSpec.closed_of_certificate
#verify_clean FormalRV.QParamSpecPPM.PendingCertifiedSpec.compiler_correct
#verify_clean FormalRV.QParamSpecPPM.PendingCertifiedSpec.spec_of_certificates

end FormalRV.QParamSpecPPM.PendingCertifiedSpec
