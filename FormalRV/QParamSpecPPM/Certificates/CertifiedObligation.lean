import FormalRV.QParamSpecPPM.Certificates.StructuralCertificate
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation
import FormalRV.QParamPPM.PendingDerivation

/-!
# Transfer proved source specifications using local compilation certificates

The target's binders, input assertion, output assertion, and error expression are the ones
parsed from its `.qppm` file. The composed lowering estimate is obtained by certificate
induction. It is not an assumption of this entry point. The caller supplies only the local
rule library, its structural proof certificate, and the remaining visible spec conditions.

This is conditional compiler correctness: successful compiler output and successful actual
target interpretation are required. Compiler success alone does not discharge allocation,
freshness, local-gate, or synthesis-policy obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedObligation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.ApproximateObligation
open FormalRV.QParamSpecPPM.StructuralApproximation
open FormalRV.QParamSpecPPM.StructuralCertificate

/-- Certificate obligations under the SAME parsed binders as the target specification.
The whole-program approximation premise of `approxLoweringConditions` is replaced by a
proof tree built from local rules. The parsed error remains the final numerical authority. -/
noncomputable def certificateConditions (target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (Leaf : LeafRule dim)
    (p src : Circ) (Cp Cs : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (W : Ctx → List Nat) (ε : Ctx → ℝ) : Prop :=
  underBinders de fuel target.binders c (fun c' =>
    match target.assumes, target.ensures with
    | some pre, some post =>
        let ρin := inputDensity de fuel c' dim pre
        errorWellFormed de fuel c' post ∧ Junk.CleanOn dim (W c') ρin ∧
          Derivation dim aenv Leaf env 0 0 (W c') p src Cp Cs (J c') (ε c') ∧
          junkInvisible de fuel c' dim post (J c') (c_eval Cs ρin) ∧
          ε c' ≤ errorValue de fuel c' post
    | _, _ => False)

/-- The structural induction discharges the previously assumed composed lowering bound. -/
theorem certificateConditions.lowering {target : SpecBlock} {de : DefEnv} {fuel : Nat}
    {c : Ctx} {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {Leaf : LeafRule dim}
    {p src : Circ} {Cp Cs : BaseCom dim} {J : Ctx → DensityMat dim → DensityMat dim}
    {W : Ctx → List Nat} {ε : Ctx → ℝ}
    (hleaf : ∀ en po so wires pc sc Cpc Csc junk error,
      Leaf en po so wires pc sc Cpc Csc junk error →
        Capsule aenv dim en po so wires pc sc Cpc Csc junk error)
    (h : certificateConditions target de fuel c dim env aenv Leaf p src Cp Cs J W ε) :
    approxLoweringConditions target de fuel c dim Cp Cs J W ε := by
  unfold certificateConditions at h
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
          exact ⟨hc.1, hc.2.1, (hc.2.2.1.sound hleaf).approximation,
            hc.2.2.2.1, hc.2.2.2.2⟩

/-- Reuse the proved `.prog` row directly. All approximation reasoning comes from local
compilation rules plus the structural induction, checked against the `.qppm` row's budget. -/
theorem spec_of_certificate {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (Leaf : LeafRule dim)
    (p src : Circ) (Cp Cs : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (W : Ctx → List Nat) (ε : Ctx → ℝ)
    (hleaf : ∀ en po so wires pc sc Cpc Csc junk error,
      Leaf en po so wires pc sc Cpc Csc junk error →
        Capsule aenv dim en po so wires pc sc Cpc Csc junk error)
    (hsource : specTriple source de fuel c dim Cs)
    (hcert : certificateConditions target de fuel c dim env aenv Leaf p src Cp Cs J W ε) :
    approxSpecTriple target de fuel c dim Cp :=
  approxSpecTriple_of_approx_clean_lowering hclauses de fuel c dim Cp Cs J W ε hsource
    (hcert.lowering hleaf)

/-- A source compiler equation, real target denotation, local certificates, and a proved source
row jointly establish the existing compilation obligation. No final error estimate is assumed. -/
theorem compilation_of_certificates (source target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ab mb ma : GExpr) (p : QParamPPMAST) (dim : Nat) (env : VarEnv) (c : Ctx)
    (Leaf : LeafRule dim)
    (hcompile : Circ.toQParamPPMAST src = some p)
    (hcontext : ContextFor dim env aenv c) (hclauses : SameClauses source target)
    (hinputs : programInputsBound env aenv src genv ifuel ab mb ma p)
    (hleaf : ∀ en po so wires pc sc Cpc Csc junk error,
      Leaf en po so wires pc sc Cpc Csc junk error →
        Capsule aenv dim en po so wires pc sc Cpc Csc junk error)
    (hsource : source.pre de fuel c → ∃ Cs : BaseCom dim,
      src.toBaseCom aenv dim env 0 = some Cs ∧ specTriple source de fuel c dim Cs)
    (htarget : target.pre de fuel c → ∃ Cp : BaseCom dim,
      Obligation.ppmDenote genv ifuel aenv dim ab mb ma env p = some Cp)
    (hcert : ∀ Cs Cp : BaseCom dim, target.pre de fuel c →
      src.toBaseCom aenv dim env 0 = some Cs →
      Obligation.ppmDenote genv ifuel aenv dim ab mb ma env p = some Cp →
      ∃ (pc : Circ) (J : Ctx → DensityMat dim → DensityMat dim)
        (W : Ctx → List Nat) (ε : Ctx → ℝ),
        ToCirc.toCircFreshInlined genv ifuel ab mb ma p = some pc ∧
          certificateConditions target de fuel c dim env aenv Leaf pc src Cp Cs J W ε) :
    Circ.toQParamPPMAST src = some p ∧
      approxCompilationAt source target de fuel aenv src genv ifuel ab mb ma p dim env c := by
  refine ⟨hcompile, approxCompilationAt_of_approx_lowering source target de fuel aenv src
    genv ifuel ab mb ma p dim env c hcontext hclauses hinputs hsource htarget ?_⟩
  intro Cs Cp hp hs ht
  obtain ⟨pc, J, W, ε, _, hproof⟩ := hcert Cs Cp hp hs ht
  exact ⟨J, W, ε, hproof.lowering hleaf⟩

#verify_clean FormalRV.QParamSpecPPM.CertifiedObligation.spec_of_certificate
#verify_clean FormalRV.QParamSpecPPM.CertifiedObligation.compilation_of_certificates

end FormalRV.QParamSpecPPM.CertifiedObligation
