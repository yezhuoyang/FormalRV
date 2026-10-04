import FormalRV.QParamSpecPPM.Semantics.ApproximateSource
import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation

/-!
# Reusing an already approximate source through the actual compiler

This is the approximate-source counterpart of `CheckedCompilation.Verified.sound`.
The source supplies its already proved approximate specification. Local compiler certificates
supply compilation error; the written target budget covers compilation error plus the source
error multiplied by the explicit resource-map continuity factor. No whole-program channel
comparison or target postcondition is an input.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateSourceCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.CheckedCompilation
open scoped Matrix.Norms.L2Operator

/-- All side conditions are retained under the actual parsed parameter binders. The source
postcondition is kept separate because its error expression may differ from the target's. -/
noncomputable def conditions {dim : Nat} (w : Witness dim) (L : Ctx → ℝ) : Prop :=
  rows w (fun c pre post => match w.sourceSpec.ensures with
    | none => False
    | some sourcePost =>
      PendingCertificate.Certificate dim w.arrays (.closed (.lit 0) w.pending)
        w.env 0 w.source w.target (w.clean c) w.targetModel w.sourceModel
        (w.junk c) (w.error c) ∧
      Junk.CleanOn dim (w.clean c) (inputDensity w.defs w.specFuel c dim pre) ∧
      errorWellFormed w.defs w.specFuel c post ∧
      0 ≤ L c ∧
      (∀ σ τ, ‖w.junk c σ - w.junk c τ‖ ≤ L c * ‖σ - τ‖) ∧
      (∀ σ, assertionHolds w.defs w.specFuel c dim sourcePost σ →
        assertionHolds w.defs w.specFuel c dim sourcePost (w.junk c σ)) ∧
      w.error c + L c * errorValue w.defs w.specFuel c sourcePost ≤
        errorValue w.defs w.specFuel c post)

/-- The source and compiler errors are composed before comparing against the parsed target
budget. The compiled channel estimate is derived by certificate induction. -/
theorem spec_of_certificates {dim : Nat} (w : Witness dim) (L : Ctx → ℝ)
    (hclauses : SameClauses w.sourceSpec w.targetSpec)
    (hsource : approxSpecTriple w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hc : conditions w L) (actual : BaseCom dim)
    (he : ∀ ρ, c_eval actual ρ = c_eval w.targetModel ρ) :
    approxSpecTriple w.targetSpec w.defs w.specFuel w.context dim actual := by
  unfold approxSpecTriple at hsource ⊢
  rw [hclauses.binders, hclauses.assumes] at hsource
  unfold conditions rows at hc
  refine underBinders_mp2 w.defs w.specFuel w.targetSpec.binders w.context _ _ _ ?_
    hsource hc
  intro c hs hc
  cases ha : w.targetSpec.assumes with
  | none => simp only [ha] at hs
  | some pre =>
    cases hps : w.sourceSpec.ensures with
    | none => simp only [ha, hps] at hs
    | some sourcePost =>
      cases hpt : w.targetSpec.ensures with
      | none => simp only [ha, hpt] at hc
      | some post =>
        simp only [ha, hps, hpt] at hs hc ⊢
        obtain ⟨hcert, hclean, hw, hL, hlip, hpost, hb⟩ := hc
        have hk : sourcePost.ket = post.ket := by
          simpa only [hps, hpt, Option.map_some, Option.some.injEq] using hclauses.postKet
        rw [he]
        exact ApproximateSource.assertion_of_source w.defs w.specFuel c dim
          sourcePost post hk _ _ _ (w.junk c) (w.error c) (L c) hs hw
          (hcert.sound _ hclean) hL hlip hpost hb

/-- Successful compilation, actual target denotation, and the approximate target specification
follow from execution pins, local certificates and the already approximate source proof. -/
theorem compiler_correct {dim : Nat} (w : Witness dim) (L : Ctx → ℝ)
    (hpins : CheckedCompilation.meaning w .executionPins)
    (hclauses : SameClauses w.sourceSpec w.targetSpec)
    (hsource : approxSpecTriple w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hc : conditions w L) :
    Circ.toQParamPPMAST w.source = some w.target ∧
      ∃ actual : BaseCom dim,
        FormalRV.QParamPPM.Synthesis.denote w.policy w.rawGadgets w.targetFuel w.arrays dim
          w.ancBase w.recordBase w.measurementAnc w.env w.target = some actual ∧
        approxSpecTriple w.targetSpec w.defs w.specFuel w.context dim actual := by
  obtain ⟨hcomp, hgs, _, hreal⟩ := hpins
  obtain ⟨actual, hd, he⟩ := hreal.denote hgs
  exact ⟨hcomp, actual, hd, spec_of_certificates w L hclauses hsource hc actual he⟩

#verify_clean FormalRV.QParamSpecPPM.ApproximateSourceCompilation.spec_of_certificates
#verify_clean FormalRV.QParamSpecPPM.ApproximateSourceCompilation.compiler_correct

end FormalRV.QParamSpecPPM.ApproximateSourceCompilation
