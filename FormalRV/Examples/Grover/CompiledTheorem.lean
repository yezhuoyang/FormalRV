import FormalRV.Examples.Grover.CompiledSpec
import FormalRV.Examples.Grover.ProgramCertificate
import FormalRV.Examples.Grover.ProgramModel

/-! Complete parsed Grover state and outcome specifications transferred through the
closed local compiler proof. The original source command is pinned to elaboration. -/
set_option autoImplicit false
namespace FormalRV.Examples.Grover.CompiledTheorem
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.ApproximateOutcomes FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.Examples.Grover.ActualParsedOutcomes
open FormalRV.Examples.Grover.ProgramNumeric (width)

theorem model_spec (F dim n k s anc rec AB MB M : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (hD : rec+2*n≤AB) (hA : AB+3*n+k*width n≤MB)
    (hR : MB+3*(3*n+k*width n)≤M) (hM : M<dim) :
    approxSpecTriple SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim
      (ProgramNumeric.command dim n k s anc rec AB MB M) ∧
    ClassicalTransfer.approxFullTriple SpecTargets.groverProgram grDefs F
      (context dim n k s anc rec) dim (ProgramNumeric.command dim n k s anc rec AB MB M) ∧
    approxSpecOutcomesOf SpecTargets.groverProgram none grDefs F
      (context dim n k s anc rec) dim (ProgramNumeric.command dim n k s anc rec AB MB M) := by
  obtain ⟨Cs,J,hCs,hc⟩ := ProgramCertificate.source_and_closed dim n k s anc rec AB MB M
    hn ha har hD hA hR hM
  exact ⟨CompiledSpec.quantum_of_capsule F dim n k s anc rec M _ _ hf hn ha har hs _ Cs J hCs hc,
    CompiledSpec.full_of_capsule F dim n k s anc rec M _ _ hf hn ha har hs _ Cs J hCs hc,
    CompiledSpec.outcomes_of_capsule F dim n k s anc rec M _ _ hf hn ha har hs _ Cs J hCs hc⟩

/-- The complete parsed target artifact executes and meets both semantic columns. -/
theorem artifact (F dim n k s anc rec AB MB M : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (hD : rec+2*n≤AB) (hA : AB+3*n+k*width n≤MB)
    (hR : MB+3*(3*n+k*width n)≤M) (hM : M<dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
        (.lit AB) (.lit MB) (.lit M) (Spec.groverEnv n k s anc rec)
        ScopedArtifact.body.file.prog=some actual ∧
      approxSpecTriple SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim actual ∧
      ClassicalTransfer.approxFullTriple SpecTargets.groverProgram grDefs F
        (context dim n k s anc rec) dim actual ∧
      approxSpecOutcomesOf SpecTargets.groverProgram none grDefs F
        (context dim n k s anc rec) dim actual := by
  obtain ⟨J,hc⟩ := ProgramCertificate.closed dim n k s anc rec AB MB M hn ha har hD hA hR hM
  obtain ⟨actual,hd,he⟩ := ProgramAllocated.denotes (Spec.groverEnv n k s anc rec) [] dim AB MB M
  have hactual := hc.congr (fun ρ => (he ρ).trans (by
      simpa only [Spec.groverEnv,nexpr_eval] using
        ProgramModel.channel (Spec.groverEnv n k s anc rec) [] dim AB MB M hn ρ))
    (fun _ => rfl) hc.source_fresh
  have hCs := ProgramSource.lowering dim n k s anc rec hn
  exact ⟨actual,hd,
    CompiledSpec.quantum_of_capsule F dim n k s anc rec M _ _ hf hn ha har hs actual _ J hCs hactual,
    CompiledSpec.full_of_capsule F dim n k s anc rec M _ _ hf hn ha har hs actual _ J hCs hactual,
    CompiledSpec.outcomes_of_capsule F dim n k s anc rec M _ _ hf hn ha har hs actual _ J hCs hactual⟩

/-- Canonical layout uses the resource column's declared preparation and record counts. -/
theorem canonical (F dim n k s anc rec : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (hfit : rec+2*n+4*(3*n+k*width n)+1≤dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
        (.lit (rec+2*n)) (.lit (rec+2*n+3*n+k*width n))
        (.lit (rec+2*n+4*(3*n+k*width n))) (Spec.groverEnv n k s anc rec)
        ScopedArtifact.body.file.prog=some actual ∧
      approxSpecTriple SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim actual ∧
      ClassicalTransfer.approxFullTriple SpecTargets.groverProgram grDefs F
        (context dim n k s anc rec) dim actual ∧
      approxSpecOutcomesOf SpecTargets.groverProgram none grDefs F
        (context dim n k s anc rec) dim actual :=
  artifact F dim n k s anc rec _ _ _ hf hn ha har hs (by omega) (by omega) (by omega) (by omega)

#verify_clean artifact
#verify_clean canonical
#verify_clean model_spec
end FormalRV.Examples.Grover.CompiledTheorem

