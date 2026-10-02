import FormalRV.Examples.DJ.CompiledSpec
import FormalRV.Examples.DJ.ProgramCertificate

/-! Closed semantics for the actual complete `DJ.qppm` artifact. Every compilation
premise is discharged by the local gate library and its parametric region composition.
The final theorem takes only numeric layout bounds, and successful interpretation is
part of its conclusion. Missing approximation annotations mean exactly zero error. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.CompiledTheorem
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.Examples.DJ.SourceSemantic

theorem model_spec (de : DefEnv) (F dim n a AB MB M : Nat) (hn : 0<n)
    (hdata : 2*n+1≤AB) (hanc : AB+9*n+3≤MB) (hrec : MB+27*n+9≤M) (hM : M<dim) :
    approxSpecTriple SpecTargets.djProgram de F (context dim n a) dim
      (ProgramModel.command (runEnv n a) [] dim AB MB M) ∧
    ClassicalTransfer.approxFullTriple SpecTargets.djProgram de F (context dim n a) dim
      (ProgramModel.command (runEnv n a) [] dim AB MB M) ∧
    approxSpecOutcomesOf SpecTargets.djProgram none de F (context dim n a) dim
      (ProgramModel.command (runEnv n a) [] dim AB MB M) := by
  obtain ⟨J,hJ⟩ := ProgramCertificate.closed dim n a AB MB M hn hdata hanc hrec hM
  exact ⟨CompiledSpec.quantum_of_capsule de F dim n a M MB (MB+27*n+9) hn _ J hJ,
    CompiledSpec.full_of_capsule de F dim n a M MB (MB+27*n+9) hn _ J hJ,
    CompiledSpec.outcomes_of_capsule de F dim n a M MB (MB+27*n+9) hn _ J hJ⟩

/-- The shipped artifact itself runs and satisfies its complete state and outcome assertions. -/
theorem artifact (de : DefEnv) (F dim n a AB MB M : Nat) (hn : 0<n)
    (hdata : 2*n+1≤AB) (hanc : AB+9*n+3≤MB) (hrec : MB+27*n+9≤M) (hM : M<dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
        (.lit AB) (.lit MB) (.lit M) (runEnv n a) ScopedArtifact.body.file.prog = some actual ∧
      approxSpecTriple SpecTargets.djProgram de F (context dim n a) dim actual ∧
      ClassicalTransfer.approxFullTriple SpecTargets.djProgram de F (context dim n a) dim actual ∧
      approxSpecOutcomesOf SpecTargets.djProgram none de F (context dim n a) dim actual := by
  obtain ⟨J,hJ⟩ := ProgramCertificate.closed dim n a AB MB M hn hdata hanc hrec hM
  obtain ⟨actual,hd,he⟩ := ProgramAllocated.denotes (runEnv n a) [] dim AB MB M
  have ha := hJ.congr (fun ρ => (he ρ).trans (ProgramModel.channel (runEnv n a) [] dim AB MB M ρ))
    (fun ρ => rfl) hJ.source_fresh
  exact ⟨actual,hd,
    CompiledSpec.quantum_of_capsule de F dim n a M MB (MB+27*n+9) hn actual J ha,
    CompiledSpec.full_of_capsule de F dim n a M MB (MB+27*n+9) hn actual J ha,
    CompiledSpec.outcomes_of_capsule de F dim n a M MB (MB+27*n+9) hn actual J ha⟩

/-- Canonical contiguous placement: retained data/records, gadget ancillas, SSA records,
then the reusable parity workspace. The explicit ambient size is `38*n+14`. -/
theorem canonical (de : DefEnv) (F dim n a : Nat) (hn : 0<n) (hfit : 38*n+14≤dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
        (.lit (2*n+1)) (.lit (11*n+4)) (.lit (38*n+13)) (runEnv n a)
        ScopedArtifact.body.file.prog = some actual ∧
      approxSpecTriple SpecTargets.djProgram de F (context dim n a) dim actual ∧
      ClassicalTransfer.approxFullTriple SpecTargets.djProgram de F (context dim n a) dim actual ∧
      approxSpecOutcomesOf SpecTargets.djProgram none de F (context dim n a) dim actual :=
  artifact de F dim n a (2*n+1) (11*n+4) (38*n+13) hn (by omega) (by omega) (by omega) (by omega)

theorem zero_quantum_budget (de : DefEnv) (F dim n a : Nat) :
    errorValue de F (context dim n a) CompiledSpec.outputAssertion = 0 := rfl

theorem zero_probability_budget (de : DefEnv) (F dim n a : Nat) :
    budgetValue de F (context dim n a) none = 0 := rfl

#verify_clean model_spec
#verify_clean artifact
#verify_clean canonical
#verify_clean zero_quantum_budget
#verify_clean zero_probability_budget
end FormalRV.Examples.DJ.CompiledTheorem
