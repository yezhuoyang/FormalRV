import FormalRV.Examples.Primer.MzCheckedCompilation
import FormalRV.Examples.Primer.MzArtifactChannel

/-!
# Semantic columns of the printed Primer `mz` gadget

This module proves both semantic columns of the actual printed Primer `mz` gadget. The raw compiler
certificate is checked separately; the printed parity measurement is connected through its actual
clean-syndrome circuit (`printed_denote`, `printed_input_channel`). `printed_quantum_spec`,
`printed_outcomes_spec` and `semantic_spec` give the quantum post-condition and the outcome column
between the pre- and post-assertions `pre` and `post`. The only imported semantic assumption is the
source outcome specification, exactly as at the compiler's source-proof boundary.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.MzArtifactCheckedCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.DJTransport
open FormalRV.Examples.Primer.MzCompilerCertificate
open FormalRV.Examples.Primer.MzCheckedCompilation
open Matrix
open scoped Matrix.Norms.L2Operator

def pre : Assertion := { ket := MzPPMSpecSat.mzKet }
def post : Assertion := { ket := .w (.ketConst false (.one .q (.var "q0"))) }

theorem target_binders : checkedTarget.binders = [] := rfl
theorem target_assumes : checkedTarget.assumes = some pre := rfl
theorem target_ensures : checkedTarget.ensures = some post := rfl

/-- The exact address conditions below are read from the printed `requires` clause. -/
theorem declared_resources (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hpre : checkedTarget.pre checkedTarget_defs fuel (specCtx dim Q CB theta phaseNum phaseDen)) :
    Q < dim ∧ CB + 2 ≤ dim ∧ Q + 1 ≤ CB := by
  have h := MzPPMSpecSat.mz_pre_reads checkedTarget_defs fuel dim
    (runEnv Q CB theta phaseNum phaseDen) [] hpre
  simpa [nexpr_eval, runEnv] using h

theorem printed_denote (dim Q CB theta phaseNum phaseDen : Nat) :
    Synthesis.denote Synthesis.truncate [] 8 [] dim (.lit 0) (.lit 0) (.add r (.lit 1))
      (runEnv Q CB theta phaseNum phaseDen) targetBody = some (mzComC dim Q (CB + 1) CB) := by
  change Obligation.ppmDenote [] 8 [] dim (.lit 0) (.lit 0) (.add r (.lit 1))
    (runEnv Q CB theta phaseNum phaseDen) MzPPMSpecSat.mzBodyP = _
  simpa only [r, nexpr_eval, runEnv, List.lookup, beq_self_eq_true, ite_true,
    Bool.false_eq_true, ite_false, Nat.zero_add] using!
    MzPPMSpecSat.mz_lowers [] [] dim (runEnv Q CB theta phaseNum phaseDen)
      (.lit 0) (.lit 0) (.add r (.lit 1))

/-- The source ket itself supplies the clean measurement syndrome; no target-state premise. -/
theorem printed_input_channel (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hCB : CB + 2 ≤ dim) (hQR : Q + 1 ≤ CB) :
    c_eval (mzComC dim Q (CB + 1) CB)
        (QParamSpec.Hoare.PreparedState checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim pre) =
      c_eval (model dim Q CB)
        (QParamSpec.Hoare.PreparedState checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim pre) := by
  apply MzArtifactChannel.printed_channel dim Q (CB + 1) CB
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hh := MzPPMSpecSat.mz_input_clean checkedTarget_defs fuel dim
    (runEnv Q CB theta phaseNum phaseDen) [] (CB + 1) (by omega)
    (by simpa [nexpr_eval, runEnv] using (show CB + 1 ≠ Q by omega))
  exact hh

theorem printed_quantum_spec (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hCB : CB + 2 ≤ dim) (hQR : Q + 1 ≤ CB) :
    approxSpecTriple checkedTarget checkedTarget_defs fuel
      (specCtx dim Q CB theta phaseNum phaseDen) dim (mzComC dim Q (CB + 1) CB) := by
  apply approxSpecTriple_of_source_error preserved_clauses _ _ _ _ _ (model dim Q CB)
    (source_spec _ fuel dim Q CB theta phaseNum phaseDen (by omega) hQR)
  unfold sourceError
  rw [target_binders]
  change errorWellFormed _ _ _ post ∧ _
  refine ⟨?_, ?_⟩
  · simp [post, errorWellFormed, errorArraysBound, errorInputsSupplied, errorValue]
  · change ‖c_eval (mzComC dim Q (CB + 1) CB)
        (QParamSpec.Hoare.PreparedState checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim pre) -
      c_eval (model dim Q CB)
        (QParamSpec.Hoare.PreparedState checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim pre)‖ ≤
      errorValue checkedTarget_defs fuel (specCtx dim Q CB theta phaseNum phaseDen) post *
        ‖QParamSpec.Hoare.PreparedState checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim pre‖
    rw [printed_input_channel dim Q CB theta phaseNum phaseDen fuel hCB hQR]
    simp [post, errorValue]

/-- Reuse the parsed source's cos²/sin² outcome proof after the exact printed-channel pin. -/
theorem printed_outcomes_spec (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hCB : CB + 2 ≤ dim) (hQR : Q + 1 ≤ CB)
    (hsource : specOutcomesOf mzReq checkedTarget_defs fuel
      (specCtx dim Q CB theta phaseNum phaseDen) dim (model dim Q CB)) :
    approxSpecOutcomesOf checkedTarget none checkedTarget_defs fuel
      (specCtx dim Q CB theta phaseNum phaseDen) dim (mzComC dim Q (CB + 1) CB) := by
  apply (approxSpecOutcomesOf_none _ _ _ _ _ _).mpr
  have hs := OutcomeTransfer.source_outcomes preserved_clauses _ _ _ _ _ hsource
  unfold specOutcomesOf at hs ⊢
  rw [target_binders] at hs ⊢
  change (_ → outcomesHolds _ _ _ _ (c_eval _ (QParamSpec.Hoare.PreparedState _ _ _ _ pre)) _) at hs ⊢
  rw [printed_input_channel dim Q CB theta phaseNum phaseDen fuel hCB hQR]
  exact hs

/-- The actual parser output, compiler obligation bundle, target denotation, quantum post and
outcome column in one statement. The source outcome proof is the sole source-spec input. -/
theorem semantic_spec (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hCB : CB + 2 ≤ dim) (hQR : Q + 1 ≤ CB)
    (hsource : specOutcomesOf mzReq checkedTarget_defs fuel
      (specCtx dim Q CB theta phaseNum phaseDen) dim (model dim Q CB)) :
    Verified (witness dim Q CB theta phaseNum phaseDen fuel) CompilationChecks.all ∧
    (compilePPM sourceBody).map railNorm = some targetBody ∧
    ∃ actual : BaseCom dim,
      Synthesis.denote Synthesis.truncate [] 8 [] dim (.lit 0) (.lit 0) (.add r (.lit 1))
        (runEnv Q CB theta phaseNum phaseDen) targetBody = some actual ∧
      approxSpecTriple checkedTarget checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim actual ∧
      approxSpecOutcomesOf checkedTarget none checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim actual :=
  ⟨verified dim Q CB theta phaseNum phaseDen fuel (by omega) hQR,
    artifact_is_compilation, _, printed_denote dim Q CB theta phaseNum phaseDen,
    printed_quantum_spec dim Q CB theta phaseNum phaseDen fuel hCB hQR,
    printed_outcomes_spec dim Q CB theta phaseNum phaseDen fuel hCB hQR hsource⟩

#verify_clean FormalRV.Examples.Primer.MzArtifactCheckedCompilation.printed_input_channel
#verify_clean FormalRV.Examples.Primer.MzArtifactCheckedCompilation.declared_resources
#verify_clean FormalRV.Examples.Primer.MzArtifactCheckedCompilation.semantic_spec

end FormalRV.Examples.Primer.MzArtifactCheckedCompilation
