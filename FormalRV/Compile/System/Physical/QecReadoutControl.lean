import FormalRV.Compile.System.Physical.QecFrameControl
import FormalRV.Compile.System.Physical.SystemBlockReadout

/-! Ideal source effects for a declared local code block's logical measurement and explicit
decoder service. Measurements use the signed logical row of the source code, independently
of the target instructions. The local scope is an explicit family at patch zero, depth zero;
other placements require a separate embedding. Decoder readiness and finite resource demand
are obligations of the canonical protocol certificate, not erased by its ideal identity action.
-/
namespace FormalRV.Compile.QecReadoutControl
open FormalRV.QParamQEC.Syntax FormalRV.QParamPPM.Instrument
open FormalRV.QParamSpecSys FormalRV.System.SysProg SystemInstrument

noncomputable def leaf (code : CodeBlock) (family : String)
    (fallback : QecSystemControl.SourceLeaf (AddressedPauliMatrix.Density code.n)) :
    QecSystemControl.SourceLeaf (AddressedPauliMatrix.Density code.n) := fun env instruction ↦
  match instruction with
  | .measLogical factor output =>
    if CodeInterpretation.checkCode code && factor.lfam == family &&
        factor.patch.eval env == 0 && factor.boundDepth == 0 &&
        output.hi.eval env == output.lo.eval env + 1 then
      match CodeInterpretation.selectedLogical code factor.lkind (factor.logical.eval env) with
      | none => fun _ ↦ .error .unsupportedLeaf
      | some word => SystemInstrumentQuantum.measure
          (SignedPauliMatrix.signedMatrix code.n word) .c (output.lo.eval env)
    else fun _ ↦ .error .unsupportedLeaf
  | .decode rounds (some (_, input)) =>
    if 0 < rounds.eval env && input.lo.eval env < input.hi.eval env then pureStep
    else fun _ ↦ .error .unsupportedLeaf
  | _ => fallback env instruction

theorem selected_measurement (code : CodeBlock) (family : String) (fallback)
    (env : Environment) (factor : LFactor) (output : Band)
    (word : FormalRV.Framework.PauliSem.PauliString)
    (valid : CodeInterpretation.checkCode code = true)
    (familyMatches : factor.lfam = family) (patch : factor.patch.eval env = 0)
    (depth : factor.boundDepth = 0) (single : output.hi.eval env = output.lo.eval env + 1)
    (selected : CodeInterpretation.selectedLogical code factor.lkind
      (factor.logical.eval env) = some word) :
    leaf code family fallback env (.measLogical factor output) =
      SystemInstrumentQuantum.measure (SignedPauliMatrix.signedMatrix code.n word)
        .c (output.lo.eval env) := by
  simp only [leaf, valid, familyMatches, patch, depth, single, beq_self_eq_true,
    Bool.and_true, if_true, selected]

#verify_clean selected_measurement
end FormalRV.Compile.QecReadoutControl
