import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# An R1 artifact with gadget calls, certified through the verified passes

`95_FiveQubitCall.qppm` declares a gadget `reset(p)` that measures `Z̄` on data qubit `p` into
`c[p]` and, on outcome 1, applies `X̄`; the program calls it on both qubits of two [[5,1,3]]
blocks.  R1 compiled it to `95_FiveQubitCall.qec`: one laid-out gadget with the calling
convention's hidden formals, and two calls whose resource bases R1 advanced by the callee's
footprint.

`certified` states that this `.qec` file, as it is on disk, implements its source: read by the
kernel-checked readers (`target_read`, `source_read`), run statement by statement against its
own declared code (`target_code`) on the encoded input, at call budget 2, its branches have
the mixture of branches related one-to-one to the source program's.

Every hypothesis of `compile_sound_certified` is a kernel computation, except the code block
certificate `GeneralCodeBlockControls.receipt`:

* `valid`: the gadget summary and both bodies are the rules' layout (`validateProgram`);
* `fuel_needed`: the program's rank ceiling, the call budget it needs;
* `operands`: the source operands of the program and of the callee in both call contexts
  address logical wires (`operandsB`);
* `obligations`: the printed body's targets, and the callee's in both call frames, are
  represented by the code model (`qokB`).

No step trusts the OCaml compiler: its output is only read.
-/

namespace FormalRV.CompilerArtifactTests.PassesCallCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitCall/95_FiveQubitCall.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitCall/95_FiveQubitCall.qec"
artifact_qec_def target := ArtifactRead.target qecText
passes_source_def source := sourceProgram qppmText

theorem target_read : ArtifactRead.target qecText = some target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars qecText
  simp only [String.toList_ofList]
  decide +kernel

theorem source_read : sourceProgram qppmText = some source := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    qppmText
  simp only [String.toList_ofList]
  decide +kernel

abbrev code := CodeInterpretation.fiveQubit

theorem target_code : target.codes = [code] := by decide +kernel

def π : Protocol := ⟨code.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩

theorem valid : validateProgram "LogicData" π code.stabs.length code.k source.1 source.2
    target.gadgets target.body = true := by
  decide +kernel

theorem fuel_needed :
    programFuel "LogicData" π code.stabs.length code.k source.1 source.2 [] [] = 2 := by
  decide +kernel

theorem operands : operandsB (code.k * 2) (code.k * (2 + 0)) code.k "LogicData" source.1 source.2
    [] [] 2 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (2 + 0)) (famPlacement code.n 2))
    (encDeliverB (code.k * (2 + 0)) (code.k * 2) code.k) target.gadgets 2
    (qenv { env := [], aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (2 + 0)))) :=
  codeModel code (code.n * (2 + 0)) (famPlacement code.n 2)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (2 + 0)).matrix
      (code.k * 2) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 2) (code.k * (2 + 0)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 2 0 "LogicData"

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`95_FiveQubitCall.qppm`, read back from disk, run statement by statement against its own
declared [[5,1,3]] code on the encoded input of two blocks, simulates the source program,
gadget calls included. -/
theorem certified (R : Density (code.k * (2 + 0))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 2) (code.k * (2 + 0)))
          source.1 2 { env := [], aenv := [] } source.2 ⟨R, src⟩ = .ok S ∧
      run M target.gadgets 2 (qenv { env := [], aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := [], aenv := [], base := 0 }) Γ' S T := by
  have h := compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 2 0 (by decide)
    (π := π) (by decide) valid 2 [] [] (le_of_eq fuel_needed) operands obligations R src r y
  rwa [show (dataWiring (code.k * 2) (code.k * (2 + 0))).view R = R from dataWiring_full R] at h

#verify_clean certified

end FormalRV.CompilerArtifactTests.PassesCallCertified
