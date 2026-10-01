import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# A loop's records read by a later loop, certified through the verified passes

`100_FiveQubitExports.qppm` measures `Z̄` on one [[5,1,3]] block into `c[i]` in a loop of `n`
trips, and a second loop reads `c[j]` back to apply `X̄`.  After the first loop the rules keep
the trips' records as one family binding, `c[x] ↦ band(x)` for `x ∈ [0, n)` (the loop's
export, R1's `lift_exports`), and the read in the second loop resolves by solving `j = x` and
checking `j ∈ [0, n)` against the loop's range.

`certified` states the result at `n = 2` and call budget 1.  Every hypothesis is a kernel
computation except the [[5,1,3]] code block certificate.
-/

namespace FormalRV.CompilerArtifactTests.PassesExportsCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitExports/100_FiveQubitExports.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitExports/100_FiveQubitExports.qec"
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

/-- The parameter point: two trips of each loop. -/
def params : FormalRV.Shor.Program.GateLang.VarEnv := [("n", 2)]

theorem fuel_needed :
    programFuel "LogicData" π code.stabs.length code.k source.1 source.2 params [] = 1 := by
  decide +kernel

theorem operands : operandsB (code.k * 1) (code.k * (1 + 0)) code.k "LogicData" source.1 source.2
    params [] 1 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (1 + 0)) (famPlacement code.n 1))
    (encDeliverB (code.k * (1 + 0)) (code.k * 1) code.k) target.gadgets 1
    (qenv { env := params, aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 0)))) :=
  codeModel code (code.n * (1 + 0)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 0)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 0)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 0 "LogicData"

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`100_FiveQubitExports.qppm`, read back from disk and run against its declared [[5,1,3]] code on
the encoded input at `n = 2`, simulates the source program, the second loop reading the records
the first loop wrote. -/
theorem certified (R : Density (code.k * (1 + 0))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 0)))
          source.1 1 { env := params, aenv := [] } source.2 ⟨R, src⟩ = .ok S ∧
      run M target.gadgets 1 (qenv { env := params, aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := params, aenv := [], base := 0 }) Γ' S T := by
  have h := compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 1 0 (by decide)
    (π := π) (by decide) valid 1 params [] (le_of_eq fuel_needed) operands obligations R src r y
  rwa [show (dataWiring (code.k * 1) (code.k * (1 + 0))).view R = R from dataWiring_full R] at h

#verify_clean certified

end FormalRV.CompilerArtifactTests.PassesExportsCertified
