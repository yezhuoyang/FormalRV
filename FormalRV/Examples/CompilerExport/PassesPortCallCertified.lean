import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# Ports across a call, certified through the verified passes

`102_FiveQubitPortCall.qppm` prepares `|T⟩` on the source ancilla port `ancilla[0]`, calls a
gadget `refresh(1)` that prepares `|T⟩` on `ancilla[1]` and measures `X̄` there, and then
reads both ports: `Z̄ ⊗ Z̄` across the data qubit and `ancilla[0]`, prepared before the call,
and `X̄` on `ancilla[1]`, prepared by the callee.  R1 gave each port a fresh `LogicalAncilla`
block of the [[5,1,3]] code: block 0 in the caller, block 1 in the callee's frame.

A call keeps the caller's port bindings: the proof lays the callee's body out over them, frozen
in the caller's environment (`PEntry.freeze`, `lays_addPorts`), so the callee's own simulation
shows that every caller binding survives except where the callee prepares.

`certified` states the result at call budget 2, the program's rank ceiling; `allocated` states
that the printed program allocates soundly within its header's totals.  Every hypothesis is a
kernel computation except the [[5,1,3]] code block certificate.
-/

namespace FormalRV.CompilerArtifactTests.PassesPortCallCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitPortCall/102_FiveQubitPortCall.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitPortCall/102_FiveQubitPortCall.qec"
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

theorem operands : operandsB (code.k * 1) (code.k * (1 + 2)) code.k "LogicData" source.1 source.2
    [] [] 2 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (1 + 2)) (famPlacement code.n 1))
    (encDeliverB (code.k * (1 + 2)) (code.k * 1) code.k) target.gadgets 2
    (qenv { env := [], aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 2)))) :=
  codeModel code (code.n * (1 + 2)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 2)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 2)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 2 "LogicData"

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`102_FiveQubitPortCall.qppm`, read back from disk, run statement by statement against its own
declared [[5,1,3]] code on an encoded input of one data block and two logical-ancilla blocks,
simulates the source program from the view of that input: the port prepared before the call is
read after it, and so is the port the callee prepared. -/
theorem certified (R : Density (code.k * (1 + 2))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 2)))
          source.1 2 { env := [], aenv := [] } source.2
          ⟨(dataWiring (code.k * 1) (code.k * (1 + 2))).view R, src⟩ = .ok S ∧
      run M target.gadgets 2 (qenv { env := [], aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := [], aenv := [], base := 0 }) Γ' S T :=
  compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 1 2 (by decide) (π := π)
    (by decide) valid 2 [] [] (le_of_eq fuel_needed) operands obligations R src r y

#verify_clean certified

/-! ## Allocation -/

/-- The header's totals cover the layout's final cursors, by normal forms. -/
theorem totals : totalsB "LogicData" π code.stabs.length code.k source.1 source.2
    (target.progAnc.getD (.lit 0))
    ((Allocation.logicalBlocks target.progFormals).getD (.lit 0)) = true := by
  decide +kernel

/-- **The compiled artifact allocates soundly.**  At every call budget covering the program's
rank ceiling, the allocation walk of the printed program, the callee's frame included,
succeeds from the empty ledger: the two logical-ancilla blocks are allocated once each, before
their deliveries; every helper, check ancilla and extraction workspace is fresh and sized; and
every band fits the header's totals. -/
theorem allocated (fuel : Nat) (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (hfuel : programFuel "LogicData" π code.stabs.length code.k source.1 source.2 env aenv ≤ fuel) :
    ∃ L, Allocation.allocRun target.gadgets fuel (qenv { env := env, aenv := aenv, base := 0 })
        target.body {} = .ok L ∧
      Allocation.withinTotals ((qenv { env := env, aenv := aenv, base := 0 }).eval
          (target.progAnc.getD (.lit 0)))
        ((qenv { env := env, aenv := aenv, base := 0 }).eval
          ((Allocation.logicalBlocks target.progFormals).getD (.lit 0))) L = true :=
  ledger_sound_program (by decide) valid totals fuel env aenv hfuel

#verify_clean allocated

end FormalRV.CompilerArtifactTests.PassesPortCallCertified
