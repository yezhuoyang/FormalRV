import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# A record read across a call, through the source record register, certified

`103_FiveQubitSourceRegister.qppm` measures `Z̄` on the data qubit into `c[0]` and calls a gadget
`apply(0)` that applies `X̄` when `c[r]` is set.  The gadget is lowered once, on its own, and no
statement of its unit writes `c[r]`, so R1 reads it from the source record register: the gadget
prints `frame on source c[r] …`, and the caller stores its measurement's outcome with
`source c[0] <- c[4,6)`.  Nothing is passed to the gadget beyond its own formal, and no call is
inlined.

The target's source record register starts as the source program's input records, and every
write of `c` stores (`π.mirror = [c]`).  `certified` states the result at call budget 2, the
program's rank ceiling; `allocated` states that the printed program allocates soundly within its
header's totals.  Every hypothesis is a kernel computation except the [[5,1,3]] code block
certificate.
-/

namespace FormalRV.CompilerArtifactTests.PassesSourceRegisterCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitSourceRegister/103_FiveQubitSourceRegister.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitSourceRegister/103_FiveQubitSourceRegister.qec"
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

/-- The printed file keeps `c` in the source record register. -/
theorem kept : keptRegs target.gadgets target.body = [.c] := by decide +kernel

def π : Protocol := ⟨code.d, fun n ↦ "merged" ++ toString n, [.c], fun _ ↦ none, fun _ ↦ false, true⟩

theorem valid : validateProgram "LogicData" π code.stabs.length code.k source.1 source.2
    target.gadgets target.body = true := by
  decide +kernel

theorem fuel_needed :
    programFuel "LogicData" π code.stabs.length code.k source.1 source.2 [] [] = 2 := by
  decide +kernel

theorem operands : operandsB (code.k * 1) (code.k * (1 + 0)) code.k "LogicData" source.1 source.2
    [] [] 2 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (1 + 0)) (famPlacement code.n 1))
    (encDeliverB (code.k * (1 + 0)) (code.k * 1) code.k) target.gadgets 2
    (qenv { env := [], aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 0)))) :=
  codeModel code (code.n * (1 + 0)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 0)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 0)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 0 "LogicData"

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`103_FiveQubitSourceRegister.qppm`, read back from disk, run statement by statement against its
own declared [[5,1,3]] code on the encoded input, with its source record register holding the
source's input records, simulates the source program: the gadget's correction reads the outcome
its caller measured. -/
theorem certified (R : Density (code.k * (1 + 0))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 0)))
          source.1 2 { env := [], aenv := [] } source.2 ⟨R, src⟩ = .ok S ∧
      run M target.gadgets 2 (qenv { env := [], aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := [], aenv := [], base := 0 }) Γ' S T := by
  have h := compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 1 0 (by decide)
    (π := π) (by decide) valid 2 [] [] (le_of_eq fuel_needed) operands obligations R src r y
  rwa [show (dataWiring (code.k * 1) (code.k * (1 + 0))).view R = R from dataWiring_full R] at h

#verify_clean certified

/-! ## Allocation -/

/-- The header's totals cover the layout's final cursors, by normal forms. -/
theorem totals : totalsB "LogicData" π code.stabs.length code.k source.1 source.2
    (target.progAnc.getD (.lit 0))
    ((Allocation.logicalBlocks target.progFormals).getD (.lit 0)) = true := by
  decide +kernel

/-- **The compiled artifact allocates soundly**: the store allocates nothing, and every helper,
check ancilla and extraction workspace is fresh, sized and within the header's totals. -/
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

end FormalRV.CompilerArtifactTests.PassesSourceRegisterCertified
