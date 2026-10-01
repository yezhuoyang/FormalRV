import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# A self-recursive R1 artifact, certified through the verified passes

`99_FiveQubitRecursion.qppm` declares a gadget `walk(r)` that measures `Z̄` on the data qubit,
applies `X̄` on outcome 1 and, at nonzero `r`, calls itself twice at `r - 1`; the program calls
`walk(n)` on one [[5,1,3]] block.  R1 laid the gadget out with its recursive contract: each
level's cost `L`, the solved recurrence `S(r) = (2^(r+1) - 1)·L`, and each self-call reserving
`[r ≠ 0]·S(r - 1)`.

The validator reproduces the contract (`recursiveSummary`: a probe layout for `L`, then the
layout whose self-calls reserve the solved recurrence) and checks the certificate (`recOK`):
two self-calls, each at `r - 1`; `L` the same at both; the finish one level plus both
reservations.  `recOK_sound` makes the finish the solved recurrence at every parameter point,
which is what the calls' simulation needs.

`certified` states the result at `n = 2` and call budget 4, the program's rank ceiling there
(`fuel_needed`).  Every hypothesis is a kernel computation except the [[5,1,3]] code block
certificate.
-/

namespace FormalRV.CompilerArtifactTests.PassesRecursionCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitRecursion/99_FiveQubitRecursion.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitRecursion/99_FiveQubitRecursion.qec"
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

/-- The parameter point: recursion depth 2, seven runs of `walk`. -/
def params : FormalRV.Shor.Program.GateLang.VarEnv := [("n", 2)]

theorem fuel_needed :
    programFuel "LogicData" π code.stabs.length code.k source.1 source.2 params [] = 4 := by
  decide +kernel

theorem operands : operandsB (code.k * 1) (code.k * (1 + 0)) code.k "LogicData" source.1 source.2
    params [] 4 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (1 + 0)) (famPlacement code.n 1))
    (encDeliverB (code.k * (1 + 0)) (code.k * 1) code.k) target.gadgets 4
    (qenv { env := params, aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 0)))) :=
  codeModel code (code.n * (1 + 0)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 0)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 0)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 0 "LogicData"

/-- **The compiled recursive artifact implements its source.**  The `.qec` file R1 emitted for
`99_FiveQubitRecursion.qppm`, read back from disk and run against its declared [[5,1,3]] code
on the encoded input at `n = 2`, simulates the source program through all seven runs of the
recursive gadget. -/
theorem certified (R : Density (code.k * (1 + 0))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 0)))
          source.1 4 { env := params, aenv := [] } source.2 ⟨R, src⟩ = .ok S ∧
      run M target.gadgets 4 (qenv { env := params, aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := params, aenv := [], base := 0 }) Γ' S T := by
  have h := compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 1 0 (by decide)
    (π := π) (by decide) valid 4 params [] (le_of_eq fuel_needed) operands obligations R src r y
  rwa [show (dataWiring (code.k * 1) (code.k * (1 + 0))).view R = R from dataWiring_full R] at h

#verify_clean certified

/-! ## Allocation -/

/-- The header's totals cover the layout's final cursors, by normal forms. -/
theorem totals : totalsB "LogicData" π code.stabs.length code.k source.1 source.2
    (target.progAnc.getD (.lit 0))
    ((Allocation.logicalBlocks target.progFormals).getD (.lit 0)) = true := by
  decide +kernel

/-- **The compiled artifact allocates soundly, at every parameter point.**  For every
parameter point and every call budget covering the program's rank ceiling there, the
allocation walk of the printed program succeeds from the empty ledger: every physical band and
every logical-ancilla block is allocated once; each surgery helper is one qubit and each merge
has one check ancilla per check measurement, both allocated before use; each extraction's
workspace has one qubit per stabilizer measurement; each delivery fills logical-ancilla blocks
allocated just before it; and every band fits the header's totals. -/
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

end FormalRV.CompilerArtifactTests.PassesRecursionCertified
