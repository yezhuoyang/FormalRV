import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# An R1 artifact with a magic-state preparation, certified through the verified passes

`96_FiveQubitPrep.qppm` prepares `|T⟩` on a source ancilla port, measures `Z̄ ⊗ Z̄` on the data
qubit and the port, then `X̄` on the port.  R1 compiled it to `96_FiveQubitPrep.qec`: the port is
a fresh `LogicalAncilla` block of the [[5,1,3]] code, the `|T⟩` state is delivered there
(`magic`), and both measurements are lattice-surgery blocks, the first across the data block and
the port's block.

`certified` states that this `.qec` file, as it is on disk, implements its source.  The
physical register holds one data block and one logical-ancilla block; the model's delivery is
the encoded preparation (`encDeliver`).  The source starts from the view of the extended input
before any preparation: the data qubit, with the port `|0⟩`.

Every hypothesis of `compile_sound_certified` is a kernel computation, except the code block
certificate `GeneralCodeBlockControls.receipt`:

* `valid`: the body is the rules' layout (`validateProgram`), preparation and port operands
  included;
* `operands`: the source operands and the port fit the register (`operandsB`);
* `obligations`: the printed targets, one of them across the data and logical-ancilla blocks,
  are represented, and the `|T⟩` delivery is provided (`qokB`).

No step trusts the OCaml compiler: its output is only read.
-/

namespace FormalRV.CompilerArtifactTests.PassesPrepCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitPrep/96_FiveQubitPrep.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitPrep/96_FiveQubitPrep.qec"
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
    programFuel "LogicData" π code.stabs.length code.k source.1 source.2 [] [] = 1 := by
  decide +kernel

theorem operands : operandsB (code.k * 1) (code.k * (1 + 1)) code.k "LogicData" source.1 source.2
    [] [] 1 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (1 + 1)) (famPlacement code.n 1))
    (encDeliverB (code.k * (1 + 1)) (code.k * 1) code.k) target.gadgets 1
    (qenv { env := [], aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 1)))) :=
  codeModel code (code.n * (1 + 1)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 1)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 1)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 1 "LogicData"

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`96_FiveQubitPrep.qppm`, read back from disk, run statement by statement against its own declared
[[5,1,3]] code on an encoded input of one data block and one logical-ancilla block, simulates the
source program from the view of that input, preparation included. -/
theorem certified (R : Density (code.k * (1 + 1))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 1)))
          source.1 1 { env := [], aenv := [] } source.2
          ⟨(dataWiring (code.k * 1) (code.k * (1 + 1))).view R, src⟩ = .ok S ∧
      run M target.gadgets 1 (qenv { env := [], aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := [], aenv := [], base := 0 }) Γ' S T :=
  compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 1 1 (by decide) (π := π)
    (by decide) valid 1 [] [] (le_of_eq fuel_needed) operands obligations R src r y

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

end FormalRV.CompilerArtifactTests.PassesPrepCertified
