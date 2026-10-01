import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# An R1 artifact with Pauli rotations, certified through the verified passes

`97_FiveQubitRotation.qppm` prepares `|T⟩` on a port and measures `Z̄ ⊗ Z̄` across it and the
data qubit, then calls `burst(n, e)`.  The gadget loops over `i < n`; each trip prepares `|CCZ⟩`
on three ports, measures `Z̄ ⊗ Z̄` across the data qubit and the third port, and rotates the data
qubit by `π/2^e` about `Z̄` with a reservation of `i + 2` ancillas and `i + 3` records.  The
program ends with a rotation about `X̄`.  R1 compiled it to `97_FiveQubitRotation.qec`: every
preparation takes fresh `LogicalAncilla` blocks (SSA), and each rotation is a `ppmrot` statement.

The trip width grows with the binder, so R1 pads every trip to the widest one: the pitch is
the width bounded over `i < trips` (`LayoutPitch`), and the loop rule only needs each trip to
fit within it.

`certified` states that this `.qec` file, as it is on disk, implements its source at `n = 2`,
`e = 3` on one data block and seven logical-ancilla blocks.  Every hypothesis of
`compile_sound_certified` is a kernel computation, except the code block certificate
`GeneralCodeBlockControls.receipt`:

* `valid`: the gadget summary and both bodies are the rules' layout (`validateProgram`);
* `operands`: the source operands and ports fit the register (`operandsB`);
* `obligations`: the printed targets, the rotation axes among them, are represented, and the
  `|T⟩` and `|CCZ⟩` deliveries are provided (`qokB`).

No step trusts the OCaml compiler: its output is only read.
-/

namespace FormalRV.CompilerArtifactTests.PassesRotationCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitRotation/97_FiveQubitRotation.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitRotation/97_FiveQubitRotation.qec"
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

/-- The parameter point: two trips, rotations by `π/2^3`. -/
def params : FormalRV.Shor.Program.GateLang.VarEnv := [("n", 2), ("e", 3)]

theorem fuel_needed :
    programFuel "LogicData" π code.stabs.length code.k source.1 source.2 params [] = 2 := by
  decide +kernel

theorem operands : operandsB (code.k * 1) (code.k * (1 + 7)) code.k "LogicData" source.1 source.2
    params [] 2 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (1 + 7)) (famPlacement code.n 1))
    (encDeliverB (code.k * (1 + 7)) (code.k * 1) code.k) target.gadgets 2
    (qenv { env := params, aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 7)))) :=
  codeModel code (code.n * (1 + 7)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 7)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 7)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 7 "LogicData"

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`97_FiveQubitRotation.qppm`, read back from disk, run statement by statement against its own
declared [[5,1,3]] code at `n = 2`, `e = 3`, on an encoded input of one data block and seven
logical-ancilla blocks, simulates the source program from the view of that input: the call,
the loop with its padded pitch, the preparations and the rotations included. -/
theorem certified (R : Density (code.k * (1 + 7))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 7)))
          source.1 2 { env := params, aenv := [] } source.2
          ⟨(dataWiring (code.k * 1) (code.k * (1 + 7))).view R, src⟩ = .ok S ∧
      run M target.gadgets 2 (qenv { env := params, aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := params, aenv := [], base := 0 }) Γ' S T :=
  compile_sound_certified GeneralCodeBlockControls.receipt (by decide) 1 7 (by decide) (π := π)
    (by decide) valid 2 params [] (le_of_eq fuel_needed) operands obligations R src r y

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

end FormalRV.CompilerArtifactTests.PassesRotationCertified
