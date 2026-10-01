import FormalRV.Compile.Passes.Certify
import FormalRV.Examples.CompilerExport.PassesCallValidation
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# R1 artifacts laid out from renamed sources, validated and certified

R1 renames source names before lowering (`Qppm_hygiene.normalize`): a gadget formal that
shadows a program parameter and is bound to another value becomes `qecParam⟨k⟩`, and a loop
binder already in scope becomes `qecLoop⟨k⟩`.  The printed program is the layout of the renamed
source.  `Hygiene` ports the renaming, checks that it is invisible to the source semantics, and
`compile_sound_certified_hygienic` states the result for the source as written.

* `nested_valid`: `AutomaticRenaming/nested.qec`, whose gadget loop binder `i` shadows the
  parameter `i` read by the loop's own bounds (`qecLoop0`).
* `certified`: `FiveQubitHygiene/98_FiveQubitHygiene.qec` at `a = 1`, `i = 0`.  The gadget
  `reset(a)` is called as `reset(i)` and `reset(a)`, so its formal is renamed (`qecParam0`); its
  loop binder `i` shadows the parameter `i` (`qecLoop1`).  Every hypothesis is a kernel
  computation except the [[5,1,3]] code block certificate.
-/

namespace FormalRV.CompilerArtifactTests.PassesHygieneCertified

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The part of a source file's header the renaming reads. -/
def sourceHeader (text : String) : Option Hygiene.Header :=
  (ArtifactRead.source text).map fun f ↦
    ⟨f.params, f.progQubits, f.progBits, (f.witnessDecl.getD []).map (·.1)⟩

/-! ### `AutomaticRenaming/nested` -/

artifact_text_def nestedQppm from "FormalRV/Examples/AutomaticRenaming/nested.qppm"
artifact_text_def nestedQec from "FormalRV/Examples/AutomaticRenaming/nested.qec"
artifact_qec_def nestedTarget := ArtifactRead.target nestedQec
passes_source_def nestedSource := sourceProgram nestedQppm

theorem nested_target : ArtifactRead.target nestedQec = some nestedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars nestedQec
  simp only [String.toList_ofList]
  decide +kernel

theorem nested_source : sourceProgram nestedQppm = some nestedSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    nestedQppm
  simp only [String.toList_ofList]
  decide +kernel

def nestedHeader : Hygiene.Header := ⟨["i"], some (.lit 4), some (.lit 4), ["i"]⟩

theorem nested_header : sourceHeader nestedQppm = some nestedHeader := by
  unfold sourceHeader ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    nestedQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem nested_valid :
    (match nestedTarget.codes with
     | [code] => validateHygienic "LogicData" ⟨code.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩
         code.stabs.length code.k nestedHeader nestedSource.1 nestedSource.2
         nestedTarget.gadgets nestedTarget.body
     | _ => false) = true := by
  decide +kernel

/-! ### `98_FiveQubitHygiene`, certified -/

artifact_text_def qppmText from "FormalRV/Examples/FiveQubitHygiene/98_FiveQubitHygiene.qppm"
artifact_text_def qecText from "FormalRV/Examples/FiveQubitHygiene/98_FiveQubitHygiene.qec"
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

def header : Hygiene.Header := ⟨["a", "i"], some (.lit 2), some (.lit 2), []⟩

theorem header_read : sourceHeader qppmText = some header := by
  unfold sourceHeader ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    qppmText
  simp only [String.toList_ofList]
  decide +kernel

abbrev code := CodeInterpretation.fiveQubit

theorem target_code : target.codes = [code] := by decide +kernel

def π : Protocol := ⟨code.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩

theorem valid : validateHygienic "LogicData" π code.stabs.length code.k header source.1 source.2
    target.gadgets target.body = true := by
  decide +kernel

/-- The parameter point. -/
def params : FormalRV.Shor.Program.GateLang.VarEnv := [("a", 1), ("i", 0)]

theorem fuel_needed :
    programFuel "LogicData" π code.stabs.length code.k (hygienic header source.1 source.2).1
      (hygienic header source.1 source.2).2 params [] = 2 := by
  decide +kernel

theorem operands : operandsB (code.k * 2) (code.k * (2 + 0)) code.k "LogicData"
    (hygienic header source.1 source.2).1 (hygienic header source.1 source.2).2 params [] 2 = true := by
  decide +kernel

theorem obligations : qokB (codeLogicalB code (code.n * (2 + 0)) (famPlacement code.n 2))
    (encDeliverB (code.k * (2 + 0)) (code.k * 2) code.k) target.gadgets 2
    (qenv { env := params, aenv := [], base := 0 }) target.body = true := by
  decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (2 + 0)))) :=
  codeModel code (code.n * (2 + 0)) (famPlacement code.n 2)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (2 + 0)).matrix
      (code.k * 2) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 2) (code.k * (2 + 0)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 2 0 "LogicData"

/-- **The compiled artifact implements its source as written.**  R1 laid
`98_FiveQubitHygiene.qec` out from the renamed source (`qecParam0`, `qecLoop1`); read back from
disk and run against its declared [[5,1,3]] code at `a = 1`, `i = 0`, it simulates the original
source program. -/
theorem certified (R : Density (code.k * (2 + 0))) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 2) (code.k * (2 + 0)))
          source.1 2 { env := params, aenv := [] } source.2
          ⟨(dataWiring (code.k * 2) (code.k * (2 + 0))).view R, src⟩ = .ok S ∧
      run M target.gadgets 2 (qenv { env := params, aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := params, aenv := [], base := 0 }) Γ' S T :=
  compile_sound_certified_hygienic GeneralCodeBlockControls.receipt (by decide) 2 0 (by decide)
    (π := π) (by decide) valid 2 params [] (le_of_eq fuel_needed) operands obligations R src r y

#verify_clean certified

end FormalRV.CompilerArtifactTests.PassesHygieneCertified
