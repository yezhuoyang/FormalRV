import FormalRV.Compile.Passes.EndToEnd.EndToEnd
import FormalRV.Compile.Passes.Certify.Certify
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-!
# An R1 artifact certified through the verified passes

`ArtifactGeneralCode.qppm` measures `Z̄` on one [[5,1,3]] block and, on outcome 1, applies `X̄`.
R1 compiled it to `ArtifactGeneralCode.qec`: a lattice-surgery block and a conditional frame.

`certified` states that this `.qec` file, as it is on disk, implements its source.  It is read by
the kernel-checked reader (`target_read`, `source_read`) and run statement by statement against
the file's own declared code (`target_code`) on the encoded input.  Its branches then have the
mixture of branches related one-to-one to the source program's.  In each pair the physical state
is the encoded logical state, and `c[0]` equals the parity of `c[4,6)`.

The proof composes, for this one input:

* L3 and L4, the Lean selection (`selected`), proved sound once (`Select.soundL`);
* one derivation of the L5 rules (`lays`), proved sound once (`LayoutM.lays_simK`, at the one-family table);
* the conversion check from the rules' output to the printed file (`converts`, sound by
  `Conv.conv_sound`);
* the code's signed stabilizer receipt (`GeneralCodeBlockControls.receipt`) as a one-block
  instance of `Layout.multiBlock`, with no logical-ancilla blocks;
* the printed body's model obligations (`QOK`), decided in the kernel (`qokBody`).

No step trusts the OCaml compiler: its output is only read.
-/

namespace FormalRV.CompilerArtifactTests.PassesGeneralCode

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Select FormalRV.Compile.Passes.QecSemantics
open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (LFactor Band LTarget Prog Stmt CSel CReg)
open FormalRV.Compile.AddressedPauliMatrix (Density interpret quantumCheck)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qppmText from "compiler/test/fixtures/translation/ArtifactGeneralCode.qppm"
artifact_text_def qecText from "compiler/test/fixtures/translation/ArtifactGeneralCode.qec"
artifact_qec_def target := ArtifactRead.target qecText

theorem target_read : ArtifactRead.target qecText = some target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars qecText
  simp only [String.toList_ofList]
  decide +kernel

def body : QParamPPMAST :=
  .app (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩) (.cond ⟨.lit 0, .c⟩ (.frameP [⟨.lit 0, .x, .q⟩]))

theorem source_read :
    (ArtifactRead.source qppmText).map (fun f ↦ (f.progBody, f.gadgets)) =
      some (some body, []) := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars qppmText
  simp only [String.toList_ofList]
  decide +kernel

abbrev code := CodeInterpretation.fiveQubit

theorem target_code : target.codes = [code] := by decide +kernel

def zTarget : LTarget :=
  [⟨"LogicData", .div (.add (.lit 0) (.lit 0)) (.lit 1), .mod (.add (.lit 0) (.lit 0)) (.lit 1),
    .z, 0⟩]
def xTarget : LTarget :=
  [⟨"LogicData", .div (.add (.lit 0) (.lit 0)) (.lit 1), .mod (.add (.lit 0) (.lit 0)) (.lit 1),
    .x, 0⟩]

def vbody : VProg :=
  .seq (.leaf (.measure (zTarget.map .data) ⟨.lit 0, .c⟩))
    (.leaf (.condFrame ⟨.lit 0, .c⟩ (xTarget.map .data)))

def π : Protocol := ⟨3, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩

theorem selected : frontBody "LogicData" 1 π.eligible body = some vbody := by
  decide +kernel

def cur0 : Cursors := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

def qRule : Prog :=
  .seq (surgeryBlock zTarget (cur0.merged π zTarget 0) (.lit π.rounds) (cur0.syndrome (.lit 12))
      (cur0.parent π (.lit 12)))
    (.stmt (.condFrame [.bits .cRec (cur0.selector π) 0] xTarget))

def ΓEnd : LState :=
  { cur := cur0.advance π (.lit 12), recs := [.bound ⟨.lit 0, .c⟩ (cur0.selector π)], ports := []
    blk := 1, mirror := [] }

theorem width_one (t : LTarget) (ht : t.length = 1) (env : Env) :
    env.eval (.lit 12) = π.rounds * ((parentBlocks (env.target t)).length * 4) := by
  match t, ht with
  | [f], _ => rfl

theorem lays :
    Lays "LogicData" π 4 (fun _ ↦ none) (.lit 0) [] ⟨cur0, [], [], 0, []⟩ vbody qRule ΓEnd :=
  .seq (.measure (target := zTarget) (.lit 12) (.lit 12) rfl rfl rfl (width_one zTarget rfl)
    (fun _ ↦ le_refl _) (by simp)) (.condFrame (target := xTarget) rfl rfl rfl rfl)

theorem converts : Conv.conv qRule target.body = true := by decide +kernel

noncomputable abbrev M : Model (Fin (2 ^ (code.n * (1 + 0)))) :=
  codeModel code (code.n * (1 + 0)) (famPlacement code.n 1)
    (encDeliver (BlockRegister.certificate GeneralCodeBlockControls.receipt.block (1 + 0)).matrix
      (code.k * 1) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 1) (code.k * (1 + 0)) code.k :=
  multiBlock GeneralCodeBlockControls.receipt 1 0 "LogicData"

theorem leaves (callOK : VContext → String → List FormalRV.Symbolic.NExpr → FormalRV.Symbolic.NExpr → Prop) :
    LeavesOK (code.k * 1) (code.k * (1 + 0)) code.k callOK { env := [], aenv := [], base := 0 }
      vbody :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The printed body's model obligations: its targets are represented; it makes no call. -/
theorem obligations (qcallOK : Env → String → List FormalRV.Symbolic.NExpr → Prop) :
    QOK M qcallOK (qenv { env := [], aenv := [], base := 0 }) target.body :=
  qokBody_sound (fun t h ↦ codeLogicalB_sound t h) (fun d b h ↦ encDeliverB_sound _ _ _ d b h)
    (qcb := fun _ _ _ ↦ false) (fun _ _ _ h ↦ by cases h) target.body _ (by decide +kernel)

/-- **The compiled artifact implements its source.**  The `.qec` file R1 emitted for
`ArtifactGeneralCode.qppm`, read back from disk, run statement by statement against its own
declared [[5,1,3]] code on the encoded input, simulates the source program. -/
theorem certified (fuel : Nat) (R : Density (code.k * (1 + 0)))
    (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, Instrument.eval (CanonicalPreparation.sourceLeaf (code.k * 1) (code.k * (1 + 0))) []
          fuel { env := [], aenv := [] } body ⟨R, src⟩ = .ok S ∧
      run M target.gadgets fuel (qenv { env := [], aenv := [], base := 0 }) target.body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := [], aenv := [], base := 0 }) ΓEnd S T := by
  have h := compile_sound_conv (codeModel_laws _ _ _ _) E (by decide)
    (fun _ ↦ by simp [codeModel, code, CodeInterpretation.fiveQubit]) (by decide) (by decide) .nil
    (qgs := target.gadgets) (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) (rd := fun _ ↦ [])
    (fun _ _ h ↦ by cases h) fuel body vbody qRule target.body selected (by decide +kernel) (by decide +kernel) cur0 lays
    converts (fun _ h ↦ by cases h) [] [] (leaves _) (obligations _) (Nat.zero_le _) R src r y
  rwa [show (dataWiring (code.k * 1) (code.k * (1 + 0))).view R = R from dataWiring_full R] at h

#verify_clean certified

end FormalRV.CompilerArtifactTests.PassesGeneralCode
