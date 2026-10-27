import FormalRV.Compile.Lowering.Records.SymbolicFamilySelector
import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceRecords
import FormalRV.Examples.CompilerExport.LoopRecordOrder
import FormalRV.Examples.CompilerExport.AffineLoopRecords
import FormalRV.Examples.CompilerExport.MultipleWriterRecordsFixture

/-! Multiple-writer selection from actual compiler-review artifacts. Scoped body lowering
generates every writer entry and the iteration pitch. The same-iteration artifact selects its
last body write; the historical crossed artifact selects a later iteration instead. -/
namespace FormalRV.CompilerExportTests.OrderedFamilySelectors

open FormalRV.Compile
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (SourceFile Band)
open TranslationValidation (Environment)

def source (crossed : Bool) : SourceFile :=
  if crossed then LoopRecordOrderSnapshot.source else LoopRecordOrderFixture.source

def loopParts (crossed : Bool) := match (source crossed).progBody with
  | some (.app (.forRange binder lo hi body) (.cond site _)) =>
      (binder, (SourceIndex.lower lo).getD (.lit 0), (SourceIndex.lower hi).getD (.lit 0),
        body, (SourceIndex.lower site.idx).getD (.lit 0))
  | _ => ("", .lit 0, .lit 0, FormalRV.QParamPPM.QParamPPMAST.nop, .lit 0)

def bodyLowering (crossed : Bool) := ScopedSequenceRecords.lower
  { code := LoopRecordOrderFixture.target.codes[0] } 1
  ⟨{}, ScopedRecordContext.empty⟩ (loopParts crossed).2.2.2.1

theorem body_accepted (crossed : Bool) : (bodyLowering crossed).toOption.isSome = true := by
  cases crossed <;> rfl

def bodyReceipt (crossed : Bool) := (bodyLowering crossed).toOption.get (body_accepted crossed)

def family (crossed : Bool) : RecordFamilies.Family :=
  { binder := (loopParts crossed).1
    lower := (loopParts crossed).2.1
    upper := (loopParts crossed).2.2.1
    pitch := ArtifactSurface.foldIndex (bodyReceipt crossed).1.after.position.position.record
    base := .lit 0
    body := (bodyReceipt crossed).1.after.records.exports.filterMap (fun e ↦
      match e.entry with
      | .scalar entry => some { entry with band :=
          ⟨ArtifactSurface.foldIndex entry.band.lo, ArtifactSurface.foldIndex entry.band.hi⟩ }
      | .loop _ => none) }

def query (crossed : Bool) := (loopParts crossed).2.2.2.2

def compiled (crossed : Bool) := SymbolicFamilyOrder.produce [] (family crossed) .c (query crossed)

theorem accepted (crossed : Bool) : (compiled crossed).isSome = true := by
  cases crossed <;> decide +kernel

def receipt (crossed : Bool) := (compiled crossed).get (accepted crossed)

theorem writer_sites : (receipt false).site = 0 ∧ (receipt true).site = 1 := by
  constructor <;> rfl

theorem writer_iterations : (receipt false).writer.chosen = .lit 1 ∧
    (receipt true).writer.chosen = .lit 1 := by constructor <;> rfl

theorem selected_bands (env : Environment) :
    (receipt false).writer.band.at env = (6, 8) ∧
      (receipt true).writer.band.at env = (4, 6) := by constructor <;> rfl

theorem actual_target_band (env : Environment) :
    (receipt false).writer.band.at env =
      ((AffineLoopRecords.selectors LoopRecordOrderFixture.target.body).headD
        ⟨.lit 0, .lit 0⟩).at env := rfl

theorem repaired_target_band (env : Environment) :
    (receipt true).writer.band.at env =
      ((AffineLoopRecords.selectors LoopRecordOrder.corrected.body).headD
        ⟨.lit 0, .lit 0⟩).at env := rfl

theorem historical_wrong_band (env : Environment) :
    (receipt true).writer.band.at env ≠
      ((AffineLoopRecords.selectors LoopRecordOrderSnapshot.target.body).headD
        ⟨.lit 0, .lit 0⟩).at env := by
  change (4, 6) ≠ (2, 4)
  decide +kernel

theorem latest_writer (crossed : Bool) (env : Environment) (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop (family crossed)) actual)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup .c (env.eval (query crossed)) =
      some ((receipt crossed).writer.band.at env) :=
  (receipt crossed).lookup env (by simp [SymbolicSelectorRange.Holds]) actual represented caller

def parametricFamily := { family true with upper := IdxExpr.add (.var "n") (.lit 2) }

def parametric := SymbolicFamilyOrder.produce [] parametricFamily .c (query true)

theorem parametric_accepted : parametric.isSome = true := by decide +kernel

def parametricReceipt := parametric.get parametric_accepted

theorem all_trip_counts (env : Environment) (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop parametricFamily) actual)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup .c 1 = some (4, 6) :=
  parametricReceipt.lookup env (by simp [SymbolicSelectorRange.Holds]) actual represented caller

def mixed (crossed : Bool) : List ScopedRecordOrigins.Export :=
  [⟨.loop (family crossed), 3⟩,
    ⟨.scalar ⟨.c, query crossed, ⟨.lit 30, .lit 32⟩, true⟩, 0⟩]

def resolved (crossed : Bool) :=
  SymbolicFamilySelector.resolve [] .c (query crossed) (mixed crossed)

theorem mixed_accepted (crossed : Bool) : (resolved crossed).toOption.isSome = true := by
  cases crossed <;> decide +kernel

def resolvedReceipt (crossed : Bool) := (resolved crossed).toOption.get (mixed_accepted crossed)

theorem mixed_result (crossed : Bool) :
    (resolvedReceipt crossed).1 = some ((receipt crossed).writer.band, 3) := by
  cases crossed <;> rfl

theorem moved_lookup (crossed : Bool) (env : Environment) (offset : IdxExpr) (above : Nat)
    (records : ExecutionSimulation.Records)
    (tracked : RecordFamilies.Tracks env (ScopedRecordOrigins.erase
      ((mixed crossed).map (ScopedRecordOrigins.move offset above))) records) :
    records.lookup .c (env.eval (query crossed)) =
      some ((ScopedRecordOrigins.movePair offset above
        ((receipt crossed).writer.band, 3)).1.at env) := by
  have read := (resolvedReceipt crossed).2
  rw [mixed_result] at read
  exact read.placed_lookup env (by simp [SymbolicSelectorRange.Holds]) offset above records tracked

theorem guarded_competitor_refused :
    let guarded := { family true with
      body := (family true).body.map (fun e ↦ { e with certain := false }) }
    (SymbolicFamilyOrder.produce [] guarded .c (query true)).isSome = false := by decide +kernel

theorem empty_family_refused :
    (SymbolicFamilyOrder.produce [] { family true with upper := .lit 0 } .c (query true)).isSome =
      false := by decide +kernel

def disjointFamily : RecordFamilies.Family :=
  { family true with body := match (family true).body with
    | first :: rest => { first with index := .add (.var "i") (.lit 4), certain := false } :: rest
    | [] => [] }

theorem disjoint_guarded_row_skipped :
    (SymbolicFamilyOrder.produce [] disjointFamily .c (.lit 1)).isSome = true := by decide +kernel

def actualParts : IdxExpr × FormalRV.QParamPPM.QParamPPMAST × FormalRV.QParamPPM.CReg ×
    IdxExpr × List SymbolicSelectorRange.Bound :=
  match MultipleWriterRecordsFixture.source.progBody with
  | some (.app (.forRange _ _ hi body) (.forRange reader lo rhi (.cond site _))) =>
      ((SourceIndex.lower hi).getD (.lit 0), body, site.reg,
        (SourceIndex.lower site.idx).getD (.lit 0),
        [⟨reader, (SourceIndex.lower lo).getD (.lit 0),
          (SourceIndex.lower rhi).getD (.lit 0)⟩])
  | _ => (.lit 0, FormalRV.QParamPPM.QParamPPMAST.nop, .c, .lit 0, [])

theorem actual_body_generated : actualParts.2.1 = (loopParts false).2.2.2.1 := rfl

def actualFamily := { family false with upper := actualParts.1 }
def actualScope := actualParts.2.2.2.2
def actualIndex := actualParts.2.2.2.1
def actualCompiled := SymbolicFamilyOrder.produce actualScope actualFamily actualParts.2.2.1
  actualIndex

theorem actual_accepted : actualCompiled.isSome = true := by decide +kernel

def actualReceipt := actualCompiled.get actual_accepted

theorem actual_emitted (env : Environment) : actualReceipt.writer.band.at env =
    ((AffineLoopRecords.selectors MultipleWriterRecordsFixture.target.body).headD
      ⟨.lit 0, .lit 0⟩).at env := by
  change (0 + ((env.eval (.var "j") - 0) * 4 + 2),
    0 + ((env.eval (.var "j") - 0) * 4 + 4)) =
      (env.eval (.var "j") * 4 + 2, env.eval (.var "j") * 4 + 4)
  simp

theorem actual_every_iteration (env : Environment)
    (valid : SymbolicSelectorRange.Holds env actualScope)
    (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop actualFamily) actual)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup actualParts.2.2.1 (env.eval actualIndex) =
      some (((AffineLoopRecords.selectors MultipleWriterRecordsFixture.target.body).headD
        ⟨.lit 0, .lit 0⟩).at env) := by
  rw [← actual_emitted env]
  exact actualReceipt.lookup env valid actual represented caller

def actualFiles (n : Fin 4) := ConstructedTraversal.certify MultipleWriterRecordsFixture.source
  MultipleWriterRecordsFixture.target { vars := [("n", n.val)] } 8 128

theorem actual_files_accepted : ∀ n, (actualFiles n).isSome = true := by decide +kernel

#verify_clean body_accepted
#verify_clean accepted
#verify_clean writer_sites
#verify_clean writer_iterations
#verify_clean selected_bands
#verify_clean actual_target_band
#verify_clean repaired_target_band
#verify_clean historical_wrong_band
#verify_clean latest_writer
#verify_clean parametric_accepted
#verify_clean all_trip_counts
#verify_clean mixed_accepted
#verify_clean mixed_result
#verify_clean moved_lookup
#verify_clean guarded_competitor_refused
#verify_clean empty_family_refused
#verify_clean disjoint_guarded_row_skipped
#verify_clean actual_body_generated
#verify_clean actual_accepted
#verify_clean actual_emitted
#verify_clean actual_every_iteration
#verify_clean actual_files_accepted

end FormalRV.CompilerExportTests.OrderedFamilySelectors
