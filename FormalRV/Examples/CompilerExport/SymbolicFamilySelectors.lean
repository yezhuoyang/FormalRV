import FormalRV.Compile.Lowering.Records.SymbolicFamilySelector
import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceRecords
import FormalRV.Examples.CompilerExport.AffineLoopRecords

/-! Generated symbolic selection for the actual strided producer/consumer example. The proof
uses its exported source indices and bounds and compares the generated band with the actual
OCaml target for every environment. Negative controls preserve newest-writer barriers. -/
namespace FormalRV.CompilerExportTests.SymbolicFamilySelectors

open FormalRV.Compile
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open SymbolicFamilySelector

def sourceBounds : String × IdxExpr × IdxExpr × String × IdxExpr × IdxExpr :=
  match AffineLoopRecordsFixture.source.progBody with
  | some (.app (.forRange writer lo hi _) (.app (.forRange reader rlo rhi _) _)) =>
      (writer, (SourceIndex.lower lo).getD (.lit 0), (SourceIndex.lower hi).getD (.lit 0),
        reader, (SourceIndex.lower rlo).getD (.lit 0), (SourceIndex.lower rhi).getD (.lit 0))
  | _ => ("", .lit 0, .lit 0, "", .lit 0, .lit 0)

def family : RecordFamilies.Family :=
  ⟨sourceBounds.1, sourceBounds.2.1, sourceBounds.2.2.1, .lit 2, .lit 0,
    [⟨.c, AffineLoopRecords.producer, ⟨.lit 0, .lit 2⟩, true⟩]⟩

def scope : List SymbolicSelectorRange.Bound :=
  [⟨sourceBounds.2.2.2.1, sourceBounds.2.2.2.2.1, sourceBounds.2.2.2.2.2⟩]

def producerBody := match AffineLoopRecordsFixture.source.progBody with
  | some (.app (.forRange _ _ _ body) _) => body
  | _ => FormalRV.QParamPPM.QParamPPMAST.nop

def bodyLowering := ScopedSequenceRecords.lower
  { code := AffineLoopRecordsFixture.target.codes[0] } 1
  ⟨{}, ScopedRecordContext.empty⟩ producerBody

theorem body_accepted : bodyLowering.toOption.isSome = true := rfl

def bodyReceipt := bodyLowering.toOption.get body_accepted

def generatedEntries := bodyReceipt.1.after.records.exports.filterMap (fun e ↦
  match e.entry with
  | .scalar entry => some { entry with band :=
      ⟨ArtifactSurface.foldIndex entry.band.lo, ArtifactSurface.foldIndex entry.band.hi⟩ }
  | .loop _ => none)

theorem generated_body : generatedEntries = family.body ∧
    ArtifactSurface.foldIndex bodyReceipt.1.after.position.position.record = family.pitch := by
  constructor <;> rfl

def compiled := produce scope family .c AffineLoopRecords.consumer

theorem accepted : compiled.isSome = true := by decide +kernel

def receipt := compiled.get accepted

theorem chosen_reader : receipt.chosen = .var "j" := rfl

theorem actual_band (env : Environment) :
    receipt.band.at env = AffineLoopRecords.emittedSelector.at env := by
  change (0 + ((env.eval (.var "j") - 1) * 2 + 0),
    0 + ((env.eval (.var "j") - 1) * 2 + 2)) =
      ((env.eval (.var "j") - 1) * 2, (env.eval (.var "j") - 1) * 2 + 2)
  simp

theorem actual_lookup (env : Environment) (valid : SymbolicSelectorRange.Holds env scope)
    (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env (.loop family) actual)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply actual caller).lookup .c (env.eval AffineLoopRecords.consumer) =
      some (AffineLoopRecords.emittedSelector.at env) := by
  rw [← actual_band env]
  exact receipt.lookup env valid actual represented caller

def environment (n j : Nat) : Environment := { vars := [("j", j + 1), ("n", n)] }

theorem every_iteration (n j : Nat) (inside : j < n) :
    SymbolicSelectorRange.Holds (environment n j) scope := by
  intro b member
  obtain rfl := List.mem_singleton.mp member
  change 1 ≤ j + 1 ∧ j + 1 < n + 1
  omega

theorem empty_reader (env : Environment) (empty : env.eval (.var "n") = 0) :
    ¬ SymbolicSelectorRange.Holds env scope := by
  intro valid
  have bound := valid ⟨"j", .lit 1, .add (.var "n") (.lit 1)⟩ (List.mem_cons_self)
  change 1 ≤ env.eval (.var "j") ∧ env.eval (.var "j") < env.eval (.var "n") + 1 at bound
  omega

def older : ScopedRecordOrigins.Export :=
  ⟨.scalar ⟨.c, AffineLoopRecords.consumer, ⟨.lit 40, .lit 42⟩, true⟩, 0⟩

def mixed : List ScopedRecordOrigins.Export :=
  [⟨.scalar ⟨.m, .lit 0, ⟨.lit 90, .lit 92⟩, true⟩, 0⟩, ⟨.loop family, 3⟩, older]

def resolved := resolve scope .c AffineLoopRecords.consumer mixed

theorem mixed_accepted : resolved.toOption.isSome = true := by decide +kernel

def resolvedReceipt := resolved.toOption.get mixed_accepted

theorem mixed_result : resolvedReceipt.1 = some (receipt.band, 3) := rfl

theorem mixed_lookup (env : Environment) (valid : SymbolicSelectorRange.Holds env scope)
    (records : ExecutionSimulation.Records)
    (tracked : RecordFamilies.Tracks env (ScopedRecordOrigins.erase mixed) records) :
    records.lookup .c (env.eval AffineLoopRecords.consumer) =
      some (AffineLoopRecords.emittedSelector.at env) := by
  rw [← actual_band env]
  exact resolvedReceipt.2.lookup env valid records tracked

theorem moved_lookup (env : Environment) (valid : SymbolicSelectorRange.Holds env scope)
    (offset : IdxExpr) (above : Nat) (records : ExecutionSimulation.Records)
    (tracked : RecordFamilies.Tracks env
      (ScopedRecordOrigins.erase (mixed.map (ScopedRecordOrigins.move offset above))) records) :
    records.lookup .c (env.eval AffineLoopRecords.consumer) =
      some ((ScopedRecordOrigins.movePair offset above (receipt.band, 3)).1.at env) :=
  resolvedReceipt.2.placed_lookup env valid offset above records tracked

theorem guarded_newer_refused :
    let newer : ScopedRecordOrigins.Export :=
      ⟨.scalar ⟨.c, AffineLoopRecords.consumer, ⟨.lit 50, .lit 52⟩, false⟩, 3⟩
    (resolve scope .c AffineLoopRecords.consumer (newer :: mixed)).toOption.isSome = false := by
  decide +kernel

theorem guarded_family_refused :
    (produce scope { family with body := family.body.map (fun e ↦ { e with certain := false }) }
      .c AffineLoopRecords.consumer).isSome = false := by decide +kernel

theorem wider_reader_refused :
    (produce [⟨"j", .lit 1, .add (.var "n") (.lit 2)⟩] family .c
      AffineLoopRecords.consumer).isSome = false := by decide +kernel

theorem wrong_parity_refused :
    (produce scope family .c (.add (.mul (.lit 2) (.var "j")) (.lit 2))).isSome = false := by
  decide +kernel

theorem overlapping_rows_refused :
    (produce scope { family with body := family.body ++ family.body } .c
      AffineLoopRecords.consumer).isSome = false := by decide +kernel

def emptyFamily : RecordFamilies.Family :=
  { family with
    lower := .var "n"
    upper := .var "n"
    body := [⟨.c, .mul (.var "i") (.var "i"), ⟨.lit 0, .lit 2⟩, false⟩] }

theorem empty_family_falls_through :
    (resolve scope .c AffineLoopRecords.consumer [⟨.loop emptyFamily, 3⟩, older]).toOption.map
      Sigma.fst = some (some (⟨.lit 40, .lit 42⟩, 0)) := by decide +kernel

theorem unknown_newer_family_refused :
    (resolve scope .c AffineLoopRecords.consumer
      [⟨.loop { emptyFamily with upper := .var "unknown" }, 3⟩, older]).toOption.isSome =
        false := by decide +kernel

#verify_clean accepted
#verify_clean body_accepted
#verify_clean generated_body
#verify_clean chosen_reader
#verify_clean actual_band
#verify_clean actual_lookup
#verify_clean every_iteration
#verify_clean empty_reader
#verify_clean mixed_accepted
#verify_clean mixed_result
#verify_clean mixed_lookup
#verify_clean moved_lookup
#verify_clean guarded_newer_refused
#verify_clean guarded_family_refused
#verify_clean wider_reader_refused
#verify_clean wrong_parity_refused
#verify_clean overlapping_rows_refused
#verify_clean empty_family_falls_through
#verify_clean unknown_newer_family_refused

end FormalRV.CompilerExportTests.SymbolicFamilySelectors
