import FormalRV.Compile.RecursiveRecordHistory
import FormalRV.Compile.SparseReplayCoverage
import FormalRV.Compile.CheckedExecution
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.NestedRecordSummaryFixture

/-! Actual OCaml nested loops with an outer-dependent inner bound and a guarded write.
The summary retains the full protocol output bands from the exported AST. Universal record
history/lookup theorems are separate from the finite independent whole-program replay checks. -/
namespace FormalRV.CompilerExportTests.NestedRecordSummaries

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents iterations read)
open EnvironmentTransport (bind)
open NestedRecordSummaryFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

artifact_text_def freshSource from "compiler/examples/checked_nested_records.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/NestedRecordSummaryFixture.qec"

theorem source_fresh : some freshSource = NestedRecordSummaryFixture.sourceText := rfl

theorem target_fresh : freshTarget = NestedRecordSummaryFixture.qecText := rfl

theorem source_associated : ArtifactSurface.checkSource freshSource source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta freshSource
  simp only [String.toList_ofList]
  rfl

theorem target_associated : ArtifactSurface.checkTarget freshTarget target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta freshTarget
  simp only [String.toList_ofList]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate,
    String.toList_append, target]
  all_goals rfl

def inner : Prog := match target.body with
  | .forRange _ _ _ (.forRange _ _ _ body) => body
  | _ => .skip

def firstProtocol := (TranslationValidation.readPrefix inner.spine).get (by decide +kernel)

def guarded : Prog := match firstProtocol.2 with
  | [.guard _ body] => body
  | _ => .skip

def second := (TranslationValidation.read guarded).get (by decide +kernel)

def cRow : SymbolicRecordLookup.Entry := ⟨.c, .lit 0, firstProtocol.1.outcomeDecodeBand, true⟩

def mRow : SymbolicRecordLookup.Entry := ⟨.m, .lit 0, second.outcomeDecodeBand, true⟩

def body : Summary := .seq (.leaf (.scalar cRow)) (.optional (.leaf (.scalar mRow)))

def summary : Summary := .range "i" (.lit 0) (.var "n")
  (.range "j" (.lit 0) (.add (.var "i") (.lit 1)) body)

def environment (n : Nat) : Environment := { vars := [("n", n)] }

def inside (n i j : Nat) := bind (bind (environment n) "i" i) "j" j

theorem source_shape : source.progBody.getD .nop =
    .forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.add (.var "i") (.lit 1))
      (.app (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩)
        (.cond ⟨.lit 0, .c⟩ (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .m⟩)))) := rfl

theorem target_shape : target.body =
    .forRange "i" (.lit 0) (.var "n")
      (.forRange "j" (.lit 0) (.add (.var "i") (.lit 1)) inner) := rfl

theorem inner_shape : inner.spine = firstProtocol.1.instructions ++
    [.guard [.bits .cRec firstProtocol.1.outcomeDecodeBand 2] guarded] := by decide +kernel

theorem guarded_shape : guarded.spine = second.instructions := by decide +kernel

def rowWrites (env : Environment) (taken : Bool) : List RecordLedger.Write :=
  SymbolicRecordLookup.writes env mRow taken ++ SymbolicRecordLookup.writes env cRow true

def actual (n : Nat) (taken : Nat → Nat → Bool) : List RecordLedger.Write :=
  iterations (fun i ↦ iterations (fun j ↦ rowWrites (inside n i j) (taken i j)) (i + 1)) n

theorem row_represents (env : Environment) (taken : Bool) :
    Represents env body (rowWrites env taken) := by
  apply Represents.seq (.leaf ⟨fun _ _ ↦ true, by simp [RecordFamilies.Known], rfl⟩)
  cases taken with
  | false => exact .skipped
  | true => exact .taken (.leaf ⟨fun _ _ ↦ true, by simp [RecordFamilies.Known], rfl⟩)

theorem all_histories (n : Nat) (taken : Nat → Nat → Bool) :
    Represents (environment n) summary (actual n taken) := by
  apply Represents.range (fun i ↦
    iterations (fun j ↦ rowWrites (inside n i j) (taken i j)) (i + 1))
  intro i insideOuter
  have count : (bind (environment n) "i" i).eval (.add (.var "i") (.lit 1)) -
      (bind (environment n) "i" i).eval (.lit 0) = i + 1 := by
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  simpa only [count, Environment.eval, nexpr_eval, Nat.zero_add]
    using Represents.range
    (env := bind (environment n) "i" i) (binder := "j") (lo := .lit 0)
    (hi := .add (.var "i") (.lit 1)) (body := body)
    (fun j ↦ rowWrites (inside n i j) (taken i j))
    (fun j _ ↦ by
      simpa only [Environment.eval, nexpr_eval, Nat.zero_add]
        using row_represents (inside n i j) (taken i j))

theorem final_read (n : Nat) : read (environment (n + 1)) .c 0 summary =
    .ok (some (cRow.band.at (inside (n + 1) n n))) := by
  apply RecursiveRecordSummary.read_range_last (n := n) rfl
  apply RecursiveRecordSummary.read_range_last (n := n)
  · simp [environment, EnvironmentTransport.bind, Environment.eval,
      nexpr_eval]
  · simp [body, RecursiveRecordSummary.read, RecursiveRecordSummary.readLeaf,
      RecursiveRecordSummary.first, cRow, mRow, inside, Environment.eval,
      nexpr_eval]

theorem actual_lookup (n : Nat) (taken : Nat → Nat → Bool) (initial : ExecutionSimulation.Records) :
    (RecordLedger.apply (actual (n + 1) taken) initial).lookup .c 0 =
      some (cRow.band.at (inside (n + 1) n n)) := by
  rw [RecordLedger.lookup, RecursiveRecordSummary.read_sound (all_histories (n + 1) taken)
    (final_read n)]
  rfl

def checkTarget (file : File) (n : Nat) : Bool :=
  match file.codes with
  | [code] =>
      match GuardedTargetExecution.expand file.gadgets 64 8
          (CheckedExecution.targetContext (environment n)) file.body.spine with
      | .error _ => false
      | .ok actual => (SparseReplay.certifyAll code file.mergedDecls [{}]
          (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext (environment n))
            (source.progBody.getD .nop)) actual).isSome
  | _ => false

def check (n : Nat) := checkTarget target n

theorem zero_trips : check 0 = true := by decide +kernel

theorem one_trip : check 1 = true := by decide +kernel

theorem two_trips : check 2 = true := by decide +kernel

theorem optional_read_refused : read (environment 2) .m 0 summary = .error () := by decide +kernel

def withoutPlus : Prog → Prog
  | .stmt (.prepPlus _) => .skip
  | .seq a b => .seq (withoutPlus a) (withoutPlus b)
  | .guard selectors body => .guard selectors (withoutPlus body)
  | .forRange name lo hi body => .forRange name lo hi (withoutPlus body)
  | other => other

theorem missing_plus_refused :
    checkTarget { target with body := withoutPlus target.body } 2 = false := by decide +kernel

theorem wrong_merged_type_refused :
    checkTarget { target with mergedDecls := [("merged1", "Surface", 2)] } 2 = false := by
  decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean missing_plus_refused
#verify_clean wrong_merged_type_refused

#verify_clean source_shape
#verify_clean target_shape
#verify_clean inner_shape
#verify_clean guarded_shape
#verify_clean row_represents
#verify_clean all_histories
#verify_clean final_read
#verify_clean actual_lookup
#verify_clean zero_trips
#verify_clean one_trip
#verify_clean two_trips
#verify_clean optional_read_refused

end FormalRV.CompilerExportTests.NestedRecordSummaries
