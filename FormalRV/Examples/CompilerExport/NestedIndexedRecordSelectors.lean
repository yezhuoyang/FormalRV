import FormalRV.Compile.RecursiveRecordSelector
import FormalRV.Compile.SparseReplayCoverage
import FormalRV.Compile.CheckedExecution
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.NestedIndexedRecordFixture

/-! Actual OCaml nested loops with an outer-dependent inner bound and a guarded write.
The summary retains the protocol bands and indexed writes from the exported AST. The symbolic
selector chooses any earlier inner trip of the final outer iteration, without expanding loops. -/
namespace FormalRV.CompilerExportTests.NestedIndexedRecordSelectors

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents iterations read)
open EnvironmentTransport (bind)
open NestedIndexedRecordFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

artifact_text_def freshSource from "compiler/examples/checked_nested_indexed_records.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/NestedIndexedRecordFixture.qec"

theorem source_fresh : some freshSource = NestedIndexedRecordFixture.sourceText := rfl

theorem target_fresh : freshTarget = NestedIndexedRecordFixture.qecText := rfl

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

def key : FormalRV.QEC.Parametric.IdxExpr := .add (.mul (.lit 2) (.var "j")) (.lit 1)

def cRow : SymbolicRecordLookup.Entry := ⟨.c, key, firstProtocol.1.outcomeDecodeBand, true⟩

def mRow : SymbolicRecordLookup.Entry := ⟨.m, .lit 0, second.outcomeDecodeBand, true⟩

def body : Summary := .seq (.leaf (.scalar cRow)) (.optional (.leaf (.scalar mRow)))

def summary : Summary := .range "i" (.lit 0) (.var "n")
  (.range "j" (.lit 0) (.add (.var "i") (.lit 1)) body)

open FormalRV.QEC.Parametric (IdxExpr)

def environment (n k : Nat) : Environment := { vars := [("n", n), ("k", k)] }

def inside (n k i j : Nat) := bind (bind (environment n k) "i" i) "j" j

theorem source_shape : source.progBody.getD .nop =
    .forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.add (.var "i") (.lit 1))
      (.app (.measP [⟨.lit 0, .z, .q⟩] ⟨.add (.mul (.lit 2) (.var "j")) (.lit 1), .c⟩)
        (.cond ⟨.add (.mul (.lit 2) (.var "j")) (.lit 1), .c⟩
          (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .m⟩)))) := rfl

theorem target_shape : target.body =
    .forRange "i" (.lit 0) (.var "n")
      (.forRange "j" (.lit 0) (.add (.var "i") (.lit 1)) inner) := rfl

theorem inner_shape : inner.spine = firstProtocol.1.instructions ++
    [.guard [.bits .cRec firstProtocol.1.outcomeDecodeBand 2] guarded] := by decide +kernel

theorem guarded_shape : guarded.spine = second.instructions := by decide +kernel

def rowWrites (env : Environment) (taken : Bool) : List RecordLedger.Write :=
  SymbolicRecordLookup.writes env mRow taken ++ SymbolicRecordLookup.writes env cRow true

def actual (n k : Nat) (taken : Nat → Nat → Bool) : List RecordLedger.Write :=
  iterations (fun i ↦ iterations (fun j ↦ rowWrites (inside n k i j) (taken i j)) (i + 1)) n

theorem row_represents (env : Environment) (taken : Bool) :
    Represents env body (rowWrites env taken) := by
  apply Represents.seq (.leaf ⟨fun _ _ ↦ true, by simp [RecordFamilies.Known], rfl⟩)
  cases taken with
  | false => exact .skipped
  | true => exact .taken (.leaf ⟨fun _ _ ↦ true, by simp [RecordFamilies.Known], rfl⟩)

theorem all_histories (n k : Nat) (taken : Nat → Nat → Bool) :
    Represents (environment n k) summary (actual n k taken) := by
  apply Represents.range (fun i ↦
    iterations (fun j ↦ rowWrites (inside n k i j) (taken i j)) (i + 1))
  intro i insideOuter
  have count : (bind (environment n k) "i" i).eval (.add (.var "i") (.lit 1)) -
      (bind (environment n k) "i" i).eval (.lit 0) = i + 1 := by
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  simpa only [count, Environment.eval, nexpr_eval, Nat.zero_add]
    using Represents.range
    (env := bind (environment n k) "i" i) (binder := "j") (lo := .lit 0)
    (hi := .add (.var "i") (.lit 1)) (body := body)
    (fun j ↦ rowWrites (inside n k i j) (taken i j))
    (fun j _ ↦ by
      simpa only [Environment.eval, nexpr_eval, Nat.zero_add]
        using row_represents (inside n k i j) (taken i j))

def scope : List SymbolicSelectorRange.Bound := [⟨"k", .lit 0, .var "n"⟩]

def query : IdxExpr := .add (.mul (.lit 2) (.var "k")) (.lit 1)

def selection := (RecursiveRecordSelector.resolve scope .c query [] summary).toOption

theorem accepted : selection.isSome = true := by decide +kernel

def receipt := selection.get accepted

theorem selected : receipt.1.isSome = true := by decide +kernel

def band := receipt.1.get selected

def selector : RecursiveRecordSelector.Read scope .c query [] summary (some band) := by
  unfold band
  rw [Option.some_get selected]
  exact receipt.2

theorem scope_held (n k : Nat) (bound : k < n) :
    SymbolicSelectorRange.Holds (environment n k) scope := by
  intro item member
  obtain rfl := List.mem_singleton.mp member
  simpa [environment, Environment.eval, nexpr_eval] using And.intro (Nat.zero_le k) bound

theorem actual_lookup (n k : Nat) (bound : k < n) (taken : Nat → Nat → Bool)
    (initial : ExecutionSimulation.Records) :
    (RecordLedger.apply (actual n k taken) initial).lookup .c (2 * k + 1) =
      some (band.at (environment n k)) := by
  have found := selector.latest (environment n k) (scope_held n k bound) _
    (all_histories n k taken)
  rw [RecordLedger.lookup]
  simpa [query, environment, Environment.eval, nexpr_eval] using
    congrArg (fun result ↦ result.orElse (fun _ ↦ initial.lookup .c (2 * k + 1))) found

theorem first_inner_trip : band.at (environment 3 0) = (24, 26) := by decide +kernel

theorem middle_inner_trip : band.at (environment 3 1) = (28, 30) := by decide +kernel

theorem last_inner_trip : band.at (environment 3 2) = (32, 34) := by decide +kernel

def checkTarget (file : File) (n : Nat) : Bool :=
  match file.codes with
  | [code] =>
      match GuardedTargetExecution.expand file.gadgets 64 8
          (CheckedExecution.targetContext (environment n 0)) file.body.spine with
      | .error _ => false
      | .ok actual => (SparseReplay.certifyAll code file.mergedDecls [{}]
          (SourceExecution.expand source.gadgets 8
            (CheckedExecution.sourceContext (environment n 0)) (source.progBody.getD .nop))
          actual).isSome
  | _ => false

theorem zero_trips : checkTarget target 0 = true := by decide +kernel

theorem one_trip : checkTarget target 1 = true := by decide +kernel

theorem two_trips : checkTarget target 2 = true := by decide +kernel

theorem uncertain_write_refused :
    (RecursiveRecordSelector.resolve scope .m (.lit 0) [] summary).toOption.isSome = false := by
  decide +kernel

theorem missing_scope_refused :
    (RecursiveRecordSelector.resolve [] .c query [] summary).toOption.isSome = false := by
  decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean source_shape
#verify_clean target_shape
#verify_clean inner_shape
#verify_clean guarded_shape
#verify_clean row_represents
#verify_clean all_histories
#verify_clean accepted
#verify_clean selected
#verify_clean selector
#verify_clean scope_held
#verify_clean actual_lookup
#verify_clean first_inner_trip
#verify_clean middle_inner_trip
#verify_clean last_inner_trip
#verify_clean zero_trips
#verify_clean one_trip
#verify_clean two_trips
#verify_clean uncertain_write_refused
#verify_clean missing_scope_refused

end FormalRV.CompilerExportTests.NestedIndexedRecordSelectors

