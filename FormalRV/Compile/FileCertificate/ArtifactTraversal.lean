import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.FileCertificate.ConstructedTraversal

/-!
# Reader-fed source/target and allocation construction

The independent readers feed the same source/target and allocation construction (`certify`,
`Certificate`, `certify_isSome`, `Certificate.windows`); no OCaml-exported tree is supplied. This is
structural correspondence and allocation evidence; the quantum endpoint additionally requires its
existing code, source and layout checks.
-/

namespace FormalRV.Compile.ArtifactTraversal

open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment)
open ReservationTraversal (Bases)

structure Certificate (sourceText targetText : String) (environment : Environment)
    (fuel budget : Nat) (start : Bases) where
  source : SourceFile
  target : File
  sourceRead : ArtifactRead.source sourceText = some source
  targetRead : ArtifactRead.target targetText = some target
  constructed : ConstructedTraversal.Allocated source target environment fuel budget start

def certify (sourceText targetText : String) (environment : Environment)
    (fuel budget : Nat) (start : Bases) :
    Option (Certificate sourceText targetText environment fuel budget start) :=
  match hs : ArtifactRead.source sourceText, ht : ArtifactRead.target targetText with
  | some source, some target => do
      let constructed ← ConstructedTraversal.certifyAllocated source target environment
        fuel budget start
      return ⟨source, target, hs, ht, constructed⟩
  | _, _ => none

/-- Parsing is checked once; acceptance then reduces to the existing tree certificate. -/
theorem certify_isSome (hs : ArtifactRead.source sourceText = some source)
    (ht : ArtifactRead.target targetText = some target) :
    (certify sourceText targetText environment fuel budget start).isSome =
      (ConstructedTraversal.certifyAllocated source target environment
        fuel budget start).isSome := by
  unfold certify
  split
  · rename_i source' target' hs' ht'
    have source_eq : source' = source := Option.some.inj (hs'.symm.trans hs)
    have target_eq : target' = target := Option.some.inj (ht'.symm.trans ht)
    subst source'
    subst target'
    cases ConstructedTraversal.certifyAllocated source target environment fuel budget start <;> rfl
  · simp_all

theorem Certificate.windows
    (result : Certificate sourceText targetText environment fuel budget start) :
    ReservationTraversal.Windows start result.constructed.resources.after
      (DynamicFileScope.collect
        (GuardedTargetExecution.atoms result.constructed.traversal.emitted.tree)) :=
  result.constructed.resources.windows

#verify_clean certify
#verify_clean certify_isSome
#verify_clean Certificate.windows

end FormalRV.Compile.ArtifactTraversal
