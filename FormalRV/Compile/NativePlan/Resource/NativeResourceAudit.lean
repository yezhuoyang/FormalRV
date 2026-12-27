import FormalRV.Compile.NativePlan.NativePlanArtifact
import FormalRV.Compile.Lowering.Resources.ReservationProducer

/-!
# Resource-only whole-file admission

This module defines resource-only whole-file admission. `certify` builds a `Certificate`: the independent
target interpreter expands retained calls and loops at an explicit parameter environment, and the existing
reservation producer constructs the allocation derivation. Neither source quantum histories nor
caller-supplied local window proofs are inputs. Exhaustion, unsupported syntax, overlap and insufficient
headers are errors. `complete` shows that composed resource proofs discharge the actual checker,
`Certificate.windows` and `Certificate.checked` derive all four bounds and pairwise disjointness, and
`ArtifactCertificate` with `certifyArtifact` pairs the result with source-linked plan admission. Acceptance is
per environment, not universal acceptance of a parameter family. These bounds describe the four QEC address
spaces, not physical service work or time.
-/

namespace FormalRV.Compile.NativeResourceAudit

open FormalRV.QParamQEC.Syntax TranslationValidation
open ReservationTraversal (Bases Ordered Windows)

structure Certificate (source : SourceFile) (target : File) (env : Environment)
    (budget fuel : Nat) where
  header : ValidationTraversal.FileHeader
  headerChecked : ValidationTraversal.validateHeader source target env = .ok header
  physical : FormalRV.QEC.Parametric.IdxExpr
  classical : FormalRV.QEC.Parametric.IdxExpr
  physicalDeclared : target.progAnc = some physical
  classicalDeclared : target.progC = some classical
  tree : GuardedTargetExecution.Action
  expanded : GuardedTargetExecution.expand target.gadgets budget fuel
    { environment := env } target.body.spine = .ok tree
  resources : ReservationProducer.Certificate {} tree
  capacity : Ordered resources.after
    ⟨env.eval physical, env.eval classical, env.eval classical, header.logicalAncillas⟩

def within (a b : Bases) : Bool :=
  a.physical ≤ b.physical && a.record ≤ b.record &&
    a.syndrome ≤ b.syndrome && a.logical ≤ b.logical

theorem within_sound (accepted : within a b = true) : Ordered a b := by
  simpa only [within, Bool.and_eq_true, decide_eq_true_eq, Ordered, and_assoc] using! accepted

theorem within_complete (bounded : Ordered a b) : within a b = true := by
  simpa only [within, Bool.and_eq_true, decide_eq_true_eq, Ordered, and_assoc] using! bounded

def certify (source : SourceFile) (target : File) (env : Environment)
    (budget fuel : Nat) : Except String (Certificate source target env budget fuel) := do
  match hh : ValidationTraversal.validateHeader source target env with
  | .error message => throw message
  | .ok header =>
    match hp : target.progAnc, hc : target.progC with
    | some physical, some classical =>
      match he : GuardedTargetExecution.expand target.gadgets budget fuel
          { environment := env } target.body.spine with
      | .error message => throw message
      | .ok tree =>
        match ReservationProducer.certify {} tree with
        | none => throw "resources: overlapping, reversed or nonmonotone allocation windows"
        | some resources =>
          if room : within resources.after
              ⟨env.eval physical, env.eval classical, env.eval classical,
                header.logicalAncillas⟩ = true then
            return ⟨header, hh, physical, classical, hp, hc, tree, he, resources,
              within_sound room⟩
          else throw "resources: whole-program allocation exceeds a declared register"
    | _, _ => throw "resources: physical or classical program header is absent"

/-- Composed resource proofs discharge the actual checker, including its final capacity test. -/
theorem complete (headerChecked : ValidationTraversal.validateHeader source target env = .ok header)
    (physicalDeclared : target.progAnc = some physical)
    (classicalDeclared : target.progC = some classical)
    (expanded : GuardedTargetExecution.expand target.gadgets budget fuel
      { environment := env } target.body.spine = .ok tree)
    (resources : ReservationTraversal.Derivation {} tree finish)
    (capacity : Ordered finish
      ⟨env.eval physical, env.eval classical, env.eval classical, header.logicalAncillas⟩) :
    (certify source target env budget fuel).isOk = true := by
  obtain ⟨result, produced, bounds⟩ := ReservationProducer.complete resources (Ordered.refl _)
  have room := within_complete (bounds.trans capacity)
  unfold certify
  split <;> simp_all
  all_goals (split <;> simp_all)
  all_goals (split <;> simp_all [Except.isOk, Except.toBool])
  all_goals subst_vars
  all_goals simp_all [Except.pure, Pure.pure]

theorem Certificate.windows (c : Certificate source target env budget fuel) :
    Windows {} c.resources.after
      (DynamicFileScope.collect (GuardedTargetExecution.atoms c.tree)) :=
  c.resources.windows

/-- All four bounds and pairwise disjointness are derived from the constructed traversal. -/
theorem Certificate.checked (c : Certificate source target env budget fuel) :
    let bands := DynamicFileScope.collect (GuardedTargetExecution.atoms c.tree)
    DynamicFileScope.checkBands (env.eval c.physical) bands.physical = true ∧
      DynamicFileScope.checkBands (env.eval c.classical) bands.records = true ∧
      DynamicFileScope.checkBands (env.eval c.classical) bands.syndrome = true ∧
      DynamicFileScope.checkBands c.header.logicalAncillas bands.logical = true := by
  exact ⟨c.windows.physical.checked c.capacity.1,
    c.windows.records.checked c.capacity.2.1,
    c.windows.syndrome.checked c.capacity.2.2.1,
    c.windows.logical.checked c.capacity.2.2.2⟩

def ofAccepted (accepted : (certify source target env budget fuel).isOk = true) :
    Certificate source target env budget fuel :=
  match result : certify source target env budget fuel with
  | .ok certificate => certificate
  | .error _ => False.elim (by simp [result, Except.isOk, Except.toBool] at accepted)

/-- The same file objects carry both source-linked plan admission and constructed resources. -/
structure ArtifactCertificate (sourceText targetText : String) (source : SourceFile)
    (target : File) (plans : List (Option String × NativeLoweringPlan.Plan))
    (env : Environment) (budget fuel : Nat) where
  artifact : NativePlanArtifact.DataCertificate sourceText targetText source target plans
  allocation : Certificate source target env budget fuel

def certifyArtifact
    (artifact : NativePlanArtifact.DataCertificate sourceText targetText source target plans)
    (env : Environment) (budget fuel : Nat) :
    Except String (ArtifactCertificate sourceText targetText source target plans env budget fuel) :=
  (certify source target env budget fuel).map fun allocation ↦ ⟨artifact, allocation⟩

#verify_clean within_sound
#verify_clean within_complete
#verify_clean certify
#verify_clean complete
#verify_clean Certificate.windows
#verify_clean Certificate.checked
#verify_clean ofAccepted
#verify_clean certifyArtifact
end FormalRV.Compile.NativeResourceAudit
