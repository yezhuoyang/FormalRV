import FormalRV.Compile.Extraction.MaintenanceQuantum
import FormalRV.Compile.System.Protocol.SystemCheckPhase

/-! Connect independently addressed primitive matrices to the existing maintenance instrument.
Each actual check word must pass both readers. The bridge retains every check and outcome,
including arity failures, and reuses the existing preparation/readout and partial trace.
It does not replace resource admission, physical allocation charts or an idle-insertion policy. -/
namespace FormalRV.Compile.MaintenancePrimitives
open Matrix FormalRV.System.SysProg FormalRV.QParamQEC.Syntax
open SystemSurgery SystemSurgeryQuantum SystemCheckPhase
open FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker
set_option autoImplicit false

def readable (width : Nat) (check : Check) : Bool :=
  (resolveWord width MaintenanceQuantum.layout false check).isSome &&
    (check.word width MaintenanceQuantum.layout false).isSome

/-- This expression uses the independent operand reader and its existing primitive matrices. -/
noncomputable def branch (width : Nat) (check : Check) (ρ : Density width) (b : Bool) :
    Option (Density width) := do
  let atoms ← resolveWord width MaintenanceQuantum.layout false check
  return discardAncilla ((1 ⊗ₖ readout check.basis b) *
    (wordMatrix width atoms * (ρ ⊗ₖ preparation check.basis) *
      (wordMatrix width atoms).conjTranspose) * (1 ⊗ₖ readout check.basis b))

theorem branch_eq (width : Nat) (check : Check) (read : readable width check = true)
    (ρ : Density width) (b : Bool) :
    branch width check ρ b = checkBranch check width MaintenanceQuantum.layout false ρ b := by
  cases actual : resolveWord width MaintenanceQuantum.layout false check with
  | none => simp [readable, actual] at read
  | some atoms =>
    cases recognized : check.word width MaintenanceQuantum.layout false with
    | none => simp [readable, actual, recognized] at read
    | some word =>
      simpa only [branch, actual, Option.bind_some, Nat.add_zero] using
        word_branch width MaintenanceQuantum.layout false check atoms word actual recognized ρ b

/-- The generic monadic fold keeps order and multiplicity. A wrong outcome count stays failure. -/
noncomputable def sequence (width : Nat) (checks : List Check) (outcomes : List Bool)
    (ρ : Density width) : Option (Density width) :=
  if outcomes.length = checks.length then
    (checks.zip outcomes).foldlM (fun state pair ↦ branch width pair.1 state pair.2) ρ
  else none

theorem sequence_eq (width : Nat) (checks : List Check)
    (read : checks.all (readable width) = true) (outcomes : List Bool) (ρ : Density width) :
    sequence width checks outcomes ρ =
      checksBranch width MaintenanceQuantum.layout false checks outcomes ρ := by
  induction checks generalizing outcomes ρ with
  | nil => cases outcomes <;> simp [sequence, checksBranch]
  | cons check checks ih =>
    simp only [List.all_cons, Bool.and_eq_true] at read
    cases outcomes with
    | nil => simp [sequence, checksBranch]
    | cons b outcomes =>
      have step := branch_eq width check read.1 ρ b
      have tail := fun next ↦ ih read.2 outcomes next
      simp only [sequence, List.length_cons, Nat.add_left_inj, List.zip_cons_cons,
        List.foldlM_cons, checksBranch] at *
      rw [step]
      split <;> simp_all
      cases next : checkBranch check width MaintenanceQuantum.layout false ρ b <;> simp_all
      exact tail _

noncomputable def run (width count : Nat) (env : String → Nat) (ops : List SysOp)
    (outcomes : List Bool) (ρ : Density width) : Option (Density width) := do
  let checks ← decodeChecks env count ops
  sequence width checks outcomes ρ

/-- The exact decoded list is shared with the canonical maintenance theorem; no service or
unknown operation is silently filtered here, and no canonical quantum equality is a premise. -/
theorem run_eq (width count : Nat) (env : String → Nat) (ops : List SysOp)
    (checks : List Check) (parsed : decodeChecks env count ops = some checks)
    (read : checks.all (readable width) = true) (outcomes : List Bool) (ρ : Density width) :
    run width count env ops outcomes ρ = MaintenanceQuantum.run width count env ops outcomes ρ := by
  simpa only [run, MaintenanceQuantum.run, parsed, Option.bind_some] using
    sequence_eq width checks read outcomes ρ

/-- Signed and non-CSS source rows inherit the complete codespace-preservation result for
independently addressed primitive words, including every zero-weight syndrome branch. -/
theorem checked_preserves (code : CodeBlock) (width base rounds : Nat)
    (env : String → Nat) (ops : List SysOp)
    (accepted : MaintenanceQuantum.check code width base rounds env ops = true)
    (checks : List Check)
    (parsed : decodeChecks env (rounds * code.stabs.length) ops = some checks)
    (read : checks.all (readable width) = true)
    (outcomes : List Bool) (arity : outcomes.length = rounds * code.stabs.length)
    (ρ : Density width) (inCode : MaintenanceQuantum.InCode code width base ρ) :
    run width (rounds * code.stabs.length) env ops outcomes ρ =
      some (if outcomes.any id then 0 else ρ) := by
  rw [run_eq width _ env ops checks parsed read]
  exact MaintenanceQuantum.checked_preserves code width base rounds env ops
    accepted outcomes arity ρ inCode

#verify_clean branch_eq
#verify_clean sequence_eq
#verify_clean run_eq
#verify_clean checked_preserves
end FormalRV.Compile.MaintenancePrimitives
