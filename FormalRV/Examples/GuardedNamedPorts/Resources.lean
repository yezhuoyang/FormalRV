import FormalRV.Examples.GuardedNamedPorts.Interface

/-! A small exhaustive resource certificate used as an audit of the general interface rules.
The two runtime guards are independent. Only these eight finite machine/path instances are
computed; this is not the strategy for large or universally quantified gadget families.
-/
namespace FormalRV.Examples.GuardedNamedPorts
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def inventory (slow : Bool) := SystemPotentialSSA.executionInventory (file slow).gadgets
  (file slow).witness 2 (env slow) 0 (file slow).body

def chooseTwo {α : Type} (items : List α) (a b : Bool) : List α :=
  items.take 4 ++ (if a then (items.drop 4).take 1 else []) ++
    (items.drop 5).take 1 ++ (if b then (items.drop 6).take 1 else [])

def events (slow a b : Bool) := chooseTwo (inventory slow) a b
def ops (slow a b : Bool) := chooseTwo (potential slow).ops a b

private theorem take_reifies {trace : List Event} {raw : List SysOp}
    (h : Reifies trace raw) (count : Nat) : Reifies (trace.take count) (raw.take count) := by
  induction h generalizing count with
  | nil => simpa using Reifies.nil
  | cons closed rest ih =>
      cases count with
      | zero => exact .nil
      | succ n => exact .cons closed (ih n)

private theorem drop_reifies {trace : List Event} {raw : List SysOp}
    (h : Reifies trace raw) (count : Nat) : Reifies (trace.drop count) (raw.drop count) := by
  induction h generalizing count with
  | nil => simpa using Reifies.nil
  | cons closed rest ih =>
      cases count with
      | zero => exact .cons closed rest
      | succ n => exact ih n

theorem reified (slow a b : Bool) : Reifies (events slow a b) (ops slow a b) := by
  have full := (potential slow).exact
  have first : Reifies (if a then ((inventory slow).drop 4).take 1 else [])
      (if a then ((potential slow).ops.drop 4).take 1 else []) := by
    cases a
    · exact .nil
    · exact take_reifies (drop_reifies full 4) 1
  have second : Reifies (if b then ((inventory slow).drop 6).take 1 else [])
      (if b then ((potential slow).ops.drop 6).take 1 else []) := by
    cases b
    · exact .nil
    · exact take_reifies (drop_reifies full 6) 1
  exact reifies_append (reifies_append (reifies_append (take_reifies full 4) first)
    (take_reifies (drop_reifies full 5) 1)) second

/-- Decompose the actual parsed source, including argument snapshots and both call levels.
No successful resource execution is assumed in this source-path lemma. -/
theorem source_choices (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body trace) :
    ∃ a b, trace = events slow a b := by
  cases slow
  all_goals
    rcases allowed with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨first, _, left, tail, rfl⟩
    rcases tail with ⟨second, _, right, rfl, rfl⟩
    rcases left with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals rcases right with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals first
    | exact ⟨false, false, rfl⟩
    | exact ⟨false, true, rfl⟩
    | exact ⟨true, false, rfl⟩
    | exact ⟨true, true, rfl⟩

theorem skipped_source_path (slow : Bool) :
    SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body (events slow false false) := by
  cases slow <;> exact
    ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
      ⟨_, _, ⟨_, [], rfl, Or.inl rfl, rfl⟩,
        ⟨_, [], ⟨_, [], rfl, Or.inl rfl, rfl⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- Neither borrowed data port is physically used on this admitted source path, but the
automatically inferred parent continues reserving both ports for its entire call window. -/
theorem skipped_ports_remain_borrowed (slow : Bool) :
    (ops slow false false).all (fun op ↦
      !(Lifetimes.usedKeys (env slow) op).contains (.data, 1) &&
      !(Lifetimes.usedKeys (env slow) op).contains (.data, 2)) = true ∧
    (parent slow).inferred.interface.borrowed = [(.data, 1), (.data, 2)] := by
  cases slow <;> decide +kernel

def physical (slow a b : Bool) := (VerifiedResources.certify (timing slow) (env slow)
  (supply slow) [] 4 (asProgram (ops slow a b))).get (by
    cases slow <;> cases a <;> cases b <;> decide +kernel)

theorem physical_bounds (slow a b : Bool) :
    (physical slow a b).ops = ops slow a b ∧
    (physical slow a b).ledger.peak = 4 ∧
    AuthoredResourceSpec.Budget.check ⟨4, upperNs slow⟩ (physical slow a b) = true := by
  cases slow <;> cases a <;> cases b <;> decide +kernel

def lowerEvidence (slow a b : Bool) : DeclaredLowerBounds.OperationCertificate
    (quantities slow) (timing slow) (env slow) (ops slow a b) 4 where
  lower := ⟨4, (timing slow).decoderLatencyNs⟩
  declared := (machine_and_program slow).2.2
  initialQubits := Nat.le_refl _
  latency := by cases slow <;> cases a <;> cases b <;> decide +kernel

/-- Upper admission is for the actual source path. The lower bound quantifies over every
independently admitted retiming and reordering with the same instruction payloads. Opaque
call ownership is a separate contract obligation; the VM also checks those full windows. -/
theorem source_physical_bounds (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body trace) :
    ∃ raw, Reifies trace raw ∧
      ∃ checked : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4
          (asProgram raw),
        checked.ops = raw ∧
        AuthoredResourceSpec.Budget.check ⟨4, upperNs slow⟩ checked = true ∧
        ∀ (body : SysProg) (candidate : VerifiedResources.Certificate (timing slow) (env slow)
            (supply slow) [] 4 body), ProgramResourceBounds.SameInstructions raw candidate.ops →
          4 ≤ candidate.ledger.peak ∧ (timing slow).decoderLatencyNs ≤
            TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops := by
  obtain ⟨a, b, rfl⟩ := source_choices slow trace allowed
  exact ⟨ops slow a b, reified slow a b, physical slow a b,
    (physical_bounds slow a b).1, (physical_bounds slow a b).2.2,
    fun _ candidate same ↦ (lowerEvidence slow a b).every_schedule candidate same⟩

#verify_clean reified
#verify_clean source_choices
#verify_clean skipped_source_path
#verify_clean skipped_ports_remain_borrowed
#verify_clean physical
#verify_clean physical_bounds
#verify_clean lowerEvidence
#verify_clean source_physical_bounds
end FormalRV.Examples.GuardedNamedPorts
