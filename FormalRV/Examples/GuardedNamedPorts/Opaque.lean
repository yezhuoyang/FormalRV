import FormalRV.Examples.GuardedNamedPorts.Resources
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryResources

/-! Full-call ownership accompanies each actual path's physical certificate. The parent has
the same two borrowed ports on all four branches, while the caller executes independent work.
The local body proof is checked once per small machine/path case and reused at the boundary.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Opaque
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open GuardedBoundaryAssembly
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem drop_reifies {trace : List Event} {raw : List SysOp}
    (h : Reifies trace raw) (count : Nat) : Reifies (trace.drop count) (raw.drop count) := by
  induction h generalizing count with
  | nil => simpa using Reifies.nil
  | cons closed rest ih =>
      cases count with
      | zero => exact .cons closed rest
      | succ n => exact ih n

def localOps (slow a b : Bool) := (ops slow a b).drop 3
def localEvents (slow a b : Bool) := (events slow a b).drop 3

def entryProtocol (slow : Bool) : Protocol.State :=
  ⟨[⟨(.c, 0), (timing slow).measureNs, some (startNs slow)⟩], [], startNs slow⟩

def localMemory (slow a b : Bool) := (Lifetimes.run (timing slow) (env slow)
  (localOps slow a b) (Lifetimes.initial (parent slow).inferred.interface.borrowed)).get (by
    cases slow <;> cases a <;> cases b <;> decide +kernel)

def localProtocol (slow a b : Bool) := (Protocol.run (timing slow) (env slow)
  (localOps slow a b) (entryProtocol slow)).get (by
    cases slow <;> cases a <;> cases b <;> decide +kernel)

def implementation (slow a b : Bool) :
    Implementation (timing slow) (env slow) (VerifiedResources.factoryDemand [])
      (parent slow).inferred.interface (entryProtocol slow) (localEvents slow a b) where
  body := {
    ops := localOps slow a b
    reifies := drop_reifies (reified slow a b) 3
    execution := {
      memoryAfter := localMemory slow a b
      protocolAfter := localProtocol slow a b
      lifetime := by cases slow <;> cases a <;> cases b <;> decide +kernel
      protocol := by cases slow <;> cases a <;> cases b <;> decide +kernel
      peakBound := by cases slow <;> cases a <;> cases b <;> decide +kernel } }
  services := by cases slow <;> cases a <;> cases b <;> decide +kernel
  footprint := by cases slow <;> cases a <;> cases b <;> decide +kernel
  noBorrowedRelease := by cases slow <;> cases a <;> cases b <;> decide +kernel
  validReturn := by cases slow <;> cases a <;> cases b <;> decide +kernel

def block (slow a b : Bool) : Block (timing slow) (env slow)
    (VerifiedResources.factoryDemand []) (events slow a b) where
  entries := ((ops slow a b).take 3).map Entry.primitive ++ [.call (implementation slow a b)]
  reifies := by
    have same : (((ops slow a b).take 3).map (@GuardedBoundaryAssembly.Entry.primitive
        (timing slow) (env slow) (VerifiedResources.factoryDemand [])) ++
          [GuardedBoundaryAssembly.Entry.call (implementation slow a b)]).flatMap
            (fun entry ↦ entry.group.ops) =
        ops slow a b := by
      cases slow <;> cases a <;> cases b <;> decide +kernel
    rw [same]
    exact reified slow a b

def admitted (slow a b : Bool) := (admit (block slow a b) (VerifiedResources.dataInputs 4)
  (supply slow) 4 (upperNs slow)).get (by
    cases slow <;> cases a <;> cases b <;> decide +kernel)

theorem exported_boundary (slow a b : Bool) :
    (block slow a b).entries.length = 4 ∧
    (implementation slow a b).summary.borrowed = [(.data, 1), (.data, 2)] ∧
    (implementation slow a b).summary.outputs = [] ∧
    (admitted slow a b).memory.final.peak = 4 := by
  cases slow <;> cases a <;> cases b <;> decide +kernel

def state (slow a b : Bool) : LocalImplementation (timing slow) (env slow)
    (Lifetimes.initial (VerifiedResources.dataInputs 4)) (Protocol.initial []) 4
    (events slow a b) where
  ops := ops slow a b
  reifies := reified slow a b
  execution := {
    memoryAfter := (physical slow a b).ledger
    protocolAfter := (Protocol.run (timing slow) (env slow) (ops slow a b)
      (Protocol.initial [])).get (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    lifetime := by
      simpa only [(physical_bounds slow a b).1] using (physical slow a b).lifetime
    protocol := by cases slow <;> cases a <;> cases b <;> decide +kernel
    peakBound := (physical_bounds slow a b).2.1.le }

def certificate (slow a b : Bool) := (admitted slow a b).verified (state slow a b)
  (by cases slow <;> cases a <;> cases b <;> decide +kernel)
  (by cases slow <;> cases a <;> cases b <;> decide +kernel)
  (by cases slow <;> cases a <;> cases b <;> decide +kernel)
  (by cases slow <;> cases a <;> cases b <;> decide +kernel)
  (by cases slow <;> cases a <;> cases b <;> decide +kernel)

theorem written (slow a b : Bool) :
    AuthoredResourceSpec.Budget.check ⟨4, upperNs slow⟩ (certificate slow a b) = true :=
  (admitted slow a b).written_upper (state slow a b) _ _ _ _ _

/-- The all-skipped path still excludes an overlapping external access to either borrowed
port. The existing canonical boundary checker rejects it; no guard outcome is inspected. -/
theorem skipped_overlap_refused (slow : Bool) :
    (CallMemory.certify (timing slow) (env slow)
      ((block slow false false).actions ++ [.primitive {
        kind := .gate1q 0, qubits := [Site.dataAt (.lit 1)],
        startAt := ⟨.lit (startNs slow + 500), .ns⟩ }]) (VerifiedResources.dataInputs 4)).isNone = true :=
  by cases slow <;> decide +kernel

theorem reduced_capacity_refused (slow a b : Bool) :
    (admit (block slow a b) (VerifiedResources.dataInputs 4)
      {supply slow with gates := 1} 4 (upperNs slow)).isNone = true ∧
    (admit (block slow a b) (VerifiedResources.dataInputs 4)
      {supply slow with classicalBitsPerUs := (supply slow).classicalBitsPerUs - 1}
      4 (upperNs slow)).isNone = true := by
  cases slow <;> cases a <;> cases b <;> decide +kernel

#verify_clean implementation
#verify_clean block
#verify_clean admitted
#verify_clean exported_boundary
#verify_clean state
#verify_clean certificate
#verify_clean written
#verify_clean skipped_overlap_refused
#verify_clean reduced_capacity_refused
end FormalRV.Examples.GuardedNamedPorts.Opaque
