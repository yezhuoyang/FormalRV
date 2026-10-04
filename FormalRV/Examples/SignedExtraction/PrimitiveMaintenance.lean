import FormalRV.Compile.Extraction.MaintenancePrimitives
import FormalRV.Examples.SignedExtraction.MaintenanceWitness

/-! Actual signed-code listings reuse the primitive-to-maintenance bridge. Their imported
source/resource certificates still account for the entire raw program, including decoder jobs.
Primitive matrix equalities quantify over arbitrary inputs, not just a zero or codespace state. -/
namespace FormalRV.Examples.SignedExtraction.PrimitiveMaintenance
open FormalRV.Compile
open scoped ComplexOrder
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace five
open FormalRV.Examples.SignedExtraction.five

def checks := (SystemSurgery.decodeChecks program.env (1 * code.stabs.length) dataOps).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (1 * code.stabs.length) dataOps =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 5) = true := by decide +kernel

theorem full_partition : raw = dataOps ++ [decoder] := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 5) :
    MaintenancePrimitives.run 5 (1 * code.stabs.length) program.env dataOps outcomes ρ =
      MaintenanceQuantum.run 5 (1 * code.stabs.length) program.env dataOps outcomes ρ :=
  MaintenancePrimitives.run_eq 5 _ program.env dataOps checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 1 * code.stabs.length) (ρ : SystemSurgeryQuantum.Density 5)
    (inCode : MaintenanceQuantum.InCode code 5 0 ρ) :
    MaintenancePrimitives.run 5 (1 * code.stabs.length) program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves code 5 0 1 program.env dataOps
    Maintenance.five.checked checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean full_partition
#verify_clean primitive_eq
#verify_clean preserves
end five

namespace five_negative
open FormalRV.Examples.SignedExtraction.five_negative

def checks := (SystemSurgery.decodeChecks program.env (2 * code.stabs.length) dataOps).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (2 * code.stabs.length) dataOps =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 5) = true := by decide +kernel

theorem full_partition : raw = dataOps ++ [decoder] := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 5) :
    MaintenancePrimitives.run 5 (2 * code.stabs.length) program.env dataOps outcomes ρ =
      MaintenanceQuantum.run 5 (2 * code.stabs.length) program.env dataOps outcomes ρ :=
  MaintenancePrimitives.run_eq 5 _ program.env dataOps checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 2 * code.stabs.length) (ρ : SystemSurgeryQuantum.Density 5)
    (inCode : MaintenanceQuantum.InCode code 5 0 ρ) :
    MaintenancePrimitives.run 5 (2 * code.stabs.length) program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves code 5 0 2 program.env dataOps
    Maintenance.five_negative.checked checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean full_partition
#verify_clean primitive_eq
#verify_clean preserves
end five_negative

namespace yy
open FormalRV.Examples.SignedExtraction.yy

def checks := (SystemSurgery.decodeChecks program.env (1 * code.stabs.length) dataOps).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (1 * code.stabs.length) dataOps =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 2) = true := by decide +kernel

theorem full_partition : raw = dataOps ++ [decoder] := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 2) :
    MaintenancePrimitives.run 2 (1 * code.stabs.length) program.env dataOps outcomes ρ =
      MaintenanceQuantum.run 2 (1 * code.stabs.length) program.env dataOps outcomes ρ :=
  MaintenancePrimitives.run_eq 2 _ program.env dataOps checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 1 * code.stabs.length) (ρ : SystemSurgeryQuantum.Density 2)
    (inCode : MaintenanceQuantum.InCode code 2 0 ρ) :
    MaintenancePrimitives.run 2 (1 * code.stabs.length) program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves code 2 0 1 program.env dataOps
    Maintenance.yy.checked checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean full_partition
#verify_clean primitive_eq
#verify_clean preserves
end yy

namespace yy_negative
open FormalRV.Examples.SignedExtraction.yy_negative

def checks := (SystemSurgery.decodeChecks program.env (3 * code.stabs.length) dataOps).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (3 * code.stabs.length) dataOps =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 2) = true := by decide +kernel

theorem full_partition : raw = dataOps ++ [decoder] := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 2) :
    MaintenancePrimitives.run 2 (3 * code.stabs.length) program.env dataOps outcomes ρ =
      MaintenanceQuantum.run 2 (3 * code.stabs.length) program.env dataOps outcomes ρ :=
  MaintenancePrimitives.run_eq 2 _ program.env dataOps checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 3 * code.stabs.length) (ρ : SystemSurgeryQuantum.Density 2)
    (inCode : MaintenanceQuantum.InCode code 2 0 ρ) :
    MaintenancePrimitives.run 2 (3 * code.stabs.length) program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves code 2 0 3 program.env dataOps
    Maintenance.yy_negative.checked checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean full_partition
#verify_clean primitive_eq
#verify_clean preserves
end yy_negative

open FormalRV.Examples.SignedExtraction.yy_negative

theorem normalized_nonzero_example :
    Matrix.trace MaintenanceWitness.state = 1 ∧ MaintenanceWitness.state.PosSemidef ∧
      MaintenanceWitness.state ≠ 0 ∧
      MaintenancePrimitives.run 2 3 program.env dataOps [false, false, false]
        MaintenanceWitness.state = some MaintenanceWitness.state := by
  refine ⟨MaintenanceWitness.trace_one, MaintenanceWitness.positive,
    MaintenanceWitness.nonzero, ?_⟩
  exact (yy_negative.primitive_eq [false, false, false] MaintenanceWitness.state).trans
    MaintenanceWitness.actual_zero_branch

theorem impossible_branch :
    MaintenancePrimitives.run 2 3 program.env dataOps [false, true, false]
      MaintenanceWitness.state = some 0 :=
  (yy_negative.primitive_eq [false, true, false] MaintenanceWitness.state).trans
    MaintenanceWitness.actual_impossible_branch

theorem wrong_outcome_arity (ρ : SystemSurgeryQuantum.Density 2) :
    MaintenancePrimitives.run 2 3 program.env dataOps [] ρ = none := by
  have decoded : SystemSurgery.decodeChecks program.env 3 dataOps =
      some yy_negative.checks := by decide +kernel
  rw [MaintenancePrimitives.run, decoded]
  change MaintenancePrimitives.sequence 2 yy_negative.checks [] ρ = none
  simp only [MaintenancePrimitives.sequence, List.length_nil]
  have nonempty : yy_negative.checks.length ≠ 0 := by decide +kernel
  rw [if_neg (Ne.symm nonempty)]

theorem wrong_check_namespace :
    MaintenancePrimitives.readable 2
      { (yy_negative.checks[0]'(by decide +kernel)) with ancilla := (.data, 0) } = false := by
  decide +kernel

#verify_clean normalized_nonzero_example
#verify_clean impossible_branch
#verify_clean wrong_outcome_arity
#verify_clean wrong_check_namespace
end FormalRV.Examples.SignedExtraction.PrimitiveMaintenance
