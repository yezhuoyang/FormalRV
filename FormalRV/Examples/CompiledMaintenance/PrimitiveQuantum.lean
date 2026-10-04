import FormalRV.Compile.Extraction.MaintenancePrimitives
import FormalRV.Examples.CompiledMaintenance.Quantum

/-! Independent primitive-word semantics for actual compiler-inserted maintenance on block 1.
The existing text, source-code, full-output partition and machine certificates are reused.
The eight-qubit density may contain coherence and entanglement across both code blocks. -/
namespace FormalRV.Examples.CompiledMaintenance.PrimitiveQuantum
open FormalRV.Compile
open FormalRV.Examples.CompiledMaintenance
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace rounds_1
open FormalRV.Examples.CompiledMaintenance.rounds_1
open FormalRV.Examples.CompiledMaintenance.Quantum.rounds_1 (circuit composed_check)

def checks := (SystemSurgery.decodeChecks program.env (1 * sourceCode.stabs.length) circuit).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (1 * sourceCode.stabs.length) circuit =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 8) = true := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 8) :
    MaintenancePrimitives.run 8 (1 * sourceCode.stabs.length) program.env circuit outcomes ρ =
      MaintenanceQuantum.run 8 (1 * sourceCode.stabs.length) program.env circuit outcomes ρ :=
  MaintenancePrimitives.run_eq 8 _ program.env circuit checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 1 * sourceCode.stabs.length) (ρ : SystemSurgeryQuantum.Density 8)
    (inCode : MaintenanceQuantum.InCode sourceCode 8 4 ρ) :
    MaintenancePrimitives.run 8 (1 * sourceCode.stabs.length) program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves sourceCode 8 4 1 program.env circuit
    composed_check checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean primitive_eq
#verify_clean preserves
end rounds_1

namespace rounds_3
open FormalRV.Examples.CompiledMaintenance.rounds_3
open FormalRV.Examples.CompiledMaintenance.Quantum.rounds_3 (circuit composed_check)

def checks := (SystemSurgery.decodeChecks program.env (3 * sourceCode.stabs.length) circuit).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (3 * sourceCode.stabs.length) circuit =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 8) = true := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 8) :
    MaintenancePrimitives.run 8 (3 * sourceCode.stabs.length) program.env circuit outcomes ρ =
      MaintenanceQuantum.run 8 (3 * sourceCode.stabs.length) program.env circuit outcomes ρ :=
  MaintenancePrimitives.run_eq 8 _ program.env circuit checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 3 * sourceCode.stabs.length) (ρ : SystemSurgeryQuantum.Density 8)
    (inCode : MaintenanceQuantum.InCode sourceCode 8 4 ρ) :
    MaintenancePrimitives.run 8 (3 * sourceCode.stabs.length) program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves sourceCode 8 4 3 program.env circuit
    composed_check checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean primitive_eq
#verify_clean preserves
end rounds_3

namespace rounds_5
open FormalRV.Examples.CompiledMaintenance.rounds_5
open FormalRV.Examples.CompiledMaintenance.Quantum.rounds_5 (circuit composed_check)

def checks := (SystemSurgery.decodeChecks program.env (5 * sourceCode.stabs.length) circuit).get
  (by decide +kernel)

theorem parsed : SystemSurgery.decodeChecks program.env (5 * sourceCode.stabs.length) circuit =
    some checks := by decide +kernel

theorem readable : checks.all (MaintenancePrimitives.readable 8) = true := by decide +kernel

theorem primitive_eq (outcomes : List Bool) (ρ : SystemSurgeryQuantum.Density 8) :
    MaintenancePrimitives.run 8 (5 * sourceCode.stabs.length) program.env circuit outcomes ρ =
      MaintenanceQuantum.run 8 (5 * sourceCode.stabs.length) program.env circuit outcomes ρ :=
  MaintenancePrimitives.run_eq 8 _ program.env circuit checks parsed readable outcomes ρ

theorem preserves (outcomes : List Bool)
    (arity : outcomes.length = 5 * sourceCode.stabs.length) (ρ : SystemSurgeryQuantum.Density 8)
    (inCode : MaintenanceQuantum.InCode sourceCode 8 4 ρ) :
    MaintenancePrimitives.run 8 (5 * sourceCode.stabs.length) program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenancePrimitives.checked_preserves sourceCode 8 4 5 program.env circuit
    composed_check checks parsed readable outcomes arity ρ inCode

#verify_clean parsed
#verify_clean readable
#verify_clean primitive_eq
#verify_clean preserves
end rounds_5

end FormalRV.Examples.CompiledMaintenance.PrimitiveQuantum
