import FormalRV.Examples.CompactRouting.Finite
import FormalRV.Examples.OpaqueRouting.Proofs
import FormalRV.QParamSpecSys.Closed.ClosedIterationResources
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! Machine-sensitive physical upper and lower bounds for every natural loop count.
One saved iteration supplies its execution proof; the universal construction carries actual
ready leases and route history between trips. It never invokes the expanded resource checker.
-/
namespace FormalRV.Examples.CompactRouting.AllCounts
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def timing := OpaqueRouting.routing_parallel.timing
def env := OpaqueRouting.routing_parallel.program.env
def inputs := VerifiedResources.dataInputs 4
def period (limited : Bool) : Nat := if limited then 2000 else 1200
def floor (limited : Bool) : Nat := if limited then 2000 else 1000
def supply (limited : Bool) := if limited then OpaqueRouting.routing_capacity.supply
  else OpaqueRouting.routing_parallel.supply
def bodyOps (limited : Bool) := if limited then OpaqueRouting.routing_capacity.ops
  else OpaqueRouting.routing_parallel.ops

def saved (limited : Bool) : ExecutionComposition.Certificate timing env (bodyOps limited)
    (Lifetimes.initial inputs) (Protocol.initial []) 4 := by
  cases limited
  · exact ClockTranslation.ofVerified OpaqueRouting.routing_parallel.region
  · exact ClockTranslation.ofVerified OpaqueRouting.routing_capacity.region

theorem ready_return (limited : Bool) :
    ClosedExecutionEpoch.Boundary inputs (period limited) 4
      (saved limited).memoryAfter (saved limited).protocolAfter := by
  cases limited <;> constructor <;> decide +kernel

def group (limited : Bool) :
    GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand []) where
  reservation := ⟨0, period limited, ⟨1, 0, 0, 0, if limited then 2 else 4, 0⟩⟩
  ops := bodyOps limited
  accepted := by cases limited <;> decide +kernel

def trace (limited : Bool) (n : Nat) : List SysOp := (List.range n).flatMap
  (fun i ↦ (bodyOps limited).map (ClockTranslation.operation env (i * period limited)))

theorem physical_upper (limited : Bool) (n : Nat) :
    ∃ result : VerifiedResources.Certificate timing env (supply limited) [] 4
        (Materialize.asProgram (trace limited n)), result.ops = trace limited n ∧
      AuthoredResourceSpec.Budget.check ⟨4, n * period limited⟩ result = true := by
  exact ClosedIterationResources.certified (group limited) (saved limited) (ready_return limited)
    (by cases limited <;> decide +kernel)
    (by cases limited <;> decide +kernel) ⟨rfl, rfl⟩
    (by intro axis; cases limited <;> cases axis <;> decide +kernel)
    (by cases limited <;> decide +kernel)
    (by cases limited <;> decide +kernel)
    (by cases limited <;> decide +kernel)
    (by cases limited <;> decide +kernel) n

theorem routing_work (limited : Bool) (n : Nat) :
    ProgramResourceBounds.work timing env [] .routing (trace limited n) = 4000 * n := by
  apply ServiceWorkTransport.iterations
  intro i _
  rw [ServiceWorkTransport.shift]
  cases limited <;> decide +kernel

theorem lower (limited : Bool) (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing env (supply limited) [] 4 body)
    (same : ProgramResourceBounds.SameInstructions (trace limited n) candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      n * floor limited ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have work := ProgramResourceBounds.every_schedule_work_floor (trace limited n) candidate same
    .routing (TextResourceAudit.completionNs timing env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [routing_work] at work
  have capacity : MachineContract.capacity (supply limited) .routing =
      if limited then 2 else 4 := by cases limited <;> decide +kernel
  rw [capacity] at work
  cases limited <;> simp only [Bool.false_eq_true, ↓reduceIte, floor] at * <;> omega

theorem ssa (limited : Bool) (n : Nat) : WholeTraceSSA.check env (trace limited n) = true := by
  have empty : ∀ i, WholeTraceSSA.identities env
      ((bodyOps limited).map (ClockTranslation.operation env (i * period limited))) = [] := by
    intro i; cases limited <;> rfl
  apply WholeTraceSSA.flatMap_checked
  · intro i _
    simp [WholeTraceSSA.check, empty, WholeTraceSSA.ascending]
  · apply List.pairwise_of_forall_mem_list
    intro i _ j _
    rw [empty, empty]
    simp

#verify_clean ready_return
#verify_clean group
#verify_clean physical_upper
#verify_clean routing_work
#verify_clean lower
#verify_clean ssa

end FormalRV.Examples.CompactRouting.AllCounts
