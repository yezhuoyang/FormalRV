import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceAdmissionAssembly
import FormalRV.QParamSpecSys.CallMemory.CallMemoryAssembly
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryConverse
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.QParamSpecSys.Certificate.ScheduledResources

/-!
# Primitive file admission from one saved memory execution

This module assembles primitive file admission from one saved memory execution: `fromMemory`, with
`lifetime`, `ssa_ascending` and `identity_order`. Calls and guards are excluded by the syntactic
predicate, and the exact parsed source expansion is required. All service weights, memory transitions,
machine fields and budgets stay canonical.
-/
namespace FormalRV.QParamSpecSys.PrimitiveFileAdmission
open FormalRV.System.SysProg FormalRV.QParamSys.Parser Materialize MachineContract
set_option autoImplicit false

def fromMemory {timing : SysParams} {extra : Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : Supply} {file : SysFile} {ops : List SysOp}
    (source : Expands file.gadgets file.witness [] [] 0 file.body ops)
    (primitive : PrimitiveSourceAssembly.noCalls file.body = true)
    (totals : Totals) (declared : file.totals = some totals)
    (declarations : declarationsOK file.witness file.gadgets = true)
    (closed : exprClosed file.witness totals.data = true)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields = some budget)
    (memory : CallMemory.Certificate timing file.env (ops.map CallMemory.Action.primitive)
      (VerifiedResources.dataInputs (totals.data.eval file.env)))
    (fits : ReservationAdmission.fits (PrimitiveServiceGroups.groups timing file.env extra ops)
      (capacity supply) = true)
    (capacityBound : memory.final.peak ≤ supply.qubits)
    (budgetBound : memory.final.peak ≤ budget.qubits) :
    SourceServices.Certificate timing extra fields supply file :=
  SourceAdmissionAssembly.ofPeak timing extra fields supply file
    (PrimitiveSourceAssembly.block source primitive) declarations fits totals declared closed
    budget named memory memory.final.peak rfl capacityBound budgetBound

/-- The checked memory ledger is the physical ledger for exactly the canonical sorted trace. -/
theorem lifetime {timing : SysParams} {env : String → Nat} {raw ops : List SysOp}
    {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env (raw.map CallMemory.Action.primitive) inputs)
    (ordered : ops = CallLifetimeContract.ordered env raw) :
    Lifetimes.run timing env ops (Lifetimes.initial inputs) = some memory.final.outside := by
  rw [ordered]
  exact PrimitiveCallMemory.to_lifetime memory

/-- Fresh identifiers already in strict order need no sorting computation in the proof. -/
theorem ssa_ascending (env : String → Nat) (ops : List SysOp)
    (ordered : WholeTraceSSA.ascending
      ((WholeTraceSSA.identities env ops).map WholeTraceSSA.Identity.code) = true) :
    WholeTraceSSA.check env ops = true := by
  apply WholeTraceSSA.complete
  apply List.Nodup.of_map WholeTraceSSA.Identity.code
  have chain := (WholeTraceSSA.ascending_correct _).mp ordered
  exact (List.isChain_iff_pairwise.mp chain).imp (fun earlier ↦ Nat.ne_of_lt earlier)

/-- An unchanged indexed order preserves every named stream without enumerating its keys. -/
theorem identity_order (env : String → Nat) (raw : List SysOp)
    (schedule : IndexedSchedule.Witness env raw)
    (unchanged : schedule.order = List.finRange raw.length) :
    ScheduledResources.preservesNamedOrder env raw schedule = true := by
  simp [ScheduledResources.preservesNamedOrder, unchanged]

#verify_clean fromMemory
#verify_clean lifetime
#verify_clean ssa_ascending
#verify_clean identity_order
end FormalRV.QParamSpecSys.PrimitiveFileAdmission
