import FormalRV.Compile.System.Protocol.SystemExtraction
import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract

/-!
# Extraction recognition in execution order

A syntactic circuit check alone says nothing about a timestamp permutation. This boundary sorts the complete
supplied region stably into execution order before recognition (`executionOrder`, `check`), including
reset, routing and release; `no_instruction_lost` and `exact_execution_spine` show nothing is dropped, and
`execution_measures_code` gives the existing per-check observable semantics, not a full physical or noisy
channel theorem.
-/

namespace FormalRV.Compile.ScheduledExtraction
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Circuit
open SystemExtraction
set_option autoImplicit false

def executionOrder (env : String → Nat) (ops : List SysOp) : List SysOp :=
  CallLifetimeContract.ordered env ops

def check (code : FormalRV.QEC.CSSCode) (env : String → Nat)
    (placement : Placement) (ops : List SysOp) : Bool :=
  checkRound code env placement (executionOrder env ops)

theorem no_instruction_lost (env : String → Nat) (ops : List SysOp) :
    (executionOrder env ops).Perm ops := CallLifetimeContract.ordered_perm env ops

theorem exact_execution_spine {code : FormalRV.QEC.CSSCode} {env : String → Nat}
    {placement : Placement} {ops : List SysOp} (accepted : check code env placement ops = true) :
    List.Forall₂ (fun op token ↦ tokenOf env code.n placement op = some token)
      (executionOrder env ops) (roundTokens code.n code.extractionRound) :=
  checked_round_exact_ops accepted

theorem execution_measures_code {code : FormalRV.QEC.CSSCode} {env : String → Nat}
    {placement : Placement} {ops : List SysOp} (accepted : check code env placement ops = true)
    (shape : code.well_shaped = true) :
    Round.measuredDataObs (code.n + code.hx.length + code.hz.length) code.n
      ((decodeRound env code.n placement (executionOrder env ops)).getD []) =
        code.toStabilizers := checked_round_measures_code accepted shape

/-- An existing source-order proof can be reused only after execution order is connected to it.
This hypothesis is deliberately explicit: resource admission does not establish it. -/
theorem of_source_order {code : FormalRV.QEC.CSSCode} {env : String → Nat}
    {placement : Placement} {ops : List SysOp}
    (source : checkRound code env placement ops = true)
    (order : executionOrder env ops = ops) : check code env placement ops = true := by
  simpa only [check, order] using! source

#verify_clean no_instruction_lost
#verify_clean exact_execution_spine
#verify_clean execution_measures_code
#verify_clean of_source_order
end FormalRV.Compile.ScheduledExtraction
