import FormalRV.QParamSpecSys.Execution.ProtocolInterfaces
import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly

/-! Extract contiguous local protocol regions from the admitted source ordering. A caller/callee
switch ends a chunk. Opaque physical ownership is established by `CallPlanAssembly`, separately
from record transfer; a protocol chunk is not permission to overlap two calls on shared data.
-/
namespace FormalRV.QParamSpecSys.SourceProtocolInterfaces
open FormalRV.System.SysProg CallPlanAssembly ProtocolInterfaces
set_option autoImplicit false

abbrev Chunk := Option Nat × List SysOp

def prepend (owner : Option Nat) (op : SysOp) : List Chunk → List Chunk
  | [] => [(owner, [op])]
  | (next, ops) :: rest =>
      if owner = next then (owner, op :: ops) :: rest
      else (owner, [op]) :: (next, ops) :: rest

theorem prepend_exact (owner : Option Nat) (op : SysOp) (chunks : List Chunk) :
    (prepend owner op chunks).flatMap Prod.snd = op :: chunks.flatMap Prod.snd := by
  cases chunks with
  | nil => rfl
  | cons head rest => cases head; simp [prepend]; split <;> rfl

def chunks {timing : SysParams} {env : String → Nat} :
    List (Event timing env) → List Chunk
  | [] => []
  | event :: rest => match event with
    | .caller op => prepend none op (chunks rest)
    | .internal id _ _ op => prepend (some id) op (chunks rest)
    | _ => chunks rest

theorem chunks_exact {timing : SysParams} {env : String → Nat}
    (events : List (Event timing env)) :
    (chunks events).flatMap Prod.snd = events.flatMap Event.ops := by
  induction events with
  | nil => rfl
  | cons event rest ih => cases event <;> simp [chunks, prepend_exact, ih, Event.ops]

def assembleWith {timing : SysParams} {env : String → Nat}
    (certify : (ops : List SysOp) → (before : Protocol.State) →
      Option (Region timing env ops before))
    (events : List (Event timing env)) (before : Protocol.State) :
    Option (Region timing env (events.flatMap Event.ops) before) := by
  have exactOps : ((chunks events).map Prod.snd).flatten = events.flatMap Event.ops :=
    (List.flatMap_def ..).symm.trans (chunks_exact events)
  exact exactOps ▸ ProtocolInterfaces.assembleWith timing env certify
    ((chunks events).map Prod.snd) before

def assemble {timing : SysParams} {env : String → Nat}
    (events : List (Event timing env)) (before : Protocol.State) :
    Option (Region timing env (events.flatMap Event.ops) before) :=
  assembleWith (certifyRegion timing env) events before

#verify_clean prepend_exact
#verify_clean chunks_exact
#verify_clean assembleWith
#verify_clean assemble
end FormalRV.QParamSpecSys.SourceProtocolInterfaces
