import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly

/-! Reindex an existing source block along proved equal caller coordinates. Only the source
derivation is transported; its groups, actions and contract registry remain accessible data. -/
namespace FormalRV.QParamSpecSys.SourceBlockCoordinates
open FormalRV.System.SysProg Materialize SourceServices
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {program : SysProg}

def reindex (source : Block timing gadgets globals fields extra locals active offset program)
    (newLocals : Bindings) (newOffset : Nat) (newProgram : SysProg)
    (scope : newLocals = locals) (clock : newOffset = offset) (body : newProgram = program) :
    Block timing gadgets globals fields extra newLocals active newOffset newProgram where
  groups := source.groups
  actions := source.actions
  layout := by rw [scope, clock, body]; exact source.layout
  registry := source.registry

theorem groups (source : Block timing gadgets globals fields extra locals active offset program)
    (newLocals : Bindings) (newOffset : Nat) (newProgram : SysProg)
    (scope : newLocals = locals) (clock : newOffset = offset) (body : newProgram = program) :
    (reindex source newLocals newOffset newProgram scope clock body).groups = source.groups := rfl

theorem actions (source : Block timing gadgets globals fields extra locals active offset program)
    (newLocals : Bindings) (newOffset : Nat) (newProgram : SysProg)
    (scope : newLocals = locals) (clock : newOffset = offset) (body : newProgram = program) :
    (reindex source newLocals newOffset newProgram scope clock body).actions = source.actions := rfl

#verify_clean reindex
#verify_clean groups
#verify_clean actions
end FormalRV.QParamSpecSys.SourceBlockCoordinates
