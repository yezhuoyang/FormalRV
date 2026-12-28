import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
# Reindexing a physical certificate's source

This module defines `reindex`, which changes only a physical certificate's source index: it
transports the two source-dependent proof fields and keeps operations and ledger directly available
(`ops`, `ledger`). Casting the entire certificate could make a later resource observation reduce a
source-sized equality proof just to read data.
-/
namespace FormalRV.QParamSpecSys.VerifiedResourceReindex
open FormalRV.System.SysProg VerifiedResources
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
  {factories : List FactoryFootprint} {dataWidth : Nat} {source : SysProg}

def reindex (saved : Certificate timing env supply factories dataWidth source)
    (target : SysProg) (same : target = source) :
    Certificate timing env supply factories dataWidth target where
  ops := saved.ops
  exactTrace := by rw [same]; exact saved.exactTrace
  supportedTrace := saved.supportedTrace
  factoryContracts := saved.factoryContracts
  ledger := saved.ledger
  lifetime := saved.lifetime
  protocol := by rw [same]; exact saved.protocol
  returned := saved.returned
  capacity := saved.capacity

theorem ops (saved : Certificate timing env supply factories dataWidth source)
    (target : SysProg) (same : target = source) :
    (reindex saved target same).ops = saved.ops := rfl

theorem ledger (saved : Certificate timing env supply factories dataWidth source)
    (target : SysProg) (same : target = source) :
    (reindex saved target same).ledger = saved.ledger := rfl

#verify_clean reindex
#verify_clean ops
#verify_clean ledger
end FormalRV.QParamSpecSys.VerifiedResourceReindex
