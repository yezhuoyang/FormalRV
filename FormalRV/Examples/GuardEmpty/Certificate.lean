import FormalRV.Compile.System.Physical.SystemGuardOptional
import FormalRV.Compile.System.Physical.SystemDecode
import FormalRV.Examples.GuardEmpty.n_source
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Real R2 helper output with a symbolic empty selector, a retained guard, overlapping
read groups and two machine latencies. The quantum boundary theorem is universal in n;
the canonical resource certificates below certify the explicit witness n = 2 paths. -/
namespace FormalRV.Examples.GuardEmpty.Certificate

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
open FormalRV.QEC.Parametric
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_def input from "FormalRV/Examples/GuardEmpty/n.sysprog"

def arena : SystemEncoder.Block 1 := ⟨.data, 0⟩
def env (n : Nat) : Environment := fun key ↦ if key = "n" then n else 0
def selectors : List SystemSelectors.Selector := match GuardEmpty.n.source with
  | .guard selectors _ => selectors
  | _ => []
def boundary : SysProg := match input.body with
  | .seq _ (.seq _ (.seq _ (.seq _ rest))) => rest
  | _ => .skip
def dynamic : RecordBand := ⟨.sub (.lit 1) (.var "n"), .sub (.var "n") (.lit 1), .c⟩
def fixed : SysOp := SystemGuardRead.operation [⟨.lit 1, .lit 1, .c⟩] ⟨.lit 5000, .ns⟩
def readLoop : SysProg := SystemGuardOptional.optional "rv_guard_read_present" (.var "n")
  dynamic ⟨.lit 5000, .ns⟩
def groups : List RecordBand := [dynamic, ⟨.lit 1, .lit 1, .c⟩]
def childOp : SysOp :=
  {kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 6500, .ns⟩,
    reads := [⟨.lit 2, .lit 2, .c⟩]}

theorem boundary_shape : boundary =
    .seq (.op fixed) (.seq readLoop (.guard groups (.op childOp))) := rfl

theorem source_groups (n : Nat) : SystemSelectors.expectedGroups (env n) none selectors =
    some [SystemSelectors.rangeKeys .c 0 n, [(.c, 1)]] := by
  simp [SystemSelectors.expectedGroups, selectors, GuardEmpty.n.source,
    SystemSelectors.sourceKeys, SystemSelectors.register, nexpr_eval, env,
    SystemSelectors.rangeKeys]

theorem dynamic_keys (n : Nat) : Protocol.bandKeys (env n) dynamic =
    SystemSelectors.rangeKeys .c 0 n := by
  simpa [SystemSelectors.encode, Protocol.bandKeys, RecordBand.lenOf, nexpr_eval,
    dynamic, env] using SystemSelectors.encode_keys (env n) .c (.lit 0) (.var "n")

theorem source_linked (n : Nat) : SystemSelectors.check (env n) none selectors groups = true := by
  apply beq_iff_eq.mpr
  rw [source_groups]
  simp only [groups, List.map_cons, List.map_nil, dynamic_keys]
  rfl

theorem optional_identity (n offset : Nat) (calls : Calls (Matrix (Fin 8) (Fin 8) ℂ))
    (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls (env n) offset readLoop state =
      .ok [state] := by
  apply SystemGuardOptional.identity arena (by decide +kernel) (env n)
    "rv_guard_read_present" (.var "n") dynamic ⟨.lit 5000, .ns⟩ _ calls offset state
  intro positive
  simpa [Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    dynamic, SystemSelectors.encode, nexpr_eval, SystemInstrument.bind, env] using
    SystemGuardOptional.encoded_valid (env n) .c (.lit 0) (.var "n") positive

/-- Every matrix and record state executes the original grouped source predicate. The caller
can separately replace the child using its own source-linked local correctness theorem. -/
theorem boundary_execution (n offset : Nat) (calls : Calls (Matrix (Fin 8) (Fin 8) ℂ))
    (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls (env n) offset boundary state =
      if SystemSelectors.observed state.records [SystemSelectors.rangeKeys .c 0 n, [(.c, 1)]] then
        run (SystemPhysicalInstrument.leaf arena) calls (env n) offset (.op childOp) state
      else .ok [state] := by
  rw [boundary_shape]
  rw [SystemGuardOptional.prepend_identity (SystemPhysicalInstrument.leaf arena) calls
    (env n) offset (.op fixed) _ state
    (SystemGuardRead.identity arena (env n) [⟨.lit 1, .lit 1, .c⟩] ⟨.lit 5000, .ns⟩
      (by decide +kernel)
      (by rfl) offset state)]
  rw [SystemGuardOptional.prepend_identity (SystemPhysicalInstrument.leaf arena) calls
    (env n) offset readLoop _ state
    (optional_identity n offset calls state)]
  exact SystemSelectors.checked_guard (env n) none selectors groups _ (source_linked n)
    (source_groups n) _ calls offset (.op childOp) state

theorem empty_stays_false (offset : Nat) (calls : Calls (Matrix (Fin 8) (Fin 8) ℂ))
    (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls (env 0) offset boundary state =
      .ok [state] := by
  rw [boundary_execution]
  rfl

theorem child_source_linked (n : Nat) : SystemDecode.checkStatement arena (env n)
    (match GuardEmpty.n.source with | .guard _ (.stmt s) => s | _ => .release) childOp = true := by
  rfl

theorem child_succeeds (n offset : Nat) (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    SystemPhysicalInstrument.leaf arena (env n) offset childOp state = .ok [state] :=
  SystemDecode.checked_execution arena (env n) (.lit 1) .cRec ⟨.lit 2, .lit 3⟩
    childOp (child_source_linked n) offset state

#verify_clean boundary_shape
#verify_clean source_groups
#verify_clean dynamic_keys
#verify_clean source_linked
#verify_clean optional_identity
#verify_clean boundary_execution
#verify_clean empty_stays_false
#verify_clean child_source_linked
#verify_clean child_succeeds

namespace SlowTaken
sys_certify_scheduled_resources from "FormalRV/Examples/GuardEmpty/n_taken.sysprog"
end SlowTaken
namespace SlowSkipped
sys_certify_scheduled_resources from "FormalRV/Examples/GuardEmpty/n_skipped.sysprog"
end SlowSkipped
namespace FastTaken
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardEmpty/rv_guard_read_present_taken.sysprog"
end FastTaken
namespace FastSkipped
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardEmpty/rv_guard_read_present_skipped.sysprog"
end FastSkipped

theorem hand_resources :
    TextResourceAudit.ScheduledMatches SlowTaken.certificate 3 8500 ∧
    TextResourceAudit.ScheduledMatches SlowSkipped.certificate 3 6500 ∧
    TextResourceAudit.ScheduledMatches FastTaken.certificate 3 7500 ∧
    TextResourceAudit.ScheduledMatches FastSkipped.certificate 3 5500 := by decide +kernel

theorem repeated_bits_are_charged :
    MachineContract.check FastSkipped.timing FastSkipped.program.env
      { FastSkipped.supply with classicalBitsPerUs := 5 } 3 FastSkipped.ops = false ∧
    MachineContract.check SlowSkipped.timing SlowSkipped.program.env
      { SlowSkipped.supply with classicalBitsPerUs := 2 } 3 SlowSkipped.ops = false := by
  decide +kernel

#verify_clean hand_resources
#verify_clean repeated_bits_are_charged

end FormalRV.Examples.GuardEmpty.Certificate
