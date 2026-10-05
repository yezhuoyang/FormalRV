import FormalRV.Compile.System.Physical.SystemNativeSubstitution
import FormalRV.Compile.System.Physical.SystemNativeOrdering

/-! Source execution, canonical materialization and admitted quantum reordering compose.
The linear leaf audit discharges success and substitution; no per-pair matrix computation
or assumed whole-gadget expansion law is required. Resource admission remains separate. -/
namespace FormalRV.Compile.SystemNativeExpansion

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemInstrumentOutcomes

theorem succeeds {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : String → Nat) (ops : List SysOp)
    (accepted : SystemNativeOrdering.audit c env ops = true) :
    ∀ op ∈ ops, SystemInstrumentSequence.Succeeds (SystemNativeInstrument.leaf c env 0 op) := by
  intro op member
  have each : ∃ action, SystemNativeIdentity.read c env op = some action ∧
      SystemNativeOrdering.tied space env op action = true := by
    simpa only [Option.any_eq_true] using List.all_eq_true.mp accepted op member
  obtain ⟨action, found, _⟩ := each
  rw [SystemNativeIdentity.leaf_read, found]
  exact SystemNativeCommutation.succeeds action

theorem materialized {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : String → Nat) (gadgets : List SysGadget)
    (globals : Bindings) (depth fuel : Nat) (enough : depth ≤ fuel)
    (program : SysProg) (raw : List SysOp)
    (expanded : Materialize.materialize depth globals gadgets program = some raw)
    (accepted : SystemNativeOrdering.audit c env raw = true)
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ)) :
    SystemInstrument.execute (SystemNativeInstrument.leaf c) gadgets globals fuel
        (envOf globals) 0 program =
      SystemInstrument.run (SystemNativeInstrument.leaf c) calls env 0 (asProgram raw) :=
  SystemInstrumentExpansion.materialized _ calls env (SystemNativeSubstitution.compatible c env)
    gadgets globals depth fuel enough program raw expanded (succeeds c env raw accepted)

theorem scheduled {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : String → Nat) (gadgets : List SysGadget)
    (globals : Bindings) (depth fuel : Nat) (enough : depth ≤ fuel)
    (program : SysProg) (raw : List SysOp)
    (expanded : Materialize.materialize depth globals gadgets program = some raw)
    (accepted : SystemNativeOrdering.audit c env raw = true)
    (schedule : IndexedSchedule.Witness env raw)
    (named : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : SystemInstrumentQuantum.DensityState (Fin (2 ^ space.width))) :
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf c) calls env 0
      (asProgram (IndexedSchedule.select raw schedule.order)) state) =
    unordered (SystemInstrument.execute (SystemNativeInstrument.leaf c) gadgets globals fuel
      (envOf globals) 0 program state) := by
  rw [materialized c env gadgets globals depth fuel enough program raw expanded accepted calls]
  exact SystemNativeOrdering.scheduled c schedule named accepted calls 0 state

#verify_clean succeeds
#verify_clean materialized
#verify_clean scheduled

end FormalRV.Compile.SystemNativeExpansion
