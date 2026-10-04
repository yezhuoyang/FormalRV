import FormalRV.Compile.System.Physical.SystemLocalMixedIdentity

/-! Gadget-sized mixed ordering checks imply the canonical native ordering audit. The
checker contains no caller width, dense ambient word, or pairwise matrix computation. -/
namespace FormalRV.Compile.SystemLocalMixedOrdering

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemInstrument SystemInstrumentOutcomes SystemLocalMixedIdentity
open SystemInstrumentSequence
set_option autoImplicit false

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

def tied (arena : SystemEncoder.Block n) (env : Environment) (op : SysOp)
    (action : Action n) : Bool :=
  (wires action).all (fun q ↦ (ScheduledResources.quantumKeys env op).contains
    (arena.reg, arena.base + q.val)) &&
  (records env action).all (fun key ↦ (ScheduledResources.recordKeys env op).contains key)

def audit (arena : SystemEncoder.Block n) (env : Environment) (raw : List SysOp) : Bool :=
  raw.all (fun op ↦ (read arena env op).any (tied arena env op))

theorem tied_sound (c : Certificate space arena) (env : Environment) (op : SysOp)
    (action : Action n) (accepted : tied arena env op action = true) :
    SystemMixedOrdering.tied space env op (denote c action) = true := by
  simp only [tied, Bool.and_eq_true] at accepted
  simp only [SystemMixedOrdering.tied, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨denote_valid c action, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro q member
    obtain ⟨localQ, belongs, same⟩ := List.mem_map.mp (denote_wires c action member)
    rw [← same, port_key]
    exact List.all_eq_true.mp accepted.1 localQ belongs
  · rw [denote_records]
    exact accepted.2

/-- The machine-wide check follows by proof, without evaluating its dense representation. -/
theorem audited (c : Certificate space arena) (env : Environment) (raw : List SysOp)
    (accepted : audit arena env raw = true) : SystemMixedOrdering.audit c env raw = true := by
  apply List.all_eq_true.mpr
  intro op member
  have found := List.all_eq_true.mp accepted op member
  simp only [Option.any_eq_true] at found
  obtain ⟨action, parsed, footprint⟩ := found
  rw [read_denote c env op action parsed]
  exact tied_sound c env op action footprint

theorem leaf_succeeds (c : Certificate space arena) (env : Environment) (raw : List SysOp)
    (accepted : audit arena env raw = true) (op : SysOp) (member : op ∈ raw) (offset : Nat) :
    Succeeds (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c) env offset op) := by
  have found := List.all_eq_true.mp accepted op member
  simp only [Option.any_eq_true] at found
  obtain ⟨action, parsed, _⟩ := found
  rw [SystemMixedIdentity.leaf_read, read_denote c env op action parsed]
  exact SystemMixedIdentity.succeeds env _

/-- Reuse the existing order theorem for every input matrix and every measurement outcome. -/
theorem scheduled (c : Certificate space arena) {env : Environment} {raw : List SysOp}
    (schedule : IndexedSchedule.Witness env raw)
    (named : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (accepted : audit arena env raw = true)
    (calls : Calls (AddressedPauliMatrix.Density space.width)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density space.width)) :
    unordered (run (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)) calls env offset
      (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) state) =
    unordered (run (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)) calls env offset
      (Materialize.asProgram raw) state) :=
  SystemMixedOrdering.scheduled c schedule named (audited c env raw accepted) calls offset state

/-- Successful local reads discharge the canonical source-expansion success obligations. -/
theorem materialized (c : Certificate space arena) (later : Environment)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (depth fuel : Nat)
    (enough : depth ≤ fuel) (program : SysProg) (ops : List SysOp)
    (expanded : Materialize.materialize depth globals gadgets program = some ops)
    (accepted : audit arena later ops = true)
    (calls : Calls (AddressedPauliMatrix.Density space.width)) :
    execute (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)) gadgets globals fuel
      (Materialize.envOf globals) 0 program =
    run (SystemFrameNative.leaf space (SystemNativeInstrument.leaf c)) calls later 0
      (Materialize.asProgram ops) :=
  SystemInstrumentExpansion.materialized _ calls later
    (SystemFrameNative.compatible space _ later (SystemNativeSubstitution.compatible c later))
    gadgets globals depth fuel enough program ops expanded
    (fun op member ↦ leaf_succeeds c later ops accepted op member 0)

#verify_clean tied_sound
#verify_clean audited
#verify_clean leaf_succeeds
#verify_clean scheduled
#verify_clean materialized

end FormalRV.Compile.SystemLocalMixedOrdering
