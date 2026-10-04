import FormalRV.Examples.GE2021Readout.SurgeryExpansion
import FormalRV.QParamSpecSys.Machine.AncillaPreparation

/-! The actual allocation preparation of one readout iteration. Its two loops stay source
syntax; their expansion is constructed by induction on trips, independently of the caller. -/
namespace FormalRV.Examples.GE2021Readout.PreparationSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000
set_option Elab.async false

def iteration := match Input.readout.body with
  | .forRange _ _ _ _ body => body | _ => .skip
def allocation := match iteration with | .seq first _ => first | _ => .skip
def plus := (MaintenanceSource.findLoop "rv_plus" iteration).get (by rfl)
def batches := (MaintenanceSource.findLoop "rv_prepare_batch" iteration).get (by rfl)
def tail := match iteration with
  | .seq _ (.seq _ (.seq _ rest)) => rest | _ => .skip
def preparation : SysProg := .seq allocation (.seq plus batches)

theorem source_prefix : iteration = .seq allocation (.seq plus (.seq batches tail)) := by rfl
theorem next_is_surgery : ∃ rest, tail = .seq SurgerySource.loop rest := ⟨_, rfl⟩

def allocationOp := match allocation with
  | .op op => op | _ => SurgeryLeaf.op (.requestAncilla (.lit 0)) 0 []
def plusOp := match plus with
  | .forRange _ _ _ _ (.op op) => op | _ => SurgeryLeaf.op (.gate1q 0) 0 []
def batchOp := match batches with
  | .forRange _ _ _ _ (.op op) => op
  | _ => SurgeryLeaf.op (.requestAncilla (.lit 0)) 0 []

sys_trace templates := Lifetimes.flatten
  (.seq (.op allocationOp) (.seq (.op plusOp) (.op batchOp)))
theorem allocation_template : allocationOp = templates[0] := by rfl
theorem plus_template : plusOp = templates[1] := by rfl
theorem batch_template : batchOp = templates[2] := by rfl

theorem allocation_shape : allocation = .op allocationOp := by rfl
theorem plus_shape : plus = .forRange "rv_plus" (.lit 0) (.lit 1) ⟨.lit 40, .ns⟩
    (.op plusOp) := by rfl
theorem batches_shape : batches = .forRange "rv_prepare_batch" (.lit 0) (.lit 7)
    ⟨.lit 400, .ns⟩ (.op batchOp) := by rfl

def scope : List String := ["rv_pabase", "i", "dataBlocks"]
theorem allocation_closed : opClosed (ParameterScope.names scope) allocationOp = true := by
  decide +kernel
theorem plus_closed : opClosed (ParameterScope.names ("rv_plus" :: scope)) plusOp = true := by
  decide +kernel
theorem batch_closed : opClosed (ParameterScope.names ("rv_prepare_batch" :: scope))
    batchOp = true := by decide +kernel

def trip (binder : String) (period : Nat) (op : SysOp) (globals locals : Bindings)
    (epoch i : Nat) := [instantiateOp (((binder, i) :: locals) ++ globals) (epoch + i*period) op]

theorem trips (binder : String) (period : Nat) (op : SysOp)
    (closed : opClosed (ParameterScope.names (binder :: scope)) op = true)
    (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) (indices : List Nat) :
    Trips Input.program.gadgets globals locals active epoch binder 0 period (.op op) indices
      (indices.flatMap (trip binder period op globals locals epoch)) := by
  induction indices with
  | nil => exact .nil
  | cons i rest ih =>
      apply Trips.cons _ ih
      simp only [Nat.zero_add, trip]
      apply Expands.op
      apply ParameterScope.every_operation_payload closed
      exact ScopeBindings.push supplied binder i

def operations (globals locals : Bindings) (epoch : Nat) :=
  [instantiateOp (locals ++ globals) epoch allocationOp] ++
    ((List.range 1).flatMap (trip "rv_plus" 40 plusOp globals locals epoch) ++
      (List.range 7).flatMap (trip "rv_prepare_batch" 400 batchOp globals locals epoch))

theorem source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch preparation
      (operations globals locals epoch) := by
  unfold preparation operations
  apply Expands.seq
  · rw [allocation_shape]
    exact .op (ParameterScope.every_operation_payload allocation_closed supplied)
  · apply Expands.seq
    · rw [plus_shape]
      exact .loop (by rfl) (trips _ _ _ plus_closed _ _ _ _ supplied (List.range 1))
    · rw [batches_shape]
      exact .loop (by rfl) (trips _ _ _ batch_closed _ _ _ _ supplied (List.range 7))

def count (i : Nat) := 8 - (8 - (54 - i*8))
def localOps : List SysOp :=
  [SurgeryLeaf.op (.requestAncilla (.lit 1)) 0 [SurgeryLeaf.anc 0],
    SurgeryLeaf.op (.gate1q 0) 400 [SurgeryLeaf.anc 0]] ++
  (List.range 7).map (fun i ↦ SurgeryLeaf.op (.requestAncilla (.lit (count i)))
    (440 + i*400) [⟨.anc, .lit (i*8+1), some (.lit (i*8+count i)), none⟩])

theorem batch_bandwidth (i : Nat) : MachineContract.ratePerUs (count i) 400 ≤ 20 := by
  have fits := AncillaPreparation.request_fits 54 20 400 i (by decide)
  simpa only [count, DecodeBatching.emitted_size] using fits

theorem last_ready (i : Nat) (legal : i < 7) : 440 + i*400 + 400 ≤ 3240 := by omega

#verify_clean source_prefix
#verify_clean next_is_surgery
#verify_clean allocation_shape
#verify_clean plus_shape
#verify_clean batches_shape
#verify_clean source
#verify_clean batch_bandwidth
#verify_clean last_ready
end FormalRV.Examples.GE2021Readout.PreparationSource
