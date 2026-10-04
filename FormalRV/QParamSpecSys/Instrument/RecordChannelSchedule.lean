import FormalRV.QParamSpecSys.Instrument.ChannelSchedule
import FormalRV.QParamPPM.Instrument

/-!
Scheduling of selected quantum branches with their classical records. The state and record
updates are the existing instrument state; quantum actions use the existing Kraus semantics.
Local contracts bind record dependence and updates to the actual SysOp footprint. They are
not an interpreter or a claim that arbitrary supplied operators implement an instruction.
The theorem preserves records as well as unnormalized quantum states, uniformly over branches.
Contracts compare supplied selected effects; they do not construct an exhaustive outcome
enumeration. A skipped measuring guard must not be counted once per unused measurement outcome.
-/

namespace FormalRV.QParamSpecSys.RecordChannelSchedule

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.System.SysProg

abbrev Records := FormalRV.QParamPPM.CReg → Nat → Bool
abbrev State (dim : Nat) := FormalRV.QParamPPM.Instrument.State (DensityMat dim)

/-- The system syndrome namespace corresponds to the instrument's internal outcome namespace. -/
def register : CReg → FormalRV.QParamPPM.CReg
  | .c => .c
  | .syndrome => .m

def read (records : Records) (key : Protocol.RecordKey) : Bool :=
  records (register key.1) key.2

def Agree (keys : List Protocol.RecordKey) (left right : Records) : Prop :=
  ∀ key ∈ keys, read left key = read right key

theorem records_ext {left right : Records}
    (equal : ∀ key, read left key = read right key) : left = right := by
  funext reg index
  cases reg with
  | c => exact equal (.c, index)
  | m => exact equal (.syndrome, index)

/-- A branch contract can be exported by an instruction or by a composed gadget region. -/
structure Contract (footprint : List Protocol.RecordKey) (dim : Nat) where
  operators : Records → List (Square dim)
  update : Records → Records
  quantumLocal : ∀ left right,
    Agree footprint left right → operators left = operators right
  recordLocal : ∀ left right,
    Agree footprint left right → Agree footprint (update left) (update right)
  recordFrame : ∀ records key, key ∉ footprint →
    read (update records) key = read records key

/-- The instruction specialization always uses the actual SysOp's footprint. -/
abbrev Local (env : String → Nat) (op : SysOp) (dim : Nat) :=
  Contract (ScheduledResources.recordKeys env op) dim

noncomputable def Contract.run {footprint : List Protocol.RecordKey} {dim : Nat}
    (contract : Contract footprint dim) (state : State dim) : State dim :=
  ⟨krausApply (contract.operators state.records) state.quantum, contract.update state.records⟩

variable {env : String → Nat} {a b : SysOp} {dim : Nat}

theorem update_agrees (left : Local env a dim) (right : Local env b dim)
    (apart : List.Disjoint (ScheduledResources.recordKeys env a)
      (ScheduledResources.recordKeys env b)) (records : Records) :
    Agree (ScheduledResources.recordKeys env a) (right.update records) records := by
  intro key member
  exact right.recordFrame records key (fun other ↦ apart member other)

theorem updates_commute (left : Local env a dim) (right : Local env b dim)
    (apart : List.Disjoint (ScheduledResources.recordKeys env a)
      (ScheduledResources.recordKeys env b)) : Function.Commute left.update right.update := by
  intro records
  apply records_ext
  intro key
  by_cases member : key ∈ ScheduledResources.recordKeys env a
  · have absent : key ∉ ScheduledResources.recordKeys env b := fun other ↦ apart member other
    rw [right.recordFrame _ key absent]
    exact left.recordLocal _ _ (update_agrees left right apart records) key member
  · rw [left.recordFrame _ key member]
    by_cases other : key ∈ ScheduledResources.recordKeys env b
    · exact (right.recordLocal _ _ (update_agrees right left apart.symm records) key other).symm
    · rw [right.recordFrame _ key other, right.recordFrame _ key other,
        left.recordFrame _ key member]

/-- Classical locality discharges guard stability and record-update commutation. -/
theorem run_commute (left : Local env a dim) (right : Local env b dim)
    (apart : List.Disjoint (ScheduledResources.recordKeys env a)
      (ScheduledResources.recordKeys env b))
    (quantum : ∀ records, ∀ A ∈ left.operators records,
      ∀ B ∈ right.operators records, Commute A B) :
    Function.Commute left.run right.run := by
  intro state
  have leftStable := left.quantumLocal _ _ (update_agrees left right apart state.records)
  have rightStable := right.quantumLocal _ _ (update_agrees right left apart.symm state.records)
  have records := updates_commute left right apart state.records
  have physical := KrausCommutation.apply_commute _ _ (quantum state.records) state.quantum
  cases state
  simp only [Contract.run] at *
  rw [leftStable, rightStable, physical, records]

/-- Only actual inversions need quantum proofs; the named-order check supplies record locality. -/
theorem scheduled_inversions {raw : List SysOp} (schedule : IndexedSchedule.Witness env raw)
    (accepted : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (branches : (i : Fin raw.length) → Local env (raw.get i) dim)
    (quantum : ∀ i j, i.val < j.val →
      (schedule.position j).val < (schedule.position i).val →
      ∀ records, ∀ A ∈ (branches i).operators records,
        ∀ B ∈ (branches j).operators records, Commute A B)
    (state : State dim) :
    schedule.order.foldl (fun s i ↦ (branches i).run s) state =
      (List.finRange raw.length).foldl (fun s i ↦ (branches i).run s) state := by
  apply IndexedCommutation.fold_eq_of_inversion_commute
  intro i j before reversed
  exact run_commute (branches i) (branches j)
    (ScheduleIndependence.inverted_records_disjoint schedule accepted i j before reversed)
    (quantum i j before reversed)

/-- The actual named-order check supplies classical separation for every inverted pair. -/
theorem scheduled {raw : List SysOp} (schedule : IndexedSchedule.Witness env raw)
    (accepted : ScheduledResources.preservesNamedOrder env raw schedule = true)
    (branches : (i : Fin raw.length) → Local env (raw.get i) dim)
    (quantum : ∀ i j,
      List.Disjoint (ScheduledResources.quantumKeys env (raw.get i))
        (ScheduledResources.quantumKeys env (raw.get j)) →
      List.Disjoint (ScheduledResources.recordKeys env (raw.get i))
        (ScheduledResources.recordKeys env (raw.get j)) →
      ∀ records, ∀ A ∈ (branches i).operators records,
        ∀ B ∈ (branches j).operators records, Commute A B)
    (state : State dim) :
    schedule.order.foldl (fun s i ↦ (branches i).run s) state =
      (List.finRange raw.length).foldl (fun s i ↦ (branches i).run s) state := by
  apply scheduled_inversions schedule accepted branches
  intro i j before reversed
  obtain ⟨qubits, records⟩ :=
    ScheduleIndependence.inverted_disjoint schedule accepted i j before reversed
  exact quantum i j qubits records

#verify_clean records_ext
#verify_clean update_agrees
#verify_clean updates_commute
#verify_clean run_commute
#verify_clean scheduled_inversions
#verify_clean scheduled

end FormalRV.QParamSpecSys.RecordChannelSchedule
