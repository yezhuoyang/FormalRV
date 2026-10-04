import FormalRV.QParamSpecSys.Instrument.RecordChannelSchedule

/-! Local record contracts for constant channels, retained writes and atomic runtime guards.
The same selected-outcome assignments determine quantum operators and their recorded values.
An atomic guard reads its predicate once; this does not flatten a multi-instruction guard. -/

namespace FormalRV.QParamSpecSys.RecordChannelPrimitives

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.System.SysProg
open RecordChannelSchedule

def write (records : Records) (key : Protocol.RecordKey) (value : Bool) : Records :=
  (FormalRV.QParamPPM.Instrument.State.write ⟨(), records⟩ (register key.1) key.2 value).records

theorem read_write (records : Records) (key other : Protocol.RecordKey) (value : Bool) :
    read (write records key value) other = if other = key then value else read records other := by
  rcases key with ⟨reg, index⟩
  rcases other with ⟨other, offset⟩
  cases reg <;> cases other <;>
    simp [RecordChannelSchedule.read, write, register, FormalRV.QParamPPM.Instrument.State.write]

variable {env : String → Nat} {op : SysOp} {dim : Nat}

theorem read_member {key : Protocol.RecordKey} (present : key ∈ Protocol.recordKeys env op.reads) :
    key ∈ ScheduledResources.recordKeys env op := by
  change key ∈ (op.reads ++ op.writes).flatMap _
  rw [List.flatMap_append]
  exact List.mem_append_left _ present

theorem write_member {key : Protocol.RecordKey}
    (present : key ∈ Protocol.recordKeys env op.writes) :
    key ∈ ScheduledResources.recordKeys env op := by
  change key ∈ (op.reads ++ op.writes).flatMap _
  rw [List.flatMap_append]
  exact List.mem_append_right _ present

def constant (operators : List (Square dim)) : Local env op dim where
  operators := fun _ ↦ operators
  update := id
  quantumLocal := fun _ _ _ ↦ rfl
  recordLocal := fun _ _ same ↦ same
  recordFrame := fun _ _ _ ↦ rfl

theorem identity_run (state : State dim) : (constant (env := env) (op := op) [1]).run state =
    state := by
  cases state
  simp [constant, Contract.run, krausApply]

def recorded (operators : List (Square dim)) (key : Protocol.RecordKey) (value : Bool)
    (present : key ∈ Protocol.recordKeys env op.writes) : Local env op dim where
  operators := fun _ ↦ operators
  update := fun records ↦ write records key value
  quantumLocal := fun _ _ _ ↦ rfl
  recordLocal := by
    intro left right same other member
    rw [read_write, read_write]
    split
    · rfl
    · exact same other member
  recordFrame := by
    intro records other absent
    rw [read_write, if_neg (by intro equal; exact absent (equal ▸ write_member present))]

def conditional (body : Local env op dim) (predicate : Records → Bool)
    (depends : ∀ left right, Agree (ScheduledResources.recordKeys env op) left right →
      predicate left = predicate right) : Local env op dim where
  operators := fun records ↦ if predicate records then body.operators records else [1]
  update := fun records ↦ if predicate records then body.update records else records
  quantumLocal := by
    intro left right same
    rw [depends left right same, body.quantumLocal left right same]
  recordLocal := by
    intro left right same
    rw [depends left right same]
    split
    · exact body.recordLocal left right same
    · exact same
  recordFrame := by
    intro records key absent
    split
    · exact body.recordFrame records key absent
    · rfl

theorem conditional_run (body : Local env op dim) (predicate : Records → Bool)
    (depends : ∀ left right, Agree (ScheduledResources.recordKeys env op) left right →
      predicate left = predicate right) (state : State dim) :
    (conditional body predicate depends).run state =
      if predicate state.records then body.run state else state := by
  cases state
  simp only [Contract.run, conditional]
  split <;> simp_all [krausApply]

/-- A single actual named record provides the predicate-locality proof automatically. -/
def guarded (body : Local env op dim) (key : Protocol.RecordKey)
    (present : key ∈ Protocol.recordKeys env op.reads) : Local env op dim :=
  conditional body (fun records ↦ read records key)
    (fun _ _ same ↦ same key (read_member present))

theorem recorded_run (operators : List (Square dim)) (key : Protocol.RecordKey) (value : Bool)
    (present : key ∈ Protocol.recordKeys env op.writes) (state : State dim) :
    (recorded operators key value present).run state =
      { state.write (register key.1) key.2 value with
        quantum := krausApply operators state.quantum } :=
  rfl

#verify_clean read_write
#verify_clean read_member
#verify_clean write_member
#verify_clean constant
#verify_clean identity_run
#verify_clean recorded
#verify_clean conditional
#verify_clean conditional_run
#verify_clean guarded
#verify_clean recorded_run

end FormalRV.QParamSpecSys.RecordChannelPrimitives
