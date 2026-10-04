import FormalRV.QParamSpecSys.Instrument.RecordChannelPrimitives

/-! Local record/quantum contracts compose without inspecting child implementations. Their
selected Kraus families compose through the established Kraus rule, and the exported record
footprint is the union of child footprints. Temporal and physical reservations remain separate. -/

namespace FormalRV.QParamSpecSys.RecordChannelComposition

open FormalRV.Framework FormalRV.QParamSpec.Hoare
open RecordChannelSchedule

variable {leftKeys rightKeys keys : List Protocol.RecordKey} {dim : Nat}

/-- Timing-only changes reuse a branch contract when the actual record footprint is unchanged. -/
def reframe (body : Contract leftKeys dim) (same : leftKeys = rightKeys) : Contract rightKeys dim :=
  same ▸ body

theorem reframe_operators (body : Contract leftKeys dim) (same : leftKeys = rightKeys) :
    (reframe body same).operators = body.operators := by
  cases same
  rfl

theorem reframe_run (body : Contract leftKeys dim) (same : leftKeys = rightKeys)
    (state : State dim) :
    (reframe body same).run state = body.run state := by
  cases same
  rfl

theorem agrees_on_subset {left right : Records} (same : Agree keys left right)
    (subset : leftKeys ⊆ keys) : Agree leftKeys left right :=
  fun key member ↦ same key (subset member)

/-- Outside its local footprint a child preserves incoming record agreement. -/
theorem update_agreement (body : Contract leftKeys dim) (subset : leftKeys ⊆ keys)
    {left right : Records} (same : Agree keys left right) :
    Agree keys (body.update left) (body.update right) := by
  intro key member
  by_cases inside : key ∈ leftKeys
  · exact body.recordLocal left right (agrees_on_subset same subset) key inside
  · rw [body.recordFrame left key inside, body.recordFrame right key inside]
    exact same key member

noncomputable def compose (left : Contract leftKeys dim) (right : Contract rightKeys dim) :
    Contract (leftKeys ++ rightKeys) dim where
  operators := fun records ↦ (right.operators (left.update records)).flatMap
    (fun B ↦ (left.operators records).map (fun A ↦ B * A))
  update := fun records ↦ right.update (left.update records)
  quantumLocal := by
    intro a b same
    have leftSame := left.quantumLocal a b
      (agrees_on_subset same (fun _ h ↦ List.mem_append_left _ h))
    have afterLeft := update_agreement left (fun _ h ↦ List.mem_append_left _ h) same
    have rightSame := right.quantumLocal _ _
      (agrees_on_subset afterLeft (fun _ h ↦ List.mem_append_right _ h))
    rw [leftSame, rightSame]
  recordLocal := by
    intro a b same
    exact update_agreement right (fun _ h ↦ List.mem_append_right _ h)
      (update_agreement left (fun _ h ↦ List.mem_append_left _ h) same)
  recordFrame := by
    intro records key absent
    rw [right.recordFrame _ key (fun h ↦ absent (List.mem_append_right _ h)),
      left.recordFrame _ key (fun h ↦ absent (List.mem_append_left _ h))]

/-- Both the complete selected quantum channel and all records equal sequential child execution. -/
theorem compose_run (left : Contract leftKeys dim) (right : Contract rightKeys dim)
    (state : State dim) : (compose left right).run state = right.run (left.run state) := by
  simp only [Contract.run, compose, krausApply_flatMap]

#verify_clean agrees_on_subset
#verify_clean reframe
#verify_clean reframe_operators
#verify_clean reframe_run
#verify_clean update_agreement
#verify_clean compose
#verify_clean compose_run

end FormalRV.QParamSpecSys.RecordChannelComposition
