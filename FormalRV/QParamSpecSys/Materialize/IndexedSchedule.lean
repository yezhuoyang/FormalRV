import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# Indexed ordering of a materialized operation list

This module defines an indexed ordering of one exact, already materialized operation list: `select`,
the `Witness` (with `Witness.ops_perm`, `Witness.position`, `Witness.idEquiv`), the stream predicate
`RespectsStream` and the reader `read` (`read_order`); the `Controls` namespace checks acceptances and
refusals. Original IDs survive even when two operations are syntactically identical. A witness selects
every ID exactly once and requires chronological starts.

## Scope

Neither condition establishes quantum, record, route or lifetime legality; those are separate evidence
over the selected operations. Callers must justify the predicates supplied to `RespectsStream`, since
arbitrary stream labels cannot establish independence. No operation, timestamp, duration or resource is
rewritten.
-/

namespace FormalRV.QParamSpecSys.IndexedSchedule

open FormalRV.System.SysProg

def select (raw : List SysOp) (order : List (Fin raw.length)) : List SysOp :=
  order.map raw.get

theorem select_length (raw : List SysOp) (order : List (Fin raw.length)) :
    (select raw order).length = order.length :=
  List.length_map raw.get

structure Witness (env : String → Nat) (raw : List SysOp) where
  order : List (Fin raw.length)
  complete : order.Perm (List.finRange raw.length)
  chronological : (select raw order).Pairwise
    (fun a b => Time.toNs env a.startAt ≤ Time.toNs env b.startAt)

namespace Witness

variable {env : String → Nat} {raw : List SysOp}

theorem order_length (w : Witness env raw) : w.order.length = raw.length := by
  simpa using! w.complete.length_eq

theorem ids_nodup (w : Witness env raw) : w.order.Nodup :=
  w.complete.nodup_iff.mpr (List.nodup_finRange raw.length)

theorem id_mem (w : Witness env raw) (originalID : Fin raw.length) :
    originalID ∈ w.order :=
  w.complete.mem_iff.mpr (List.mem_finRange originalID)

/-- Exact operations, including their multiplicities, are preserved by selection. -/
theorem ops_perm (w : Witness env raw) : (select raw w.order).Perm raw := by
  simpa only [select, List.map_get_finRange] using! w.complete.map raw.get

theorem operation_count (w : Witness env raw) (test : SysOp → Bool) :
    (select raw w.order).countP test = raw.countP test :=
  w.ops_perm.countP_eq test

/-- The unique scheduled position of an immutable original ID. -/
def position (w : Witness env raw) (originalID : Fin raw.length) : Fin w.order.length :=
  ⟨w.order.idxOf originalID, List.idxOf_lt_length_of_mem (w.id_mem originalID)⟩

theorem get_position (w : Witness env raw) (originalID : Fin raw.length) :
    w.order.get (w.position originalID) = originalID := by
  exact List.idxOf_get (w.position originalID).isLt

theorem position_get (w : Witness env raw) (i : Fin w.order.length) :
    w.position (w.order.get i) = i := by
  apply Fin.ext
  exact w.ids_nodup.idxOf_getElem i.val i.isLt

/-- Transport an original ID to a scheduled position and back without identifying equal ops. -/
def idEquiv (w : Witness env raw) : Fin w.order.length ≃ Fin raw.length where
  toFun := w.order.get
  invFun := w.position
  left_inv := w.position_get
  right_inv := w.get_position

end Witness

theorem lookup_transport {raw : List SysOp} {order : List (Fin raw.length)}
    {index : Nat} {originalID : Fin raw.length} (found : order[index]? = some originalID) :
    (select raw order)[index]? = some (raw.get originalID) := by
  simp only [select, List.getElem?_map, found, Option.map_some]

theorem Witness.position_lookup {env : String → Nat} {raw : List SysOp}
    (w : Witness env raw) (originalID : Fin raw.length) :
    (select raw w.order)[(w.position originalID).val]? = some (raw.get originalID) := by
  apply lookup_transport
  rw [List.getElem?_eq_getElem (w.position originalID).isLt]
  exact congrArg some (w.get_position originalID)

def projectIds {n : Nat} (keep : Fin n → Bool) (ids : List (Fin n)) : List (Fin n) :=
  ids.filter keep

/-- A caller-specified stream retains its exact original ID order. -/
def RespectsStream {env : String → Nat} {raw : List SysOp}
    (w : Witness env raw) (keep : Fin raw.length → Bool) : Prop :=
  projectIds keep w.order = projectIds keep (List.finRange raw.length)

instance {env : String → Nat} {raw : List SysOp}
    (w : Witness env raw) (keep : Fin raw.length → Bool) : Decidable (RespectsStream w keep) :=
  inferInstanceAs (Decidable (projectIds keep w.order =
    projectIds keep (List.finRange raw.length)))

theorem project_sublist (raw : List SysOp) (order : List (Fin raw.length))
    (keep : Fin raw.length → Bool) :
    (select raw (projectIds keep order)).Sublist (select raw order) :=
  List.Sublist.map raw.get List.filter_sublist

/-- Membership and multiplicity alone hold for every stream; their order needs extra evidence. -/
theorem Witness.project_perm {env : String → Nat} {raw : List SysOp}
    (w : Witness env raw) (keep : Fin raw.length → Bool) :
    (projectIds keep w.order).Perm (projectIds keep (List.finRange raw.length)) :=
  w.complete.filter keep

theorem Witness.stream_selected_eq {env : String → Nat} {raw : List SysOp}
    (w : Witness env raw) (keep : Fin raw.length → Bool) (preserved : RespectsStream w keep) :
    select raw (projectIds keep w.order) =
      select raw (projectIds keep (List.finRange raw.length)) :=
  congrArg (select raw) preserved

theorem Witness.project_chronological {env : String → Nat} {raw : List SysOp}
    (w : Witness env raw) (keep : Fin raw.length → Bool) :
    (select raw (projectIds keep w.order)).Pairwise
      (fun a b => Time.toNs env a.startAt ≤ Time.toNs env b.startAt) :=
  List.Pairwise.sublist (project_sublist raw w.order keep) w.chronological

/-- Conversion fails at any out-of-range ID, before testing completeness or chronology. -/
def indexIds (size : Nat) (order : List Nat) : Option (List (Fin size)) :=
  order.mapM (fun originalID =>
    if bounded : originalID < size then some ⟨originalID, bounded⟩ else none)

theorem indexIds_values {size : Nat} {order : List Nat} {ids : List (Fin size)}
    (converted : indexIds size order = some ids) : ids.map Fin.val = order := by
  induction order generalizing ids with
  | nil =>
      simp [indexIds] at converted
      subst ids
      rfl
  | cons first rest ih =>
      simp only [indexIds, List.mapM_cons] at converted
      split at converted
      next bounded =>
        simp only [Option.bind_eq_bind, Option.bind_some] at converted
        change (indexIds size rest).bind
          (fun tailIds => some (⟨first, bounded⟩ :: tailIds)) = some ids at converted
        cases tail : indexIds size rest with
        | none => simp [tail] at converted
        | some tailIds =>
            have equal : ⟨first, bounded⟩ :: tailIds = ids := by
              simpa [tail] using! converted
            subst ids
            simp only [List.map_cons]
            rw [ih tail]
      next unbounded => simp at converted

/-- Check one supplied order. There is no sorting or inference of dependency constraints. -/
def read (env : String → Nat) (raw : List SysOp) (order : List Nat) :
    Option (Witness env raw) := do
  let ids ← indexIds raw.length order
  if complete : ids.Perm (List.finRange raw.length) then
    if chronological : (select raw ids).Pairwise
        (fun a b => Time.toNs env a.startAt ≤ Time.toNs env b.startAt) then
      some ⟨ids, complete, chronological⟩
    else none
  else none

/-- The executable reader uses exactly the supplied IDs, in their supplied order. -/
theorem read_order {env : String → Nat} {raw : List SysOp} {order : List Nat}
    {w : Witness env raw} (accepted : read env raw order = some w) :
    w.order.map Fin.val = order := by
  unfold read at accepted
  cases converted : indexIds raw.length order with
  | none => simp [converted] at accepted
  | some ids =>
      simp only [converted, Option.bind_eq_bind, Option.bind_some] at accepted
      split at accepted
      next complete =>
        split at accepted
        next chronological =>
          injection accepted with equal
          subst w
          exact indexIds_values converted
        next => simp at accepted
      next => simp at accepted

namespace Controls

private def env : String → Nat := fun _ => 0

private def opAt (ns : Nat) : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [], startAt := ⟨.lit ns, .ns⟩ }

theorem accepts_empty : (read env [] []).isSome = true := by decide +kernel

theorem accepts_chronological_reorder :
    (read env [opAt 2, opAt 1] [1, 0]).isSome = true := by decide +kernel

theorem refuses_decreasing_starts :
    (read env [opAt 2, opAt 1] [0, 1]).isNone = true := by decide +kernel

theorem refuses_duplicate_id :
    (read env [opAt 0, opAt 0] [0, 0]).isNone = true := by decide +kernel

theorem refuses_omitted_id :
    (read env [opAt 0, opAt 0] [0]).isNone = true := by decide +kernel

theorem refuses_out_of_range_id :
    (read env [opAt 0, opAt 0] [0, 2]).isNone = true := by decide +kernel

theorem accepts_distinct_ids_for_identical_ops :
    (read env [opAt 0, opAt 0] [1, 0]).isSome = true := by decide +kernel

/-- Equal timestamps and equal operations still do not imply original stream order. -/
theorem detects_reversed_equal_time_stream :
    (read env [opAt 0, opAt 0] [1, 0]).map
      (fun w => decide (RespectsStream w (fun _ => true))) = some false := by decide +kernel

end Controls

#verify_clean select_length
#verify_clean Witness.order_length
#verify_clean Witness.ids_nodup
#verify_clean Witness.id_mem
#verify_clean Witness.ops_perm
#verify_clean Witness.operation_count
#verify_clean Witness.get_position
#verify_clean Witness.position_get
#verify_clean lookup_transport
#verify_clean Witness.position_lookup
#verify_clean project_sublist
#verify_clean Witness.project_perm
#verify_clean Witness.stream_selected_eq
#verify_clean Witness.project_chronological
#verify_clean indexIds_values
#verify_clean read_order
#verify_clean Controls.accepts_empty
#verify_clean Controls.accepts_chronological_reorder
#verify_clean Controls.refuses_decreasing_starts
#verify_clean Controls.refuses_duplicate_id
#verify_clean Controls.refuses_omitted_id
#verify_clean Controls.refuses_out_of_range_id
#verify_clean Controls.accepts_distinct_ids_for_identical_ops
#verify_clean Controls.detects_reversed_equal_time_stream

end FormalRV.QParamSpecSys.IndexedSchedule
