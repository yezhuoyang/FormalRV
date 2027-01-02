(** What a lowering to `.qec` dropped.

    A drop that is not counted is the defect. Every rule either produces a statement, or raises a named error,
    or increments a named field here. There is no fourth outcome and no catch-all arm anywhere in the walk.

    The loss fields must be zero. Historical handled-case counters remain for diagnostics and are
    distinguished by [lost]; they are not losses. *)

type t = {
  mixed_axis : int; (* handled mixed-axis merges; all factors retained *)
  axis_erased : int; (* a 1-factor read: Extract carries no axis *)
  outcome_slot : int; (* the destination slot of a `meas` *)
  cond_merged : int; (* a `when` encoded exactly as a condMerge *)
  cond_flattened : int; (* A9a — emitted unconditionally *)
  magic_site_erased : int;
  (* `magic` carries no destination *)
  (* A merge factor naming an ancilla slot no `prepare` brought online.  Not a
     dropped detail like the others - a defect in the source, surfaced here
     because this is the record every run already prints. *)
  anc_unprepared : int;
  y_prep_unfreed : int;
  (* a |Y+> alloc with no matching free *)
  (* Must be 0 with `PrepState` — counts an arm that drops the species of a
     logical preparation.  Kept as a column for the same reason `frame_p` is: a
     drop that stops being counted is a drop nobody notices coming back. *)
  prep_state_erased : int;
  rot_detail : int; (* a ppmRot's angle, axis and synthesis band *)
  frame_p : int; (* A4d — must be 0 with the Frame arm *)
  frame_c : int;
}

let zero =
  {
    mixed_axis = 0;
    axis_erased = 0;
    outcome_slot = 0;
    cond_merged = 0;
    cond_flattened = 0;
    magic_site_erased = 0;
    anc_unprepared = 0;
    y_prep_unfreed = 0;
    prep_state_erased = 0;
    rot_detail = 0;
    frame_p = 0;
    frame_c = 0;
  }

let add a b =
  {
    mixed_axis = a.mixed_axis + b.mixed_axis;
    axis_erased = a.axis_erased + b.axis_erased;
    outcome_slot = a.outcome_slot + b.outcome_slot;
    cond_merged = a.cond_merged + b.cond_merged;
    cond_flattened = a.cond_flattened + b.cond_flattened;
    anc_unprepared = a.anc_unprepared + b.anc_unprepared;
    magic_site_erased = a.magic_site_erased + b.magic_site_erased;
    y_prep_unfreed = a.y_prep_unfreed + b.y_prep_unfreed;
    prep_state_erased = a.prep_state_erased + b.prep_state_erased;
    rot_detail = a.rot_detail + b.rot_detail;
    frame_p = a.frame_p + b.frame_p;
    frame_c = a.frame_c + b.frame_c;
  }

(** Information loss, excluding the handled-case counters [mixed_axis] and [cond_merged]. Mixed factors
    survive in the canonical product target; known noncommuting aliases are refused by
    [Measurement_lowering.check_pauli_factors]. *)
let lost (d : t) : int =
  d.axis_erased + d.outcome_slot + d.cond_flattened + d.magic_site_erased + d.y_prep_unfreed
  + d.prep_state_erased + d.rot_detail + d.frame_p + d.frame_c

let report (d : t) : string =
  Printf.sprintf
    "mixedAxis=%d axisErased=%d outcomeSlot=%d condMerged=%d condFlattened=%d magicSiteErased=%d \
     ancUnprepared=%d yPrepUnfreed=%d prepStateErased=%d rotDetail=%d frameP=%d frameC=%d  (lost=%d)"
    d.mixed_axis d.axis_erased d.outcome_slot d.cond_merged d.cond_flattened d.magic_site_erased
    d.anc_unprepared d.y_prep_unfreed d.prep_state_erased d.rot_detail d.frame_p d.frame_c (lost d)
