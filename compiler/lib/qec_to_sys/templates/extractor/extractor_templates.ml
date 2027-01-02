(* The canonical extractor's round units and merges, and how many were read. *)

let extractor_rows = ref 0
let extractor_merges = ref 0

(* the merges of more than four slots, run at their first three *)
let extractor_first_slots = ref 0

let reset () =
  extractor_rows := 0;
  extractor_merges := 0;
  extractor_first_slots := 0

let check_units units certificates =
  extractor_rows := List.fold_left (fun rows c -> rows + Extractor_unit_check.check units c) 0 certificates

let check_merges emitted =
  extractor_first_slots := List.length (List.filter Extractor_merge_check.check emitted);
  extractor_merges := List.length emitted
