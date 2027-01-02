(* The faults that the controls of test/qec_to_sys/extractor_merge.ml plant with SYSC_EXTRACTOR_PLANT, to show that
   the checks refuse them. *)

type t =
  | Wrong_cell (* 1: a guarded gate under the wrong cell in the unit read *)
  | Flipped_cell (* 2: the merge run with one guard cell flipped *)
  | No_corrections (* 3: the merge run without the split's corrections *)

let planted (fault : t) =
  match Sys.getenv_opt "SYSC_EXTRACTOR_PLANT" with
  | Some "1" -> fault = Wrong_cell
  | Some "2" -> fault = Flipped_cell
  | Some "3" -> fault = No_corrections
  | _ -> false
