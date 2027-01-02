(* How the check `cover-overlap` answers: a refusal, and the counts of its report. *)

exception Overlap of string

let fail fmt = Printf.ksprintf (fun s -> raise (Overlap s)) fmt
let covers = ref 0
let units_with_covers = ref 0
let together = ref 0 (* pairs that may be alive at once and share no qubit *)

let reset () =
  covers := 0;
  units_with_covers := 0;
  together := 0
