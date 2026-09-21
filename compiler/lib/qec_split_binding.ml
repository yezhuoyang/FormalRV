(* A named split returns the exact source product of the active merge. Numerical alias
   reasoning is deliberately not performed at this ownership boundary. *)
open Qec_ast

let validate ~last_name ~last_parents = function
  | None -> Ok () (* The standalone circuit API has an implicit active merge. *)
  | Some site ->
      if last_name <> Some site.sblk then
        Error ("split `" ^ site.sblk ^ "` does not name the active merge")
      else if last_parents <> Some site.yields then
        Error "split yields do not match the active merge's source operands"
      else Ok ()
