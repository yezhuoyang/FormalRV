open Qec_ast
open Gexpr

type t = { family : string; blocks : idx option }

let family x = x.family
let blocks x = x.blocks

(* The header is printed in normal form and the family as written: `n*2 + 1` and `2*n + 1` are one width. *)
let same_width a b = a = b || fold a = fold b || try Index_equivalence.equal a b with Refused _ -> false

let admit (file : qec_file) =
  let declared =
    List.filter_map
      (function FFam (_, size, name) when name <> "LogicalAncilla" -> Some (name, size) | _ -> None)
      file.prog_formals
  in
  match declared with
  | [] -> Ok { family = "LogicData"; blocks = file.prog_q }
  | [ (family, size) ] -> (
      match file.prog_q with
      | Some header when not (same_width header size) ->
          Error
            (Printf.sprintf
               "data capacity: program header `%s` disagrees with typed family `%s[%s]`; maintenance and \
                physical totals require one data-register width"
               (pp header) family (pp size))
      | _ -> Ok { family; blocks = Some size })
  | _ -> Error "data capacity: multiple typed data families would alias the system data register"
