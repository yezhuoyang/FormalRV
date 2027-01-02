(* The .qec reader: what a statement can name, and the merge that is open where it stands. *)

open Qec_ast
open Qec_text_operands

type t = {
  families : formal list;  (** the formals of the gadget or program *)
  templates : (string * (string * int)) list;  (** canonical templates: name, base code, operands *)
  codes : Code.block list;  (** the declared codes *)
  mutable merge : (merged_blk * ltarget) option;
      (** the open merge of this block of statements. A merge is local to its straight-line block, one at a
          time; crossing a loop, a guard or a call would need a separate protocol. *)
}

let no_open_merge (scope : t) message = if scope.merge <> None then bad message

(* The code of a data family, when its code is declared. *)
let declared_code (scope : t) (family : string) : Code.block option =
  let code =
    List.find_map (function FFam (ty, _, f) when f = family -> Some ty | _ -> None) scope.families
  in
  Option.bind code (fun ty -> List.find_opt (fun (c : Code.block) -> c.Code.name = ty) scope.codes)

(* `proved` or `required`: who owes the proof that the factors commute, or are distinct *)
let commuting = function
  | "proved" -> true
  | "required" -> false
  | _ -> bad "expected commuting=proved or commuting=required"

(* `FAMILY[index]`, a whole block *)
let block_address ~(expected : string) (s : string) : string * Gexpr.idx =
  let family, (index, tail) = named_group s in
  if tail <> "" then bad expected;
  (family, expr index)

(* `SYSTEM NAME` or `TEMPLATE NAME`, the left side of a binding *)
let binding ~(expected : string) (s : string) : string * string =
  match Machine_decl.words s with [ kind; name ] -> (identifier kind, identifier name) | _ -> bad expected

(* The items of a list, and the family `ALL v from LO to HI . ITEM` that can close it. *)
let with_family ~(misplaced : string) (items : string list) :
    string list * (string * Gexpr.idx * Gexpr.idx * string) option =
  let is_family = prefix "ALL " in
  let plain, family =
    match List.rev items with
    | last :: rest when is_family last ->
        let head, item = pair " . " (drop 4 last) in
        let v, range = pair " from " head in
        let lo, hi = pair " to " range in
        (List.rev rest, Some (identifier (trim v), expr lo, expr hi, item))
    | _ -> (items, None)
  in
  if List.exists is_family plain then bad misplaced;
  (plain, family)
