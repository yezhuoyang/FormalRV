(* `point-checks`: a claim about a unit's formals, decided by its value at every call that the
   program makes at the parameter point (the instances of Sysc_box). *)
open Gexpr

(* each unit's environments, one for each instance that is called *)
let environments : (string -> Sysc_box.env list) ref = ref (fun _ -> [])
let reset () = environments := fun _ -> []

(* the most values of the formals that one instance is asked for *)
let limit = 4096

(** [holds] at every value that the unit's instances give the variables of [reads]. An unknown variable, an
    unbounded one and more than [limit] values are not decided: false. *)
let every (unit_name : string) ~(reads : idx list) (holds : (string * int) list -> bool) : bool =
  let names = List.sort_uniq compare (List.concat_map Sysc_ir.expr_vars reads) in
  let rec each values = function
    | [] -> holds values
    | (v, first, last) :: rest ->
        List.for_all (fun k -> each ((v, first + k) :: values) rest) (List.init (last - first + 1) Fun.id)
  in
  let at_instance env =
    let ranges =
      List.map
        (fun v ->
          match List.assoc v env with first, Some last -> (v, first, last) | _, None -> raise Not_found)
        names
    in
    let count =
      List.fold_left
        (fun n (_, first, last) -> min (limit + 1) (n * min (limit + 1) (last - first + 1)))
        1 ranges
    in
    count <= limit && each [] ranges
  in
  match !environments unit_name with
  | [] -> false
  | instances -> (
      try List.for_all at_instance instances
      with Not_found | Index_range.Unknown | Refused _ | Invalid_argument _ -> false)
