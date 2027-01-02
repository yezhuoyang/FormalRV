(* How the wires and the calls of a gadget read its formals: the shapes its candidate facts are made from. *)
open Gexpr
open Qppm_ast
module D = Data_footprint

type t = {
  wires : idx list;  (** the wires it names; for a gadget of calls alone, the ends of its callees' wires *)
  passed : idx list;  (** the actuals of its calls *)
  bases : string list;  (** the formals that are the base of a wire *)
  pairs : (string * string) list;  (** two bases of one wire or of its last value *)
  ends : (idx * string list) list;  (** one past the last value of a wire, and the globals it names *)
}

(** The names that [e] reads; none for an expression outside the index language. *)
let names e = try Some (List.sort_uniq compare (Qppm_scope.expr [] e)) with Refused _ -> None

let reads p e = match names e with Some names -> List.mem p names | None -> false

(** [p] occurs in [e] only through additions, and as the minuend of a subtraction (a wire base): `base + w -
    (u + 1)`. A formal under a product, a quotient, a power or a table read is no base. *)
let additive p e =
  let rec occurs = function
    | Var v -> v = p
    | Lit _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> occurs a || occurs b
    | Arr (_, x) | TableMax (_, x) -> occurs x
    | IfLt (a, b, x, y) -> occurs a || occurs b || occurs x || occurs y
    | RecBand _ | Sum _ -> true
  in
  let rec linear = function
    | Var _ | Lit _ -> true
    | Add (a, b) -> linear a && linear b
    | Sub (a, b) -> linear a && not (occurs b)
    | e -> not (occurs e)
  in
  occurs e && linear e

(* A gadget of calls alone has no access of its own. The bounded part of its callees' footprint proposes
   candidates instead, as (least, largest) wires; one callee without bounds (a recursive lookup) does not hide
   the others. `Code_layout.plain` writes a loop's last trip as its bound less one. *)
let callees_wires tables (g : gadget) =
  List.filter_map
    (fun (term : Code_layout.term) -> try Some (term.tlo, Code_layout.plain term) with Refused _ -> None)
    (D.bounded_part tables g.gname)

(* The largest value of a wire over the loops around it, with the names of those loops. *)
let last_value (wire, loops) =
  if loops = [] then None
  else
    try
      Option.map
        (fun term -> (Code_layout.plain term, List.map (fun (v, _, _) -> v) loops))
        (Code_layout.term_of ~binders:loops wire)
    with Refused _ -> None

(* One past a last value, when it reads a formal and, besides the formals, only parameters of the program. *)
let end_of (file : qppm_file) (g : gadget) (last, locals) =
  try
    let one_past = fold (Add (last, Lit 1)) in
    let names = List.sort_uniq compare (Qppm_scope.expr [] one_past) in
    let formals, globals = List.partition (fun name -> List.mem name g.gparams) names in
    let escapes name =
      List.mem name locals || Code_layout.is_fresh name
      || not (List.mem name g.gparams || List.mem name file.params)
    in
    if formals = [] || List.exists escapes names then None else Some (one_past, globals)
  with Refused _ -> None

let pairs_of names =
  List.concat_map (fun p -> List.filter_map (fun q -> if p < q then Some (p, q) else None) names) names

(** [wide]: with `--opt site-bounds`, which also reads the last values of wires. *)
let of_gadget ~wide (tables : D.table) (file : qppm_file) (g : gadget) =
  let events = D.events (Lower_desugar.desugar g.gbody) in
  let accesses =
    List.sort_uniq compare
      (List.filter_map (function D.Access (wire, loops) -> Some (wire, loops) | _ -> None) events)
  in
  let of_callees = if wide && accesses = [] then callees_wires tables g else [] in
  let wires = List.map fst accesses @ List.concat_map (fun (lo, hi) -> [ lo; hi ]) of_callees in
  let last_values =
    (if wide then List.filter_map last_value accesses else []) @ List.map (fun (_, hi) -> (hi, [])) of_callees
  in
  let bases e = List.filter (fun p -> additive p e) g.gparams in
  {
    wires;
    passed = List.concat_map (function D.Site (_, actuals, _, _) -> actuals | _ -> []) events;
    bases = List.sort_uniq compare (List.concat_map bases wires);
    pairs =
      List.sort_uniq compare
        (List.concat_map (fun e -> pairs_of (bases e)) (wires @ List.map fst last_values));
    ends = List.sort_uniq compare (List.filter_map (end_of file g) last_values);
  }
