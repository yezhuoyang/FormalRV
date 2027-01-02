(* Which calls of one program `Map_inline` expands, and the values its source fixes. *)

open Gexpr
open Prog

exception Refused of string

let refuse s = raise (Refused ("map inlining: " ^ s))

(** An optional, contract-restricted entry slice. Generic declarations and their formals are never
    specialized. *)
type t = {
  entry : string;  (** the program *)
  bindings : (string * int) list;  (** its parameters with a value, each an equality of its `requires` *)
  inline : string list;  (** the gadgets whose calls are expanded *)
  ranked : (string * string * int) list;
      (** the recursive gadgets expanded: the formal that decreases, and its largest value *)
}

(* Only an unconditional literal equality of the source admits a binding. *)
let states name value (c : Requires.clause) =
  c.qvars = [] && c.premise = []
  &&
  match c.disj with
  | [ { rel = Requires.Eq; lhs = Var v; rhs = Lit n } ] | [ { rel = Requires.Eq; lhs = Lit n; rhs = Var v } ]
    ->
      v = name && n = value
  | _ -> false

(** The plan's parameters with their values, when [file] and the `requires` of its programs admit the plan. *)
let admitted (file : prog_file) requires plan =
  if List.length (List.filter (fun p -> p.pname = plan.entry) file.fprograms) <> 1 then
    refuse "entry expansion requires one matching program";
  let clauses = Option.value ~default:[] (List.assoc_opt plan.entry requires) in
  let names = List.map fst plan.bindings in
  List.iter
    (fun (name, value) ->
      let repeated = List.length (List.filter (( = ) name) names) > 1 in
      if value < 0 || repeated || not (List.mem name file.fparams) then
        refuse ("invalid or repeated entry binding: " ^ name);
      if not (List.exists (states name value) clauses) then
        refuse ("entry binding lacks an unconditional source equality: " ^ name))
    plan.bindings;
  List.iter
    (fun (name, rank, limit) ->
      if limit < 0 then refuse ("negative recursive rank limit: " ^ name);
      match List.find_opt (fun g -> g.dname = name) file.fgadgets with
      | Some g when List.mem rank g.dparams -> ()
      | _ -> refuse ("unknown recursive rank formal: " ^ name ^ "." ^ rank))
    plan.ranked;
  List.map (fun (name, n) -> (name, Lit n)) plan.bindings
