(* The contract graph of a stage: its nodes, what each one reads, and the nodes without a cost. *)

open Formalrv_compile
open Walk_costs

(* [cells]: each placement's value at the first trip of every relocated loop
   around the unit, and its slope a trip of each loop it moves with (loop,
   slope; none when it moves with none); [trips]: the relocated loops around
   the unit, outermost first (number, trips). *)
type placement = { cells : (int option * (int * int) list) list; trips : (int * int) list }

type node =
  | Zero
  | Charges of charge list
  | Sequence of node * node
  | Computed of Gexpr.idx list * (int list -> charge list)
  (* As [Computed], but an input that is unavailable, negative or beyond the
     machine integers is passed as [None] instead of refused. *)
  | Computed_opt of Gexpr.idx list * (int option list -> charge list)
  (* As [Computed_opt], with the placements of the unit's source cells: each
     is evaluated and handed over with its slope, and decides no dependency.
     A loop whose body reads its binder in a placement is a relocated loop
     when every such placement is exactly its value at the first trips plus,
     for each relocated loop around it, a slope times that loop's trip
     ([slope]): its units receive each placement's value at the first trip of
     every relocated loop around them, with its slopes, whatever the trips,
     and the plan opens each trip with a [trip_tag] charge. Relocated loops
     nest. Such a loop is walked once when its body depends on the binder
     through placements only, and trip by trip otherwise. A descending or
     parallel loop and a loop with a placement that does not move so are
     walked trip by trip with every placement at its own value. *)
  | Computed_placed of Gexpr.idx list * Gexpr.idx list * (int option list -> placement -> charge list)
  | Loop of string * Gexpr.idx * Gexpr.idx * bool * node
  | Loop_down of string * Gexpr.idx * bool * node
  | Choice of Gexpr.gpred * node * node
  | Envelope of node * node
  | Invoke of string * Gexpr.idx list
  | Parallel_candidate of
      string * Gexpr.idx * Gexpr.idx * node * string list * ((string * int) list -> int -> int -> int option)

type declaration = { formals : string list; mutable body : node; mutable needed : Names.t }

(* Certified-word profiles use finite conditional tables. Retain those decisions
   so the shared interval evaluator can select one branch at a concrete point,
   rather than eagerly evaluating every Iverson-expanded branch per IQFT rung. *)
let conditional_count e =
  let rec flags = function
    | Gexpr.Arr _ | TableMax _ | RecBand _ | Sum _ -> (false, false)
    | Lit _ | Var _ -> (true, false)
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
        let pa, ca = flags a and pb, cb = flags b in
        (pa && pb, ca || cb)
    | IfLt (a, b, c, d) -> (List.for_all (fun e -> fst (flags e)) [ a; b; c; d ], true)
  in
  let plain, conditional = flags e in
  plain && conditional

(* An index expression is kept as it is; only an expression with a source form (a conditional) is
   translated. *)
let rec is_index = function
  | Gexpr.Lit _ | Var _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> is_index a && is_index b
  | Arr (_, a) | TableMax (_, a) -> is_index a
  | IfLt _ | RecBand _ | Sum _ -> false

let index_image e = if is_index e then e else Gexpr.of_gexpr e

let norm e =
  try if conditional_count e then e else Gexpr.norm (Gexpr.fold (index_image e))
  with Gexpr.Refused s -> refuse ("cost expression: " ^ s)

let normal_charges xs = List.map (fun c -> { c with count = norm c.count }) xs
let charges xs = Charges (normal_charges xs)
let par_name = Qppm_parse.ends_with "__par"

(* `walk free-table-indices` (run ~free_table_indices): an index into an
   unavailable table keys nothing, since the table's value is unavailable at
   every index. Empty unless a run sets it. *)
let free_tables : string list ref = ref []

let rec strip_free (e : Gexpr.idx) : Gexpr.idx =
  match e with
  | Arr (n, _) when List.mem n !free_tables -> Lit 0
  | Add (a, b) -> Add (strip_free a, strip_free b)
  | Sub (a, b) -> Sub (strip_free a, strip_free b)
  | Mul (a, b) -> Mul (strip_free a, strip_free b)
  | Pow (a, b) -> Pow (strip_free a, strip_free b)
  | Div (a, b) -> Div (strip_free a, strip_free b)
  | Mod (a, b) -> Mod (strip_free a, strip_free b)
  | IfLt (a, b, c, d) -> IfLt (strip_free a, strip_free b, strip_free c, strip_free d)
  | e -> e

let vars e =
  let e = if !free_tables = [] then e else strip_free e in
  List.fold_left (fun a v -> Names.add v a) Names.empty (Sysc_ir.expr_vars e)

let pred_vars = function
  | Gexpr.PIsZero e | Gexpr.PNonzero e -> vars e
  | Gexpr.PTestBit (a, b) -> Names.union (vars a) (vars b)

let rec ppm_body ?parallel_rule profile = function
  | Qppm_ast.Nop -> Zero
  | App (a, b) -> Sequence (ppm_body ?parallel_rule profile a, ppm_body ?parallel_rule profile b)
  | ForRange (v, a, b, p) | ForRangeH (v, a, b, p) -> (
      let body = ppm_body ?parallel_rule profile p in
      match parallel_rule with
      | Some rule when not (par_name v) ->
          Parallel_candidate
            ( v,
              norm a,
              norm b,
              body,
              List.filter (( <> ) v) (rule.probe_vars ~binder:v p),
              fun env lo hi -> rule.probe ~env ~binder:v ~lo ~hi ~body:p )
      | _ -> Loop (v, norm a, norm b, par_name v, body))
  | ForRangeDown (v, b, p) -> Loop (v, Gexpr.Lit 0, norm b, par_name v, ppm_body ?parallel_rule profile p)
  | Ite (c, a, b) -> Choice (c, ppm_body ?parallel_rule profile a, ppm_body ?parallel_rule profile b)
  | (Cond (_, p) | CondNot (_, p)) as guarded ->
      Sequence (charges (profile.ppm_leaf guarded), ppm_body ?parallel_rule profile p)
  | Embed (_, p) -> ppm_body ?parallel_rule profile p
  | Call (n, args, _) -> Invoke (n, args)
  | p -> charges (profile.ppm_leaf p)

let rec qec_body profile codes formals = function
  | Qec_ast.Skip -> Zero
  | Stmt s -> charges (profile.qec_leaf codes formals s)
  | Seq (a, b) -> Sequence (qec_body profile codes formals a, qec_body profile codes formals b)
  | ForRange (v, a, b, p) -> Loop (v, norm a, norm b, par_name v, qec_body profile codes formals p)
  | Call (n, args) -> Invoke (n, args)
  | Guard (_, p) -> qec_body profile codes formals p

let find decls n =
  match Hashtbl.find_opt decls n with Some d -> d | None -> refuse ("unresolved gadget: " ^ n)

let formal_names fs = List.map (function Qec_ast.FIdx v | FFam (_, _, v) -> v) fs

(* Explicit author-contract completion, kept separate from discovered parallelism.
   A caller must justify each named override; this function makes no disjointness
   claim and refuses a stale gadget/binder name instead of silently ignoring it. *)
let mark_parallel_loops decls overrides =
  List.iter
    (fun (name, binder) ->
      let d = find decls name and found = ref false in
      let rec mark = function
        | Loop (v, a, b, p, body) ->
            if v = binder then found := true;
            Loop (v, a, b, p || v = binder, mark body)
        | Loop_down (v, b, p, body) ->
            if v = binder then found := true;
            Loop_down (v, b, p || v = binder, mark body)
        | Parallel_candidate (v, a, b, body, _, _) when v = binder ->
            found := true;
            Loop (v, a, b, true, mark body)
        | Parallel_candidate (v, a, b, body, vs, probe) -> Parallel_candidate (v, a, b, mark body, vs, probe)
        | Sequence (a, b) -> Sequence (mark a, mark b)
        | Choice (c, a, b) -> Choice (c, mark a, mark b)
        | Envelope (a, b) -> Envelope (mark a, mark b)
        | (Zero | Charges _ | Computed _ | Computed_opt _ | Computed_placed _ | Invoke _) as p -> p
      in
      d.body <- mark d.body;
      if not !found then refuse ("parallel override loop absent: " ^ name ^ ":" ^ binder))
    overrides

(* A least fixed point includes dependencies propagated through recursive calls.
   Global dependencies stay in the caller; only formal dependencies substitute
   actual arguments. Addresses absent from the contracts never enter a memo key. *)
let rec dependencies decls = function
  | Zero -> Names.empty
  | Charges cs -> List.fold_left (fun a c -> Names.union a (vars c.count)) Names.empty cs
  | Computed (inputs, _) | Computed_opt (inputs, _) | Computed_placed (inputs, _, _) ->
      List.fold_left (fun a e -> Names.union a (vars e)) Names.empty inputs
  | Sequence (a, b) | Envelope (a, b) -> Names.union (dependencies decls a) (dependencies decls b)
  | Loop (v, a, b, _, p) ->
      Names.union (Names.union (vars a) (vars b)) (Names.remove v (dependencies decls p))
  | Loop_down (v, b, _, p) -> Names.union (vars b) (Names.remove v (dependencies decls p))
  | Parallel_candidate (v, a, b, p, extra, _) ->
      Names.union (Names.of_list extra)
        (Names.union (Names.union (vars a) (vars b)) (Names.remove v (dependencies decls p)))
  | Choice (c, a, b) -> Names.union (pred_vars c) (Names.union (dependencies decls a) (dependencies decls b))
  | Invoke (n, args) ->
      let d = find decls n in
      if List.length args <> List.length d.formals then refuse ("arity mismatch: " ^ n);
      let globals = List.fold_left (fun s v -> Names.remove v s) d.needed d.formals in
      List.fold_left2
        (fun s v e -> if Names.mem v d.needed then Names.union s (vars e) else s)
        globals d.formals args

(* The names the placements of a node's source cells read, as [dependencies];
   [placing] holds those of each gadget's body. *)
let placing_of placing n = Option.value ~default:Names.empty (Hashtbl.find_opt placing n)

let rec placements decls placing = function
  | Zero | Charges _ | Computed _ | Computed_opt _ -> Names.empty
  | Computed_placed (_, cells, _) -> List.fold_left (fun a e -> Names.union a (vars e)) Names.empty cells
  | Sequence (a, b) | Envelope (a, b) | Choice (_, a, b) ->
      Names.union (placements decls placing a) (placements decls placing b)
  | Loop (v, _, _, _, p) | Loop_down (v, _, _, p) | Parallel_candidate (v, _, _, p, _, _) ->
      Names.remove v (placements decls placing p)
  | Invoke (n, args) ->
      let d = find decls n in
      if List.length args <> List.length d.formals then refuse ("arity mismatch: " ^ n);
      let read = placing_of placing n in
      let globals = List.fold_left (fun s v -> Names.remove v s) read d.formals in
      List.fold_left2
        (fun s v e -> if Names.mem v read then Names.union s (vars e) else s)
        globals d.formals args

let prepare_placements decls =
  let placing = Hashtbl.create 64 and changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun n d ->
        let read = placements decls placing d.body in
        if not (Names.equal read (placing_of placing n)) then (
          Hashtbl.replace placing n read;
          changed := true))
      decls
  done;
  placing

let prepare decls =
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun _ d ->
        let needed = dependencies decls d.body in
        if not (Names.equal needed d.needed) then (
          d.needed <- needed;
          changed := true))
      decls
  done

(* Unpriced source primitives have no contract work at all. Remove only this
   structural zero, never a work tag whose current price happens to be zero.
   The fixed point propagates through free helper calls before computing cost
   dependencies, so their unknown bounds/addresses are not required witnesses. *)
let prune_zero decls root =
  let changed = ref false in
  let rec prune = function
    | Charges [] ->
        changed := true;
        Zero
    | Sequence (a, b) -> (
        let a = prune a and b = prune b in
        match (a, b) with
        | Zero, p | p, Zero ->
            changed := true;
            p
        | _ -> Sequence (a, b))
    | Loop (v, a, b, p, body) -> (
        match prune body with
        | Zero ->
            changed := true;
            Zero
        | body -> Loop (v, a, b, p, body))
    | Loop_down (v, b, p, body) -> (
        match prune body with
        | Zero ->
            changed := true;
            Zero
        | body -> Loop_down (v, b, p, body))
    | Parallel_candidate (v, a, b, body, vs, probe) -> (
        match prune body with
        | Zero ->
            changed := true;
            Zero
        | body -> Parallel_candidate (v, a, b, body, vs, probe))
    | Choice (c, a, b) -> (
        let a = prune a and b = prune b in
        match (a, b) with
        | Zero, Zero ->
            changed := true;
            Zero
        | _ -> Choice (c, a, b))
    | Envelope (a, b) -> (
        let a = prune a and b = prune b in
        match (a, b) with
        | Zero, Zero ->
            changed := true;
            Zero
        | _ -> Envelope (a, b))
    | Invoke (n, args) as call -> (
        let d = find decls n in
        if List.length args <> List.length d.formals then refuse ("arity mismatch: " ^ n);
        match d.body with
        | Zero ->
            changed := true;
            Zero
        | _ -> call)
    | (Zero | Charges _ | Computed _ | Computed_opt _ | Computed_placed _) as p -> p
  in
  let root = ref root in
  changed := true;
  while !changed do
    changed := false;
    Hashtbl.iter (fun _ d -> d.body <- prune d.body) decls;
    root := prune !root
  done;
  !root

exception Unavailable of string

let rec reads_unknown tables = function
  | Gexpr.Arr (n, e) | TableMax (n, e) -> List.mem n tables || reads_unknown tables e
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      reads_unknown tables a || reads_unknown tables b
  | IfLt (a, b, c, d) -> List.exists (reads_unknown tables) [ a; b; c; d ]
  | RecBand (a, b, c) -> List.exists (reads_unknown tables) [ a; b; c ]
  | Sum (_, a, b) -> reads_unknown tables a || reads_unknown tables b
  | Lit _ | Var _ -> false

let unknown_predicate tables = function
  | Gexpr.PIsZero e | PNonzero e -> reads_unknown tables e
  | PTestBit (a, b) -> reads_unknown tables a || reads_unknown tables b

let rec forget_predicates ?(capture_plan = false) tables = function
  | Choice (c, a, b) when unknown_predicate tables c ->
      Envelope (forget_predicates ~capture_plan tables a, forget_predicates ~capture_plan tables b)
  | Choice (c, a, b) ->
      Choice (c, forget_predicates ~capture_plan tables a, forget_predicates ~capture_plan tables b)
  | Sequence (a, b) ->
      Sequence (forget_predicates ~capture_plan tables a, forget_predicates ~capture_plan tables b)
  | Envelope (a, b) ->
      Envelope (forget_predicates ~capture_plan tables a, forget_predicates ~capture_plan tables b)
  | Loop (v, Gexpr.Lit 0, b, p, c) when reads_unknown tables b -> (
      match Sysc_box.upper [] b with
      | Some upper when upper <= 1 ->
          let body = Loop (v, Gexpr.Lit 0, Gexpr.Lit upper, p, forget_predicates ~capture_plan tables c) in
          if capture_plan then Envelope (Zero, body) else body
      | _ -> Loop (v, Gexpr.Lit 0, b, p, forget_predicates ~capture_plan tables c))
  | Loop (v, a, b, p, c) -> Loop (v, a, b, p, forget_predicates ~capture_plan tables c)
  | Loop_down (v, b, p, c) -> Loop_down (v, b, p, forget_predicates ~capture_plan tables c)
  | Parallel_candidate (v, a, b, c, vs, f) ->
      Parallel_candidate (v, a, b, forget_predicates ~capture_plan tables c, vs, f)
  | (Zero | Charges _ | Computed _ | Computed_opt _ | Computed_placed _ | Invoke _) as p -> p

(* Never hash callback closures: their captured memo tables/counters may mutate,
   which would make a physically identical node unreachable in its old bucket. *)
module Node_cache = Hashtbl.Make (struct
  type t = node

  let equal a b = a == b

  let hash = function
    | Zero -> 0
    | Charges cs -> Hashtbl.hash (1, cs)
    | Computed (inputs, _) -> Hashtbl.hash (2, inputs)
    | Computed_opt (inputs, _) -> Hashtbl.hash (10, inputs)
    | Computed_placed (inputs, cells, _) -> Hashtbl.hash (11, inputs, cells)
    | Sequence _ -> 3
    | Loop (v, a, b, p, _) -> Hashtbl.hash (4, v, a, b, p)
    | Loop_down (v, b, p, _) -> Hashtbl.hash (9, v, b, p)
    | Choice (c, _, _) -> Hashtbl.hash (5, c)
    | Envelope _ -> 6
    | Invoke (n, args) -> Hashtbl.hash (7, n, args)
    | Parallel_candidate (v, a, b, _, vs, _) -> Hashtbl.hash (8, v, a, b, vs)
end)

module Expr_cache = Hashtbl.Make (struct
  type t = Gexpr.idx

  let equal a b = a == b
  let hash = Hashtbl.hash
end)

(* Generic Hashtbl.hash visits only a bounded prefix of a structural key.
   Full-paper call keys often share many leading parameters; their varying
   window/iteration arguments must also participate in hashing. Each pair is
   immutable and small, and equality still compares the complete exact key. *)
module Call_key = struct
  type t = string * (string * int option) list

  let equal (a : t) (b : t) = a = b

  let hash (name, args) =
    List.fold_left (fun seed pair -> Hashtbl.seeded_hash seed pair) (Hashtbl.hash name) args
end

module Call_cache = Hashtbl.Make (Call_key)
