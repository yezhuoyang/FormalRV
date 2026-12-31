(* Contract interpretation of complete, parsed PPM/QEC artifacts. This is an
   analysis model, not a resource-admission or semantic-correctness checker.
   Calls retain their bodies; only cost-independent arguments are projected out
   of memo keys. Ordinary loops compose serially; declared __par loops compose
   by maximum span and summed work under an unlimited parallel-service model. *)
open Formalrv_compile

type charge = { tag : string; count : Gexpr.idx }

type profile = {
  name : string;
  prices : (string * Q.t) list;
  ppm_leaf : Qppm_ast.ast -> charge list;
  qec_leaf : Code.block list -> Qec_ast.formal list -> Qec_ast.stmt -> charge list;
}

type totals = { span_ns : Q.t; work : (string * Z.t) list }

(* Optional ordered evidence from this same evaluation. Shared call summaries
   keep their plan subtree, so repetitions need not expand the executed work.
   An envelope records unresolved alternatives, never a selected execution. *)
type execution_plan =
  | Plan_empty
  | Plan_charges of (string * Z.t) list
  | Plan_seq of execution_plan * execution_plan
  | Plan_repeat of Z.t * execution_plan
  | Plan_parallel of execution_plan * execution_plan
  | Plan_parallel_repeat of Z.t * execution_plan
  | Plan_envelope of execution_plan * execution_plan
  (* A cached call's plan, evaluated once per entry state by run_plan; made
     only when the walk is asked to share calls. *)
  | Plan_shared of int * execution_plan

type statistics = {
  mutable calls_computed : int;
  mutable cache_hits : int;
  mutable loops_collapsed : int;
  mutable trips_visited : int;
  mutable parallel_loops : int;
  mutable unknown_branches : int;
  mutable charges_computed : int;
  mutable charge_cache_hits : int;
}

(* [relocated]: each relocated loop ([Computed_placed]): its number (the count
   of its [trip_tag] charge), the gadget that holds it and its binder.
   [repeated]: the relocated loops that run more than once at the same trips
   of the relocated loops around them (in a loop walked once whose binder they
   do not read, in a call found again, or met again on the same placements):
   their cells are the same cells at each run, so they are not the loop's own. *)
type result = {
  totals : totals;
  stats : statistics;
  diagnostics : string list;
  plan : execution_plan option;
  relocated : (int * (string * string)) list;
  repeated : int list;
}

(* The charge that opens a trip of a relocated loop in a captured plan. *)
let trip_tag = "runtime_trip_scope"

exception Refused of string

let refuse s = raise (Refused s)

let trace_phase label =
  if Sys.getenv_opt "FORMALRV_LAYER_PROGRESS" = Some "1" then
    Printf.eprintf "Layer phase: %s (CPU %.2fs)\n%!" label (Sys.time ())

type parallel_rule = {
  probe_vars : binder:string -> Qppm_ast.ast -> string list;
  probe : env:(string * int) list -> binder:string -> lo:int -> hi:int -> body:Qppm_ast.ast -> int option;
}

module Names = Set.Make (String)
module Counts = Map.Make (String)

type summary = { span : Q.t; counts : Z.t Counts.t; ordered_plan : execution_plan option }

let zero = { span = Q.zero; counts = Counts.empty; ordered_plan = None }
let plan_or_empty = function None -> Plan_empty | Some p -> p
let sequence_plan a b = match (a, b) with None, p | p, None -> p | Some a, Some b -> Some (Plan_seq (a, b))

let parallel_plan a b =
  match (a, b) with None, p | p, None -> p | Some a, Some b -> Some (Plan_parallel (a, b))

let envelope_plan a b =
  match (a, b) with None, None -> None | _ -> Some (Plan_envelope (plan_or_empty a, plan_or_empty b))

let repeated_plan ~parallel n = function
  | None -> None
  | Some p ->
      if n = 0 then None
      else if n = 1 then Some p
      else Some (if parallel then Plan_parallel_repeat (Z.of_int n, p) else Plan_repeat (Z.of_int n, p))

let combine_counts f a b =
  Counts.merge
    (fun _ x y ->
      match (x, y) with
      | None, None -> None
      | Some x, None | None, Some x -> Some x
      | Some x, Some y -> Some (f x y))
    a b

let serial a b =
  {
    span = Q.add a.span b.span;
    counts = combine_counts Z.add a.counts b.counts;
    ordered_plan = sequence_plan a.ordered_plan b.ordered_plan;
  }

let parallel a b =
  {
    span = Q.max a.span b.span;
    counts = combine_counts Z.add a.counts b.counts;
    ordered_plan = parallel_plan a.ordered_plan b.ordered_plan;
  }

let branch_bound a b =
  {
    span = Q.max a.span b.span;
    counts = combine_counts Z.max a.counts b.counts;
    ordered_plan = envelope_plan a.ordered_plan b.ordered_plan;
  }

let repeat ~parallel n a =
  if n = 0 then zero
  else
    {
      span = (if parallel then a.span else Q.mul (Q.of_int n) a.span);
      counts = Counts.map (Z.mul (Z.of_int n)) a.counts;
      ordered_plan = repeated_plan ~parallel n a.ordered_plan;
    }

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

let charges xs = Charges (List.map (fun c -> { c with count = norm c.count }) xs)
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

(* A placement that is not value + slope * trip over the trips of the loop
   being relocated: the loop is then walked as any other. *)
exception Unmovable

(* [no_relocate]: loops (gadget, binder) that are never relocated. *)
let rec run ?(free_table_indices = false) ?trip_limit ?unknown_tables ?capture_plan ?share_calls ?no_relocate
    ~point ~arrays ~profile decls root =
  if not free_table_indices then
    run_keyed ?trip_limit ?unknown_tables ?capture_plan ?share_calls ?no_relocate ~point ~arrays ~profile
      decls root
  else begin
    free_tables := Option.value ~default:[] unknown_tables;
    Fun.protect
      ~finally:(fun () -> free_tables := [])
      (fun () ->
        run_keyed ?trip_limit ?unknown_tables ?capture_plan ?share_calls ?no_relocate ~point ~arrays ~profile
          decls root)
  end

and run_keyed ?(trip_limit = 5000000) ?(unknown_tables = []) ?(capture_plan = false) ?(share_calls = false)
    ?(no_relocate = []) ~point ~arrays ~profile decls root =
  let shared_plans = ref 0 in
  if Hashtbl.length decls > 0 then trace_phase "preparing cost dependencies";
  List.iter (fun (tag, p) -> if Q.sign p < 0 then refuse ("negative price: " ^ tag)) profile.prices;
  Hashtbl.iter
    (fun _ d ->
      d.body <- forget_predicates ~capture_plan unknown_tables d.body;
      d.needed <- Names.empty)
    decls;
  let root = forget_predicates ~capture_plan unknown_tables root in
  let root = prune_zero decls root in
  prepare decls;
  let placing = prepare_placements decls in
  (* Opt-in dependency inspection stops before interpreting or publishing a
     stage. It is diagnostic only: cache keys and numerical contracts below
     are unchanged. Prefixes also match specialized declarations. *)
  let dependency_filters =
    match Sys.getenv_opt "FORMALRV_LAYER_DEPS" with
    | None -> []
    | Some s -> String.split_on_char ',' s |> List.map String.trim |> List.filter (( <> ) "")
  in
  let dependency_matches n = List.exists (fun prefix -> String.starts_with ~prefix n) dependency_filters in
  let inspected =
    Hashtbl.fold (fun n d acc -> if dependency_matches n then (n, d) :: acc else acc) decls []
    |> List.sort (fun (a, _) (b, _) -> String.compare a b)
  in
  List.iter
    (fun (n, d) ->
      Printf.eprintf "Layer dependencies [%s] %s formals=[%s] needed=[%s]\n%!" profile.name n
        (String.concat "," d.formals)
        (String.concat "," (Names.elements d.needed)))
    inspected;
  if inspected <> [] && Sys.getenv_opt "FORMALRV_LAYER_DEPS_ONLY" = Some "1" then begin
    Printf.eprintf "Layer dependency inspection complete; no stage evaluated or written.\n%!";
    Stdlib.exit 0
  end;
  let inspected_misses = Hashtbl.create 16 in
  if Hashtbl.length decls > 0 then trace_phase "interpreting contract graph";
  ignore (dependencies decls root);
  let deps_cache = Node_cache.create 1024 in
  let node_dependencies body =
    match Node_cache.find_opt deps_cache body with
    | Some vars -> vars
    | None ->
        let vars = dependencies decls body in
        Node_cache.add deps_cache body vars;
        vars
  in
  let placing_cache = Node_cache.create 1024 in
  let node_placements body =
    match Node_cache.find_opt placing_cache body with
    | Some vars -> vars
    | None ->
        let vars = placements decls placing body in
        Node_cache.add placing_cache body vars;
        vars
  in
  (* The relocated loops being walked, innermost first (number, trips, the
     trip being walked counted from the first), and for each name of the frame
     being walked the loops it moves with and its slope a trip of each. *)
  let around = ref [] and slopes = ref [] in
  let loop_of loop = List.find (fun (l, _, _) -> l = loop) !around in
  let relocated = ref [] and repeated = ref [] and loops = ref 0 in
  (* The loops relocated since the list was [mark]: [relocated] gets a loop at
     each of its runs, a walk of it or a call found again that holds it. *)
  let since mark =
    let rec go l = if l == mark then [] else match l with entry :: rest -> entry :: go rest | [] -> [] in
    go !relocated
  in
  (* c x + d y over the loops, entries that cancel dropped *)
  let rec mix c x d y =
    let cons (i, k) rest = if k = 0 then rest else (i, k) :: rest in
    match (x, y) with
    | [], l -> List.fold_right (fun (i, k) acc -> cons (i, d * k) acc) l []
    | l, [] -> List.fold_right (fun (i, k) acc -> cons (i, c * k) acc) l []
    | (i, k) :: xs, (j, l) :: ys ->
        if i < j then cons (i, c * k) (mix c xs d y)
        else if j < i then cons (j, d * l) (mix c x d ys)
        else cons (i, (c * k) + (d * l)) (mix c xs d ys)
  in
  let stats =
    {
      calls_computed = 0;
      cache_hits = 0;
      loops_collapsed = 0;
      trips_visited = 0;
      parallel_loops = 0;
      unknown_branches = 0;
      charges_computed = 0;
      charge_cache_hits = 0;
    }
  in
  let notes =
    ref
      (Names.of_list
         [
           "Runtime guards reserve every guarded body, including mutually exclusive guards: an all-taken \
            upper envelope, not an observed path.";
           "Ordinary sequence/loop composition is serial; __par loops use maximum span and summed work under \
            unlimited parallel services.";
           "Cost interpretation does not validate requires, quantum semantics, placement, fault tolerance, \
            or finite machine admission.";
           "Work quantities are separate from span and need not sum to span in parallel regions or \
            unresolved branches.";
         ])
  in
  let note s = notes := Names.add s !notes in
  if unknown_tables <> [] then
    note
      "Unavailable-table predicates use branch envelopes; encoded zero-or-one mask loops use the shared \
       interval evaluator's unconditional upper bound, not an invented table value.";
  let global = List.map (fun (k, v) -> (k, Some v)) point in
  let table_maxima = Hashtbl.create 64 and table_presence = Expr_cache.create 256 in
  let rec has_tablemax e =
    match Expr_cache.find_opt table_presence e with
    | Some b -> b
    | None ->
        let b =
          match e with
          | Gexpr.TableMax _ -> true
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
              has_tablemax a || has_tablemax b
          | Arr (_, a) -> has_tablemax a
          | IfLt (a, b, c, d) -> List.exists has_tablemax [ a; b; c; d ]
          | RecBand (a, b, c) -> List.exists has_tablemax [ a; b; c ]
          | Sum (_, a, b) -> has_tablemax a || has_tablemax b
          | Lit _ | Var _ -> false
        in
        Expr_cache.add table_presence e b;
        b
  in
  let eval env e =
    let lookup key =
      match List.assoc_opt key env with
      | Some (Some n) when n >= 0 -> n
      | Some _ -> raise (Unavailable key)
      | None -> (
          match String.index_opt key '[' with
          | Some i when String.length key > i + 2 && key.[String.length key - 1] = ']' -> (
              let name = String.sub key 0 i in
              let index = String.sub key (i + 1) (String.length key - i - 2) |> int_of_string in
              match arrays name index with Some n when n >= 0 -> n | _ -> raise (Unavailable key))
          | _ -> raise (Unavailable key))
    in
    (* Only table-prefix results are substituted. Prefix evaluation and every
       surrounding arithmetic operation still use the shared index evaluator. *)
    let rec materialize e =
      if not (has_tablemax e) then e
      else
        match e with
        | Gexpr.TableMax (name, bound) ->
            let upper = Gexpr.idx_eval lookup (index_image (materialize bound)) in
            let value =
              match Hashtbl.find_opt table_maxima (name, upper) with
              | Some value -> value
              | None ->
                  let value = Gexpr.idx_eval lookup (Gexpr.TableMax (name, Lit upper)) in
                  Hashtbl.add table_maxima (name, upper) value;
                  value
            in
            Lit value
        | Add (a, b) -> Add (materialize a, materialize b)
        | Sub (a, b) -> Sub (materialize a, materialize b)
        | Mul (a, b) -> Mul (materialize a, materialize b)
        | Pow (a, b) -> Pow (materialize a, materialize b)
        | Div (a, b) -> Div (materialize a, materialize b)
        | Mod (a, b) -> Mod (materialize a, materialize b)
        | Arr (n, a) -> Arr (n, materialize a)
        | IfLt (a, b, c, d) -> IfLt (materialize a, materialize b, materialize c, materialize d)
        | Lit _ | Var _ | RecBand _ | Sum _ -> e
    in
    try
      let e = materialize e in
      if conditional_count e then
        let box =
          List.map (fun (k, v) -> (k, match v with Some n -> Sysc_box.point n | None -> Sysc_box.top)) env
        in
        match Sysc_box.eval box e with
        | lo, Some hi when lo = hi -> lo
        | _ -> raise (Unavailable "non-exact conditional count")
      else Gexpr.idx_eval lookup (index_image e)
    with
    | Gexpr.Refused s -> raise (Unavailable s)
    | Failure s -> raise (Unavailable s)
  in
  let known env e = try Some (eval env e) with Unavailable _ -> None in
  let required env what e =
    match known env e with
    | Some x when x >= 0 -> x
    | _ -> refuse ("unavailable, negative or overflowing " ^ what ^ ": " ^ Gexpr.pp e)
  in
  let loop_upper ?uncertain env lower binder e =
    match known env e with
    | Some n when n >= 0 -> n
    | _ when lower = 0 -> (
        match Sysc_box.upper [] e with
        | Some upper when upper <= 1 ->
            note
              "Unavailable zero-or-one loop guards reserve their shared interval upper bound, including bits \
               of unavailable large constants; known guards retain their actual value.";
            (match uncertain with None -> () | Some flag -> flag := true);
            upper
        | _ -> required env ("loop upper bound " ^ binder) e)
    | _ -> required env ("loop upper bound " ^ binder) e
  in
  let uncertain_loop_plan uncertain value =
    match uncertain with
    | Some flag when !flag ->
        stats.unknown_branches <- stats.unknown_branches + 1;
        note "Captured zero-or-one loop reservations retain an unresolved execution envelope.";
        branch_bound zero value
    | _ -> value
  in
  let pred env = function
    | Gexpr.PIsZero e -> Option.map (( = ) 0) (known env e)
    | Gexpr.PNonzero e -> Option.map (( <> ) 0) (known env e)
    | Gexpr.PTestBit (e, k) -> (
        match (known env e, known env k) with
        | Some _, Some k when k >= Sys.int_size - 1 -> Some false
        | Some x, Some k -> Some ((x lsr k) land 1 = 1)
        | _ -> None)
  in
  (* The slopes of [e] over the trips of the relocated loops around: [e] is
     exactly its value at their first trips plus, for each loop, the slope
     times the number of that loop's trips after its first, at every trip of
     every loop; None when that is not shown. Sums and products by a value
     that does not move are exact; a truncated difference is exact when it
     keeps one sign over all the trips (its least and greatest values, at the
     corners of the trips, are both not negative or both not positive: it is
     then the plain difference, or zero, throughout); anything else is exact
     only when nothing in it moves. *)
  let rec slope env e : (int * int) list option =
    if !slopes = [] then Some []
    else
      let still es = if List.for_all (fun e -> slope env e = Some []) es then Some [] else None in
      match e with
      | Gexpr.Lit _ -> Some []
      | Var x -> Some (Option.value ~default:[] (List.assoc_opt x !slopes))
      | Add (a, b) -> (
          match (slope env a, slope env b) with Some x, Some y -> Some (mix 1 x 1 y) | _ -> None)
      | Sub (a, b) -> (
          match (slope env a, slope env b) with
          | Some [], Some [] -> Some []
          | Some x, Some y -> (
              match (known env a, known env b) with
              | Some va, Some vb ->
                  let d = mix 1 x (-1) y in
                  let first =
                    List.fold_left
                      (fun acc (loop, s) ->
                        let _, _, k = loop_of loop in
                        acc - (s * !k))
                      (va - vb) d
                  in
                  let reach pick =
                    List.fold_left
                      (fun acc (loop, s) ->
                        let _, n, _ = loop_of loop in
                        acc + pick 0 (s * (n - 1)))
                      first d
                  in
                  if reach min >= 0 then Some d else if reach max <= 0 then Some [] else None
              | _ -> None)
          | _ -> None)
      | Mul (a, b) -> (
          match (slope env a, slope env b) with
          | Some [], Some [] -> Some []
          | Some [], Some y -> Option.map (fun va -> mix va y 0 []) (known env a)
          | Some x, Some [] -> Option.map (fun vb -> mix vb x 0 []) (known env b)
          | _ -> None)
      | Pow (a, b) | Div (a, b) | Mod (a, b) | Sum (_, a, b) -> still [ a; b ]
      | Arr (_, a) | TableMax (_, a) -> still [ a ]
      | IfLt (a, b, c, d) -> still [ a; b; c; d ]
      | RecBand (a, b, c) -> still [ a; b; c ]
  in
  let moved_slope env e = match slope env e with Some s -> s | None -> raise Unmovable in
  (* a value at the trips being walked, taken back to the first trips *)
  let at_first s x =
    List.fold_left
      (fun x (loop, sl) ->
        let _, _, k = loop_of loop in
        x - (sl * !k))
      x s
  in
  let cache = Call_cache.create 1024 and active = Call_cache.create 64 in
  (* for each computed call: the loops relocated inside it, as [relocated] holds them *)
  let call_loops = Call_cache.create 1024 in
  let trips_now () = List.map (fun (_, _, k) -> !k) !around in
  (* The number of a relocated loop. The loop met again at another trip of the
     relocated loops around it is the same loop, on cells that move with
     those loops, as it is when the loop around is walked once: one number
     for one body, the same loops around, the same trips, and the same value
     at the first trips and the same slopes of the binder's first value and
     of every name that places a cell of the body (the cells of the body are
     a function of these). *)
  let loop_numbers = Node_cache.create 64 in
  (* A loop that runs again at the same trips of the loops around it runs on
     the same cells: [ran] is told each run (a walk of the loop, or a call
     found again that holds it) and reports the second. *)
  let loop_last = Hashtbl.create 64 in
  let ran loop =
    let now = trips_now () in
    if Hashtbl.find_opt loop_last loop = Some now then repeated := loop :: !repeated
    else Hashtbl.replace loop_last loop now
  in
  (* the names a call's key gives the first-trip value and the slopes of a formal: one string each *)
  let key_names = Hashtbl.create 64 in
  let key_name v loop =
    match Hashtbl.find_opt key_names (v, loop) with
    | Some s -> s
    | None ->
        let s = if loop < 0 then v ^ "#first" else Printf.sprintf "%s#slope%d" v loop in
        Hashtbl.add key_names (v, loop) s;
        s
  in
  let active_names = ref [] and next_progress = ref 1000000 in
  let progress = match Sys.getenv_opt "FORMALRV_LAYER_PROGRESS" with Some "1" -> true | _ -> false in
  let visit n binder =
    stats.trips_visited <- stats.trips_visited + n;
    if progress && stats.trips_visited >= !next_progress then begin
      Printf.eprintf "Layer progress: trips=%d loop=%s gadget=%s calls=%d charges=%d table_prefixes=%d\n%!"
        stats.trips_visited binder
        (match !active_names with n :: _ -> n | [] -> "program")
        stats.calls_computed stats.charges_computed (Hashtbl.length table_maxima);
      next_progress := ((stats.trips_visited / 1000000) + 1) * 1000000
    end
  in
  (* A conditional price table is a function of its decision operands, not of
     the separate caller indices that produced those operands. For example,
     all IQFT rungs at the same angle depth have identical word charges. Record
     every operand and nonconditional branch expression, so this memo remains
     exact even when a profile uses more than one condition or varying leaves. *)
  let charge_caches = Node_cache.create 128 in
  let computed_caches = Node_cache.create 64 in
  let computed_opt_caches = Node_cache.create 64 in
  let computed_placed_caches = Node_cache.create 64 in
  let charge_inputs cs =
    let inputs = ref [] in
    let add e = if not (List.exists (Gexpr.equal_shared e) !inputs) then inputs := e :: !inputs in
    let rec take = function
      | Gexpr.Lit _ -> ()
      | IfLt (a, b, c, d) ->
          take_operand a;
          take_operand b;
          take c;
          take d
      | (Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b)) as e
        when conditional_count e ->
          take a;
          take b
      | e -> add e
    and take_operand = function Gexpr.Lit _ -> () | e -> add e in
    List.iter (fun c -> take c.count) cs;
    List.rev !inputs
  in
  (* A node's results are kept for at most [cache_cap] keys: a node whose keys
     do not recur (a unit called once per pair of qubits) would keep one entry
     per call. The cache saves only time. *)
  let cache_cap = 1 lsl 18 in
  let remember values key value = if Hashtbl.length values < cache_cap then Hashtbl.add values key value in
  let evaluate env cs =
    stats.charges_computed <- stats.charges_computed + 1;
    let evaluated = if capture_plan then Some (ref []) else None in
    let x =
      List.fold_left
        (fun acc c ->
          let n = required env ("charge " ^ c.tag) c.count in
          let price =
            match List.assoc_opt c.tag profile.prices with
            | Some p -> p
            | None -> refuse ("missing price for charge: " ^ c.tag)
          in
          let count = Z.of_int n in
          (match evaluated with None -> () | Some xs -> xs := (c.tag, count) :: !xs);
          serial acc
            { span = Q.mul price (Q.of_int n); counts = Counts.singleton c.tag count; ordered_plan = None })
        zero cs
    in
    match evaluated with
    | None -> x
    | Some xs -> (
        match !xs with [] -> x | xs -> { x with ordered_plan = Some (Plan_charges (List.rev xs)) })
  in
  let rec walk env = function
    | Zero -> zero
    | Computed (inputs, compute) as node -> (
        let values =
          match Node_cache.find_opt computed_caches node with
          | Some values -> values
          | None ->
              let values = Hashtbl.create 16 in
              Node_cache.add computed_caches node values;
              values
        in
        let key = List.map (required env "computed contract input") inputs in
        match Hashtbl.find_opt values key with
        | Some value ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            value
        | None ->
            let value = fresh env (charges (compute key)) in
            remember values key value;
            value)
    | Computed_opt (inputs, compute) as node -> (
        let values =
          match Node_cache.find_opt computed_opt_caches node with
          | Some values -> values
          | None ->
              let values = Hashtbl.create 16 in
              Node_cache.add computed_opt_caches node values;
              values
        in
        let key =
          List.map (fun e -> match known env e with Some x when x >= 0 -> Some x | _ -> None) inputs
        in
        match Hashtbl.find_opt values key with
        | Some value ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            value
        | None ->
            let value = fresh env (charges (compute key)) in
            remember values key value;
            value)
    | Computed_placed (inputs, cells, compute) as node -> (
        let values =
          match Node_cache.find_opt computed_placed_caches node with
          | Some values -> values
          | None ->
              let values = Hashtbl.create 16 in
              Node_cache.add computed_placed_caches node values;
              values
        in
        let natural e = match known env e with Some x when x >= 0 -> Some x | _ -> None in
        let key = List.map natural inputs in
        (* inside relocated loops: the value at their first trips *)
        let placed =
          {
            cells =
              List.map
                (fun e ->
                  let s = if !around = [] then [] else moved_slope env e in
                  (Option.map (at_first s) (natural e), s))
                cells;
            trips = List.rev_map (fun (loop, n, _) -> (loop, n)) !around;
          }
        in
        (* the generic hash reads a bounded prefix: the placements come after the inputs *)
        let full = (Hashtbl.hash_param 256 1024 (key, placed), (key, placed)) in
        match Hashtbl.find_opt values full with
        | Some value ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            value
        | None ->
            let value = fresh env (charges (compute key placed)) in
            (* a key holds the placements: the table starts again past a few
               thousand keys (the caller keeps its own units; this saves time only) *)
            if Hashtbl.length values >= 4096 then Hashtbl.reset values;
            Hashtbl.add values full value;
            value)
    | Charges cs as node -> (
        let inputs, values =
          match Node_cache.find_opt charge_caches node with
          | Some x -> x
          | None ->
              let x = (charge_inputs cs, Hashtbl.create 64) in
              Node_cache.add charge_caches node x;
              x
        in
        let key = List.map (required env "charge input") inputs in
        match Hashtbl.find_opt values key with
        | Some x ->
            stats.charge_cache_hits <- stats.charge_cache_hits + 1;
            x
        | None ->
            let x = evaluate env cs in
            Hashtbl.add values key x;
            x)
    | Sequence (a, b) -> serial (walk env a) (walk env b)
    | Envelope (a, b) ->
        stats.unknown_branches <- stats.unknown_branches + 1;
        note
          "Declared unavailable-table predicates use branch envelopes; table values and address-dependent \
           predicate indices are not inferred.";
        branch_bound (walk env a) (walk env b)
    | Choice (c, a, b) -> (
        match pred env c with
        | Some true -> walk env a
        | Some false -> walk env b
        | None ->
            stats.unknown_branches <- stats.unknown_branches + 1;
            note
              "Unresolved input predicates use maximum branch span and componentwise maximum work; no branch \
               probabilities are assumed.";
            branch_bound (walk env a) (walk env b))
    | Loop (v, lo, hi, is_par, body) -> walk_loop env false v lo hi is_par body
    | Loop_down (v, hi, is_par, body) -> walk_loop env true v (Gexpr.Lit 0) hi is_par body
    | Parallel_candidate (v, lo, hi, body, _, probe) -> (
        let a = required env ("parallel candidate lower bound " ^ v) lo in
        let uncertain = if capture_plan then Some (ref false) else None in
        let b = loop_upper ?uncertain env a v hi in
        let known_env = List.filter_map (function k, Some v -> Some (k, v) | _, None -> None) env in
        match probe known_env a b with
        | None -> walk env (Loop (v, lo, hi, false, body))
        | Some capacity ->
            if capacity <= 0 then refuse "nonpositive parallel candidate capacity";
            stats.parallel_loops <- stats.parallel_loops + 1;
            note
              "Additional parallel loops are admitted by the supplied support checker, with contiguous \
               capacity-limited batches; factory inventory between batches is not modeled.";
            let n = max 0 (b - a) in
            let value =
              if n = 0 then zero
              else if not (Names.mem v (node_dependencies body)) then begin
                stats.loops_collapsed <- stats.loops_collapsed + 1;
                let one = walk ((v, Some a) :: env) body in
                let batches = 1 + ((n - 1) / capacity) in
                let all = repeat ~parallel:true n one in
                (* A parallel candidate runs capacity-limited batches in order.
                 Preserve that order even when identical trips collapse. *)
                let ordered_plan =
                  match one.ordered_plan with
                  | None -> None
                  | Some _ ->
                      let full =
                        repeated_plan ~parallel:false (n / capacity)
                          (repeated_plan ~parallel:true capacity one.ordered_plan)
                      in
                      let tail = repeated_plan ~parallel:true (n mod capacity) one.ordered_plan in
                      sequence_plan full tail
                in
                { all with span = Q.mul (Q.of_int batches) one.span; ordered_plan }
              end
              else begin
                if n > trip_limit - stats.trips_visited then refuse ("parallel candidate visit limit: " ^ v);
                visit n v;
                let all = ref zero and batch = ref zero and used = ref 0 in
                for i = a to b - 1 do
                  batch := parallel !batch (walk ((v, Some i) :: env) body);
                  incr used;
                  if !used = capacity || i = b - 1 then (
                    all := serial !all !batch;
                    batch := zero;
                    used := 0)
                done;
                !all
              end
            in
            uncertain_loop_plan uncertain value)
    | Invoke (n, args) -> (
        let d = find decls n in
        let placed = placing_of placing n in
        let bindings =
          List.fold_left2
            (fun acc v e ->
              if Names.mem v d.needed || Names.mem v placed then (v, known env e) :: acc else acc)
            [] d.formals args
        in
        (* Inside relocated loops: the slopes of each formal that places cells. *)
        let moving =
          if !around = [] then []
          else
            List.fold_left2
              (fun acc v e ->
                if not (Names.mem v placed) then acc
                else match moved_slope env e with [] -> acc | s -> (v, s) :: acc)
              [] d.formals args
        in
        (* Free globals are inherited; caller-local variables cannot silently
           override them because only declared formals enter a callee frame. *)
        let inner = bindings @ global in
        (* A call is one computation per value of what its work reads and,
           for the placement of its cells, per value at the first trips of the
           relocated loops around, per loop and per slope: the units inside
           receive the placements at those first trips. A formal that only
           places cells and moves with the trips is in the key by that value
           and those slopes alone, so that the call is found again at the
           other trips (found again, its formals have the values the slopes
           give at that trip, and every placement inside follows from them). *)
        let moves v = List.mem_assoc v moving && not (Names.mem v d.needed) in
        let key =
          ( n,
            List.filter_map
              (fun v -> if moves v then None else Some (v, Option.join (List.assoc_opt v inner)))
              (Names.elements (Names.union d.needed placed))
            @
            if !around = [] then []
            else
              List.map (fun (loop, _, _) -> ("#loop", Some loop)) !around
              @ List.concat_map
                  (fun (v, s) ->
                    (key_name v (-1), Option.map (at_first s) (Option.join (List.assoc_opt v inner)))
                    :: List.map (fun (loop, sl) -> (key_name v loop, Some sl)) s)
                  (List.sort compare moving) )
        in
        match Call_cache.find_opt cache key with
        | Some value ->
            stats.cache_hits <- stats.cache_hits + 1;
            (* the loops relocated inside run once more *)
            (match Call_cache.find_opt call_loops key with
            | Some inside ->
                List.iter (fun (loop, _) -> ran loop) inside;
                relocated := inside @ !relocated
            | None -> ());
            value
        | None ->
            if dependency_matches n then begin
              let seen = Option.value ~default:0 (Hashtbl.find_opt inspected_misses n) in
              if seen < 5 then begin
                Hashtbl.replace inspected_misses n (seen + 1);
                let values =
                  List.map
                    (fun (v, value) -> v ^ "=" ^ match value with None -> "?" | Some i -> string_of_int i)
                    (snd key)
                in
                Printf.eprintf "Layer cache miss [%s] %s #%d [%s]\n%!" profile.name n (seen + 1)
                  (String.concat "," values)
              end
            end;
            if Call_cache.mem active key then refuse ("non-decreasing recursive cost call: " ^ n);
            Call_cache.add active key ();
            stats.calls_computed <- stats.calls_computed + 1;
            active_names := n :: !active_names;
            let outer = !slopes and mark = !relocated in
            slopes := moving;
            let value =
              match walk inner d.body with
              | value ->
                  slopes := outer;
                  (match since mark with
                  | [] -> ()
                  | inside -> Call_cache.replace call_loops key (List.sort_uniq compare inside));
                  value
              | exception e ->
                  slopes := outer;
                  active_names := List.tl !active_names;
                  Call_cache.remove active key;
                  raise e
            in
            let value =
              if not share_calls then value
              else
                match value.ordered_plan with
                | Some p ->
                    incr shared_plans;
                    { value with ordered_plan = Some (Plan_shared (!shared_plans, p)) }
                | None -> value
            in
            active_names := List.tl !active_names;
            Call_cache.remove active key;
            Call_cache.add cache key value;
            value)
  (* A unit's charges come back from its Computed node as a fresh node, built
     for one key: with no input to vary they are evaluated, not cached under a
     node never seen again (one cache table per unit call held millions of empty
     tables for the textbook transform's 8.4e6 rotations). *)
  and fresh env node =
    match node with Charges cs when charge_inputs cs = [] -> evaluate env cs | node -> walk env node
  and walk_loop env descending v lo hi is_par body =
    let a = required env ("loop lower bound " ^ v) lo in
    let uncertain = if capture_plan then Some (ref false) else None in
    let b = loop_upper ?uncertain env a v hi in
    let n = max 0 (b - a) in
    if is_par then stats.parallel_loops <- stats.parallel_loops + 1;
    (* The binder hides a moving name of the frame; it moves itself only in
       a relocated loop. *)
    let outer = !slopes in
    let under bound f =
      slopes := bound @ List.remove_assoc v outer;
      Fun.protect ~finally:(fun () -> slopes := outer) f
    in
    let each_trip () =
      if n > trip_limit - stats.trips_visited then refuse ("cost-varying loop visit limit: " ^ v);
      visit n v;
      let acc = ref zero in
      for step = 0 to n - 1 do
        let i = if descending then b - 1 - step else a + step in
        acc :=
          (if is_par then parallel else serial) !acc (under [] (fun () -> walk ((v, Some i) :: env) body))
      done;
      !acc
    in
    let owner = match !active_names with g :: _ -> g | [] -> "program" in
    (* as any other loop: once when nothing in the body reads the binder *)
    let value () =
      if n = 0 then zero
      else if Names.mem v (node_dependencies body) || Names.mem v (node_placements body) then each_trip ()
      else begin
        stats.loops_collapsed <- stats.loops_collapsed + 1;
        let first = if descending then b - 1 else a in
        let mark = !relocated in
        let one = under [] (fun () -> walk ((v, Some first) :: env) body) in
        (* every trip runs the loops relocated inside on the same cells *)
        if n >= 2 then repeated := List.map fst (since mark) @ !repeated;
        repeat ~parallel:is_par n one
      end
    in
    let value =
      if
        n = 0
        || (not (Names.mem v (node_placements body)))
        || descending || is_par || n < 2
        || List.mem (owner, v) no_relocate
      then value ()
      else begin
        (* A relocated loop: the placement of its cells moves with the trip. Its
         plan opens each trip with the loop's charge; the body is walked once,
         at the first trip, when its work is the same every trip, and trip by
         trip otherwise. Its number is kept also when a placement turns out
         not to move so and the loop is walked as any other. *)
        let names = !active_names and mark = !relocated and outside = !around in
        (* the binder's first value moves with the loops around as the lower
         bound is shown to (not shown: it is its value at this trip) *)
        let low = Option.value ~default:[] (slope env lo) in
        let key =
          ( List.map (fun (l, _, _) -> l) outside,
            n,
            (v, Some (at_first low a), low)
            :: List.map
                 (fun x ->
                   let s = Option.value ~default:[] (List.assoc_opt x outer) in
                   (x, Option.map (at_first s) (Option.join (List.assoc_opt x env)), s))
                 (Names.elements (Names.remove v (node_placements body))) )
        in
        let numbers =
          match Node_cache.find_opt loop_numbers body with
          | Some t -> t
          | None ->
              let t = Hashtbl.create 4 in
              Node_cache.add loop_numbers body t;
              t
        in
        let full = (Hashtbl.hash_param 256 1024 key, key) in
        let loop =
          match Hashtbl.find_opt numbers full with
          | Some loop -> loop
          | None ->
              incr loops;
              Hashtbl.add numbers full !loops;
              !loops
        in
        ran loop;
        let moves = [ (v, mix 1 low 1 [ (loop, 1) ]) ] in
        let opening =
          {
            zero with
            ordered_plan = (if capture_plan then Some (Plan_charges [ (trip_tag, Z.of_int loop) ]) else None);
          }
        in
        let trip = ref 0 in
        around := (loop, n, trip) :: outside;
        match
          Fun.protect
            ~finally:(fun () -> around := outside)
            (fun () ->
              if not (Names.mem v (node_dependencies body)) then begin
                stats.loops_collapsed <- stats.loops_collapsed + 1;
                repeat ~parallel:false n
                  (serial opening (under moves (fun () -> walk ((v, Some a) :: env) body)))
              end
              else begin
                if n > trip_limit - stats.trips_visited then refuse ("cost-varying loop visit limit: " ^ v);
                visit n v;
                let acc = ref zero in
                for k = 0 to n - 1 do
                  trip := k;
                  acc :=
                    serial !acc
                      (serial opening (under moves (fun () -> walk ((v, Some (a + k)) :: env) body)))
                done;
                !acc
              end)
        with
        | all ->
            relocated := (loop, (owner, v)) :: !relocated;
            all
        | exception Unmovable ->
            (* the loops relocated inside the try are in no plan *)
            relocated := mark;
            active_names := names;
            if capture_plan then
              Printf.eprintf
                "loop %s of %s is walked as any other: a placement of its source cells does not move by a \
                 fixed slope\n\
                 %!"
                v owner;
            value ()
      end
    in
    uncertain_loop_plan uncertain value
  in
  let answer = walk global root in
  if Hashtbl.length table_maxima > 0 then
    note
      (Printf.sprintf
         "Exact table maxima are reused for %d distinct table-prefix bounds; values come from the supplied \
          arrays and shared index evaluator."
         (Hashtbl.length table_maxima));
  {
    totals = { span_ns = answer.span; work = Counts.bindings answer.counts };
    stats;
    diagnostics = Names.elements !notes;
    plan = (if capture_plan then Some (plan_or_empty answer.ordered_plan) else None);
    relocated =
      (let seen = Hashtbl.create 16 in
       List.filter
         (fun (loop, _) ->
           (not (Hashtbl.mem seen loop))
           &&
           (Hashtbl.add seen loop ();
            true))
         (List.rev !relocated));
    repeated = List.sort_uniq compare !repeated;
  }

let add_decl decls n formals body =
  if Hashtbl.mem decls n then refuse ("duplicate gadget: " ^ n);
  Hashtbl.add decls n { formals; body; needed = Names.empty }

let run_ppm ?free_table_indices ?trip_limit ?parallel_rule ?(parallel_loops = []) ?unknown_tables
    ?(gadget_charges = fun (_ : Qppm_ast.gadget) -> []) ~point ~arrays ~profile (file : Qppm_ast.qppm_file) =
  let decls = Hashtbl.create (List.length file.gadgets) in
  (* A profile may annotate a certified representation at each actual call.
     The complete body is retained; this hook never replaces its leaf work. *)
  List.iter
    (fun (g : Qppm_ast.gadget) ->
      add_decl decls g.gname g.gparams
        (Sequence (charges (gadget_charges g), ppm_body ?parallel_rule profile g.gbody)))
    file.gadgets;
  mark_parallel_loops decls parallel_loops;
  let root =
    match file.prog_body with
    | Some p -> ppm_body ?parallel_rule profile p
    | None -> refuse "PPM program body absent"
  in
  run ?free_table_indices ?trip_limit ?unknown_tables ~point ~arrays ~profile decls root

let run_qec ?free_table_indices ?trip_limit ?(parallel_loops = []) ?unknown_tables ~point ~arrays ~profile
    (file : Qec_ast.qec_file) =
  trace_phase "building QEC contract graph";
  let decls = Hashtbl.create (List.length file.gadgets) in
  List.iter
    (fun (g : Qec_ast.gadget) ->
      add_decl decls g.gname (formal_names g.gformals) (qec_body profile file.codes g.gformals g.gbody))
    file.gadgets;
  mark_parallel_loops decls parallel_loops;
  let root = qec_body profile file.codes file.prog_formals file.body in
  run ?free_table_indices ?trip_limit ?unknown_tables ~point ~arrays ~profile decls root
