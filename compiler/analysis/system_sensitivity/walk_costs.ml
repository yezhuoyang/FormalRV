(* The cost of a walk: spans, work by tag and ordered plans, composed in sequence, in parallel and over branches. *)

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
