(* C6, spans: the times by which a statement of a unit has ended.

   An operation ends at its time plus its duration, a call at its time plus the callee's declared span, and a loop's
   operations in its last trip: the end in trip 0 plus (trips - 1) periods. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Operation_keys
open Serial_loops
open Presence_bounds
open Span_scope

(* A loop with a declared trip clock: trip v's times are offset by the sum C(v) of the steps before it.  With every
   trip ending by [base] + its step, trip v ends by base + C(v + 1).  Whether each trip fits is a goal of its own
   (`Trip_fit`). *)
type clock = {
  binder : string;
  lo : idx;
  hi : idx;
  step : idx;
  base : idx; (* the time its body starts at: a loop after other work starts there; any base is sound *)
  body : S.prog;
  trip_ends : idx list;
  enclosing : string list; (* the loop variables around it *)
}

let rec first_start (p : S.prog) : idx option =
  match p with
  | S.Op o -> Some o.at
  | S.Call (_, _, at) -> Some at
  | S.Seq _ -> Option.bind (List.find_opt (fun x -> x <> S.Skip) (s_items p)) first_start
  | S.ForRange (_, _, _, _, body) | S.Guard (_, body) | S.GuardNot (_, body) -> first_start body
  | _ -> None

let free_of binders e = not (List.exists (fun b -> List.mem b binders) (expr_vars e))

(* The trip count, or an upper bound of it.  A minimum in the loop's bound is at most either arm (as P6 bounds a
   period): an arm free of the enclosing indices is taken, so that their loops bound it. *)
let trip_count binders lo hi =
  let free_arm (a, b) = List.find_opt (free_of binders) [ a; b ] in
  match Option.bind (min_arms hi) free_arm with
  | Some arm -> fold (Sub (arm, lo))
  | None -> Span_bounds.count_bound lo hi

let all (l : 'a option list) : 'a list option =
  if List.for_all Option.is_some l then Some (List.map Option.get l) else None

(* The ends of [p], or None where it is not compared.  [binders] are the loop variables around it.  Every loop with a
   trip clock on the way is added to [clocks]. *)
let rec ends u (place : place) ~(clocks : clock list ref) binders (p : S.prog) : idx list option =
  let ends_in = ends u place ~clocks in
  let of_all parts = Option.map List.concat (all (List.map (ends_in binders) parts)) in
  match p with
  | S.Skip -> Some []
  (* a time that reads an enclosing loop's index (a trip whose statements follow a variable length one) is bounded by
     that loop, over its range, with every other end *)
  | S.Op o -> Some [ fold (Add (o.at, u.duration o)) ]
  | S.Seq _ -> of_all (s_items p)
  (* a loop that never runs ends nothing *)
  | S.ForRange (_, lo, hi, _, _) when !empty_ranges && never_runs lo hi -> Some []
  (* `empty-ranges`: a loop of one trip at most is its body at its only index, each end weighted by the trip count (0
     or 1); a loop inside it whose period read the index is then compared (Beverland2022's tail multiplication, `for
     t1 < numMults % 2`) *)
  | S.ForRange (v, lo, hi, _, body) when !empty_ranges && at_most_one lo hi && free_of binders lo ->
      let count = fold (Sub (hi, lo)) in
      Option.map (List.map (fun e -> fold (Mul (count, e)))) (ends_in binders (only_trip v lo body))
  | S.ForRange (v, lo, hi, period, body) ->
      (* one trip at most: the period plays no part *)
      let period = if at_most_one lo hi then Lit 0 else period in
      let clocked = S.declared_step v period in
      if clocked && free_of binders lo && free_of binders hi then
        Option.map
          (fun trip_ends -> [ clocked_end place ~clocks binders (v, lo, hi, period) body trip_ends ])
          (ends_in binders body)
      else if clocked || not (free_of binders period) then begin
        trace u (fun () -> "a loop over " ^ v ^ " with a moving period");
        None
      end
      else Option.bind (ends_in (v :: binders) body) (periodic_ends u binders (v, lo, hi, period))
  | S.Guard (_, body) | S.GuardNot (_, body) -> ends_in binders body
  | S.Case (_, arms) -> of_all (List.map snd arms)
  | S.Call (callee, args, at) -> (
      match u.span_of callee args with
      | Some span -> Some [ fold (Add (at, span)) ]
      | None ->
          trace u (fun () -> "a call of " ^ callee ^ " without a span");
          None)

(* The loop ends by its base plus the sum of all its steps. *)
and clocked_end place ~clocks binders (v, lo, hi, step) body trip_ends =
  let base =
    match first_start body with
    | Some t when free_of binders t && not (List.mem v (expr_vars t)) -> fold t
    | _ -> Lit 0
  in
  clocks := { binder = v; lo; hi; step; base; body; trip_ends; enclosing = binders } :: !clocks;
  let sum =
    match Clock_sum.closed place v ~lo ~hi step with
    | Some closed -> closed
    | None ->
        let w = Printf.sprintf "rv_spanstep%d" (List.length binders) in
        Sum (w, Sub (hi, lo), subst_idx [ (v, Add (lo, Var w)) ] step)
  in
  fold (Add (base, sum))

(* The ends of the last trip, each free of the index, where the loop has a trip *)
and periodic_ends u binders (v, lo, hi, period) trip_ends =
  let count = trip_count binders lo hi in
  let some_trip = Sub (Lit 1, Sub (Lit 1, count)) in
  let earlier_trips = Mul (Sub (count, Lit 1), period) in
  let last_trip e =
    match End_bound.over v ~lo ~hi e with
    | Ok bound -> Some (fold (Mul (some_trip, Add (bound, earlier_trips))))
    | Error e ->
        trace u (fun () -> Printf.sprintf "an end not bounded over %s: %s" v (pp e));
        None
  in
  all (List.map last_trip trip_ends)
