(* The factory rate check (FACTORY_RATE): does production keep up with a listing's magic demand?

   The VM charges a `request_magic` for its hold on one factory slot.  A listing compiled against buffered factories
   (the latencies of `Sysc_machine` set near zero, so a state is on hand when asked for) keeps that check but
   does not hold a factory for the time a state takes, so nothing in it bounds the rate.  This evaluator
   reads the listing and the machine with the true latencies:
   - a request of kind k weighs L_k, the factory time it costs (`latency` of its contract);
   - a loop of n >= 2 trips with pitch P sustains (the most a trip weighs) / P;
   - loops and calls overlapping in a unit add;
   - utilization is that rate over `factories`: above 1, production falls behind over that loop, and the states it
     falls behind by are the buffer the machine must have;
   - a request outside a repeated loop is a burst, and counts toward the buffer through the loop it sits in or the
     program's total.
   It works at a parameter point.  A case takes its heaviest arm, a guard counts as taken, a long loop is read at
   four sample trips with the heaviest taken for all of them.  So its figures are estimates, not a proof of the
   peak: a heavier trip between the samples is missed.  A loop bound or a pitch it cannot read makes the verdict
   INCONCLUSIVE. *)

open Gexpr
module Demand = Magic_demand
module Rate = Rate_measure

type report = {
  states : float; (* states the program requests, an upper bound *)
  weight_ns : float; (* their factory time *)
  runtime_ns : float; (* the program's end, as the listing times it *)
  average_utilization : float;
  peak_utilization : float; (* over a repeated loop or overlapping loops *)
  peak_where : string;
  buffer_states : float; (* the states production falls behind by over the worst loop *)
  unresolved : int;
  coarse : int; (* loops read at one trip, calls read at a heaviest measure, recursions cut *)
  verdict : string; (* PASS, FAIL or INCONCLUSIVE *)
}

(* Sampling a loop inside a sampled loop multiplies the walk by four per level, through calls as well.  Past this
   many sampled levels, or this many measures, a loop whose body reads its binder is read at its middle trip alone,
   and the report says how many loops were. *)
let max_sample_depth = 2
let max_measures = 200_000

(* Past this many walks of a unit, a call of a unit already measured takes the heaviest measure it has had. *)
let max_walks = 2_000_000

(* The values of the formals, binders and parameters in scope. *)
type env = (string * int) list

type walk = {
  demand : Demand.t;
  value : env -> idx -> int option;
  point : env;
  latency : int -> float;  (** the factory time of a state of a kind *)
  factories : float;
  measured : (string, Rate.t) Hashtbl.t;  (** a unit at the values of its key *)
  active : (string, unit) Hashtbl.t;  (** the calls being walked *)
  heaviest : (string, Rate.t) Hashtbl.t;  (** of each unit *)
  mutable walks : int;
  mutable sampled : int;  (** sampled loops around this one *)
  mutable coarse : int;
  mutable unresolved : int;
  mutable peak : float;
  mutable peak_where : string;
  mutable buffer : float;
}

let coarse w = w.coarse <- w.coarse + 1

(* A bound or a pitch: 1, and counted, when it has no value. *)
let number (w : walk) env e : int =
  match w.value env e with
  | Some n -> n
  | None ->
      w.unresolved <- w.unresolved + 1;
      1

(* The trips at which a loop is read. *)
let sample (w : walk) (l : Demand.loop) ~(first : int) ~(past : int) : int list =
  let trips = past - first in
  let middle = first + (trips / 2) in
  if not l.varies then [ first ]
  else if trips > 1 && (w.sampled >= max_sample_depth || Hashtbl.length w.measured >= max_measures) then (
    coarse w;
    [ middle ])
  else if trips <= 4 then List.init trips (fun i -> first + i)
  else [ first; first + 1; middle; past - 1 ]

(* A loop that repeats: its rate against the peak, and what production misses over it against the buffer. *)
let note_loop (w : walk) (where : string) (all : Rate.t) : Rate.t =
  let utilization = all.rate /. w.factories in
  if utilization > w.peak then (
    w.peak <- utilization;
    w.peak_where <- where);
  let behind = max 0. (all.factory_ns -. (w.factories *. all.span)) /. w.latency 1 in
  if behind > w.buffer then w.buffer <- behind;
  { all with behind = max behind all.behind }

let rec unit_measure (w : walk) (name : string) (args : int option list) : Rate.t =
  match Hashtbl.find_opt w.demand.units name with
  | None -> Rate.zero
  | Some u -> (
      if List.compare_lengths u.formals args <> 0 then
        failwith
          (Printf.sprintf "a call of `%s` with %d arguments, where it has %d" name (List.length args)
             (List.length u.formals));
      let values = List.combine u.formals args in
      let key =
        let shown (f, v) =
          if List.mem f u.key then Some (Option.fold ~none:"?" ~some:string_of_int v) else None
        in
        String.concat "," (name :: List.filter_map shown values)
      in
      match Hashtbl.find_opt w.measured key with
      | Some measure -> measure
      (* the same call under itself: a guard read as taken (rank 0's `d - 1` is 0 again) *)
      | None when Hashtbl.mem w.active key ->
          coarse w;
          Rate.zero
      | None when w.walks > max_walks && Hashtbl.mem w.heaviest name ->
          coarse w;
          Hashtbl.find w.heaviest name
      | None ->
          let known = List.filter_map (fun (f, v) -> Option.map (fun v -> (f, v)) v) values in
          walk_unit w name u ~key (known @ w.point))

and walk_unit w name (u : Demand.unit_) ~key env : Rate.t =
  w.walks <- w.walks + 1;
  Hashtbl.replace w.active key ();
  let body = body_measure w name env u.body in
  Hashtbl.remove w.active key;
  let span = Option.fold ~none:body.span ~some:float_of_int (w.value env u.span) in
  let measure = { body with span = max body.span span } in
  Hashtbl.replace w.measured key measure;
  let so_far = Option.value ~default:measure (Hashtbl.find_opt w.heaviest name) in
  Hashtbl.replace w.heaviest name (Rate.heaviest so_far measure);
  measure

and body_measure w name env (items : Demand.timed list) : Rate.t =
  let piece (t : Demand.timed) =
    let start = Option.fold ~none:0. ~some:float_of_int (w.value env t.at) in
    (start, item_measure w name env t.item)
  in
  Rate.together (List.map piece items)

and item_measure w name env : Demand.item -> Rate.t = function
  | Request kind -> Rate.request ~latency:(w.latency kind)
  | Call (callee, args) -> unit_measure w callee (List.map (w.value env) args)
  | Block body -> body_measure w name env body
  | Arms arms ->
      List.fold_left (fun most arm -> Rate.heaviest most (body_measure w name env arm)) Rate.zero arms
  | Loop l ->
      let first = number w env l.first in
      let past = number w env l.past in
      if past <= first then Rate.zero else loop_measure w name env l ~first ~past

and loop_measure w name env (l : Demand.loop) ~first ~past : Rate.t =
  let trips = past - first in
  let at i = (l.binder, i) :: env in
  let samples = sample w l ~first ~past in
  let nested = if List.length samples > 1 then 1 else 0 in
  w.sampled <- w.sampled + nested;
  let measures = List.map (fun i -> body_measure w name (at i) l.body) samples in
  w.sampled <- w.sampled - nested;
  let trip = List.fold_left Rate.heaviest Rate.zero measures in
  let pitch =
    if l.serial then
      Option.fold ~none:trip.span ~some:float_of_int (w.value (at (first + (trips / 2))) l.pitch)
    else float_of_int (number w env l.pitch)
  in
  if trips = 1 then trip
  else
    note_loop w
      (Printf.sprintf "%s: loop over %s" name l.binder)
      (Rate.repeated ~trips:(float_of_int trips) ~pitch ~serial:l.serial trip)

(* The factory time of a state: the latency of its contract, or the machine's for a kind without one. *)
let latency (machine : Sysc_machine.t) (kind : int) : float =
  let declared =
    try Sysc_machine.factory_field (Sysc_machine.factory_for machine kind) "latency"
    with Sysc_ir.Refused _ -> 0
  in
  float_of_int (if declared > 0 then declared else machine.magic_ns)

let evaluate ~(machine : Sysc_machine.t) ~(point : env) (text : string) : report =
  let listing =
    try Sys_text_input.parse text
    with Sys_text_input.Parse_error (line, why) -> failwith (Printf.sprintf "line %d: %s" line why)
  in
  let tables = Hashtbl.of_seq (List.to_seq listing.tables) in
  let w =
    {
      demand = Demand.of_listing listing.file;
      value = Point_numbers.value tables;
      point;
      latency = latency machine;
      factories = float_of_int (max 1 machine.factories);
      measured = Hashtbl.create 256;
      active = Hashtbl.create 16;
      heaviest = Hashtbl.create 64;
      walks = 0;
      sampled = 0;
      coarse = 0;
      unresolved = 0;
      peak = 0.;
      peak_where = "";
      buffer = 0.;
    }
  in
  let all = body_measure w "program" point w.demand.program in
  let average = if all.span > 0. then all.factory_ns /. (w.factories *. all.span) else 0. in
  let peak = max w.peak average in
  {
    states = all.states;
    weight_ns = all.factory_ns;
    runtime_ns = all.span;
    average_utilization = average;
    peak_utilization = peak;
    peak_where = w.peak_where;
    buffer_states = w.buffer;
    unresolved = w.unresolved;
    coarse = w.coarse;
    verdict = (if w.unresolved > 0 then "INCONCLUSIVE" else if peak <= 1. then "PASS" else "FAIL");
  }

let render (r : report) : string =
  Printf.sprintf
    "states %.0f; runtime %.0f ns; utilization: average %.4f, peak %.4f (%s); buffer %.1f states; unresolved \
     %d;%s %s"
    r.states r.runtime_ns r.average_utilization r.peak_utilization r.peak_where r.buffer_states r.unresolved
    (if r.coarse > 0 then Printf.sprintf " coarse %d;" r.coarse else "")
    r.verdict
