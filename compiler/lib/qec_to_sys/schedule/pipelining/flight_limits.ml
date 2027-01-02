(* How many trips of a placed loop body the machine lets run at once, and whether trips a given pitch apart fit it. *)

open Service_demand
open Service_load
open Schedule_profile
open Packed_items
open Loop_windows
open Conflicts

type t = {
  seg : placed list;
  span : int;
  count : int option;  (** the loop's trips, when that is a number *)
  cap : int array;
  budget : int option;  (** of private ancillas *)
  tail : (int * int) list option;
      (** `memory-tails`: the trip's tail (not with `adaptive-pitch`, whose trips at once are k peaks) *)
  loads : Trip_load.load list;  (** one trip's *)
  peaks : int array;  (** of every service in one trip *)
  live : int;  (** the most ancillas one trip holds *)
  most : int;  (** the most trips whose peaks fit every service and the budget together (max_int: no bound) *)
}

let make (ctx : ctx) ~(budget : int option) ~(count : int option) (seg : placed list) (span : int) : t =
  let cap = capacity_of ctx.m in
  let loads = Trip_load.trip_loads seg span in
  let peaks = Trip_load.service_peaks loads and live = Trip_load.live_peak loads in
  let tail =
    if !memory_tails && (not !adaptive_pitch) && live > 0 then Some (Ancilla_tails.trip_tail seg) else None
  in
  let services = Trip_load.most_within cap peaks in
  let most =
    match (budget, tail) with Some b, None when live > 0 -> min services (b / live) | _ -> services
  in
  { seg; span; count; cap; budget; tail; loads; peaks; live; most }

(* `adaptive-pitch=K` bounds the trips in flight too (max_int without K). *)
let at_once t : int = min t.most !adaptive_cap

(* No more trips than may run at once: at any pitch the superposed load is at most the trips in flight times one trip's
   peak. *)
let few_trips t : bool = match t.count with Some c -> c <= at_once t | None -> false

(* A trip is as wide as from its earliest decode window. *)
let width t : int = t.span + seg_lead t.seg

(* The least pitch, from [pitch] on, that the VM admits.  It charges min(count, ceil(width/P)) trips, each its whole peak
   over the whole trip, whether or not the uses meet in time; so the pitch keeps that product within the machine and the
   budget. *)
let widen t (pitch : int) : int =
  let trips = at_once t in
  if trips = max_int || few_trips t then pitch else max pitch (Integers.ceil_div (width t) (max 1 trips))

(* Past the trip's width no two trips overlap; at the width itself only when the trip reaches back (a decode window): a
   plain loop at the pitch [span] would be charged two trips. *)
let serial t (pitch : int) : bool = pitch > width t || (pitch = width t && width t = t.span)

(* Do the trips [pitch] apart fit every service and the budget?  A few trips always do, and need not be superposed (up to
   513 copies of the whole trip at the least pitch: hours for GE2021).  With a tail, the ancillas in flight are bounded by
   its sum, as the VM charges them; the superposed copies count a call as a box at its peak. *)
let fit t (pitch : int) : bool =
  prof "pipeline fits" @@ fun () ->
  (match (t.tail, t.budget) with Some tail, Some b -> tail_sum tail t.span pitch <= b | _ -> true)
  && (few_trips t
     || Trip_load.fit t.cap
          ~budget:(if t.tail = None then t.budget else None)
          (Trip_load.superposed ?count:t.count t.seg pitch t.span))
