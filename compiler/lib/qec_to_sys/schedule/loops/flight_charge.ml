(* Overlapping trips of a loop, checked against the machine and added to the unit's peaks as the VM charges them: the
   trips in flight, each at one trip's peak, over the whole loop. *)

open Gexpr
module M = Sysc_machine
open Service_load
open Derived_contract
open Packed_items
open Footprints
open Loop_windows
open Conflicts

type t = {
  scope : Body_scope.t;
  at : idx;  (** the loop's start *)
  before : hold list;  (** the decoders held by what was placed before it *)
  count : idx;  (** its trips, hi - lo *)
  flight : Flight_limits.t;
}

(* `derive-contracts`: the printed peaks of [k] trips at once, and of what was placed before the loop under their decode
   windows.  The decoders the trips hold, where holds are tracked *)
let print_peaks { scope; at; before; count; flight } (k : int) : int option =
  let printed = Trip_load.printed_peaks flight.seg in
  Body_scope.printed_trips scope ~count k printed (Trip_load.patch_peak flight.seg);
  if not (!derive_contracts && tracks_holds ()) then None
  else begin
    let k = match Sysc_box.upper (loop_env ()) (fold count) with Some c -> min k c | None -> k in
    let held = k * printed.(2) in
    let earlier = peak_of (window_holds ~env:(loop_env ()) at (seg_lead flight.seg) before) in
    if earlier > 0 then raise_decoders (held + earlier);
    Some held
  end

(* [k] trips in flight, holding [ancillas] together *)
let charge t ~(k : int) ~(ancillas : int) : int option =
  raise_unit_peaks ~times:k t.flight.peaks;
  let held = print_peaks t k in
  if t.flight.live > 0 then note_peak (Option.map (fun live -> live + ancillas) !(t.scope.live));
  held

(* [k] trips at once: their load is k times one trip's (no copies). *)
let together t (k : int) : int option =
  let { Flight_limits.loads; budget; live; _ } = t.flight in
  c6_segment (check_capacity_of t.scope.ctx.m)
    ~budget:(Option.map (fun b -> (b, 0)) budget)
    (List.map (fun (start, dur, d, dl) -> (start, dur, Array.map (fun x -> k * x) d, k * dl)) loads);
  charge t ~k ~ancillas:(k * live)

(* [k] trips in flight, each at its peak: an upper bound of their superposed load *)
let check_peaks { scope; flight = { peaks; live; _ }; _ } ~(budget : int option) (k : int) : unit =
  let cap = check_capacity_of scope.ctx.m in
  Array.iteri
    (fun i peak ->
      if k * peak > cap.(i) then begin
        let over =
          Printf.sprintf "%s load %d of %d overlapping trips exceeds the machine's %d" M.service_names.(i)
            (k * peak) k cap.(i)
        in
        last_over := Some (i, (k * peak) - cap.(i), over);
        refuse "%s" over
      end)
    peaks;
  (match budget with
  | Some b when k * live > b ->
      refuse "%d live ancillas of %d overlapping trips exceed the budget %d" (k * live) k b
  | _ -> ());
  incr c6_checked

(* The trips [pitch] apart: their superposed load is checked again copy by copy while that is cheap, else by its bound. *)
let apart t (pitch : int) : int option =
  let { Flight_limits.seg; span; count; budget; tail; live; _ } = t.flight in
  let k = Trip_load.in_flight ?count seg ~span pitch in
  let budget = if tail = None then budget else None in
  if (k + 1) * List.length seg <= 65536 then
    c6_segment (check_capacity_of t.scope.ctx.m)
      ~budget:(Option.map (fun b -> (b, 0)) budget)
      (Trip_load.superposed ?count seg pitch span)
  else check_peaks t ~budget k;
  charge t ~k ~ancillas:(match tail with Some steps -> tail_sum steps span pitch | None -> k * live)
