(* A loop scheduled from a given start: trips that overlap, independent trips, or one trip after another. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Service_demand
open Service_load
open Derived_contract
open Schedule_profile
open Span_bounds
open Packed_items
open Loop_windows
open Loop_clocks
open Conflicts
open Body_scope

type scheduled = {
  prog : S.prog;
  length : idx;
  live : int option;  (** the live count its body leaves, relative to its entry *)
  trip : idx;  (** one trip's span *)
  held : int option;
      (** the decoders that overlapping trips hold together, where holds are tracked; None: a trip's holds are
          its body's *)
}

(* The body in its loop: in a unit with facts it also knows its index's range. *)
let schedule_body scope at v lo hi body =
  with_enclosing v lo hi @@ fun () ->
  if Linear_bounds.has_facts () then
    Scope_facts.with_more_facts ~frames:false ~terms:[ Var v ] (Loop_range.inside v lo hi) (fun () ->
        nested scope at body)
  else nested scope at body

(* The one segment that the body scheduled last consists of, itself or as a presence loop around it *)
let only_segment () : placed list option =
  match (!last_body, !last_presence) with (0, [ seg ]), _ | (1, []), Some seg -> Some seg | _ -> None

let overlapping ({ ctx; _ } as scope) v lo hi ~(span : int option) : Pipelining.piped option =
  match (span, only_segment ()) with
  | Some span, Some seg when not (List.mem v (expr_vars lo @ expr_vars hi) || at_most_one lo hi) ->
      prof "pipeline" (fun () -> Pipelining.pipeline ctx ~budget:(inner_budget scope) v lo hi seg span)
  | _ -> None

let schedule_loop (scope : t) ~(before : hold list) (at : idx) v lo hi body : scheduled =
  let (listing, finish, live), counts, plain_counts =
    noting_pipelined (fun () -> schedule_body scope at v lo hi body)
  in
  let span = span_bound (relative_span finish at) in
  let trip = Table_numbers.common_trip v lo hi span in
  let single = at_most_one lo hi in
  let clocked =
    !trip_clocks
    && List.mem v (expr_vars trip)
    && clockable v trip
    && not (List.mem v (expr_vars lo @ expr_vars hi @ counts))
  in
  let widest = lazy (prof "period bound" (fun () -> Sysc_alloc.bound_over ~v ~lo ~hi trip)) in
  frames_only_loop := !frame_layers && only_frames body;
  let may_overlap =
    (!pipeline_loops || Hashtbl.mem Expand_checks.decode_binders v)
    && (not (Hashtbl.mem Joined_runs.seam_staggered v))
    && not clocked
  in
  let found = if may_overlap then overlapping scope v lo hi ~span:(literal (Lazy.force widest)) else None in
  (last_presence := match !last_body with 0, [ seg ] when single -> Some seg | _ -> None);
  let independent =
    if !independent_trips && found = None && not (clocked || single) then
      Independent_loops.independent_loop scope v lo hi body span live
    else None
  in
  if found <> None || independent <> None then note_pipelined lo hi;
  let period, length, held =
    match (found, independent) with
    | Some found, _ ->
        let charge : Flight_charge.t = { scope; at; before; count = Sub (hi, lo); flight = found.flight } in
        Overlapped_loop.schedule charge v (count_bound lo hi) found
    | None, Some (period, length) -> (period, length, None)
    | None, None ->
        let period, length = Serial_loop.schedule ~clocked ~counts:plain_counts ~widest v lo hi span in
        (period, length, None)
  in
  { prog = S.ForRange (v, lo, hi, period, listing); length; live; trip; held }

(* F82: trips one after another, trip v from [at] to [at] + [trip], whose streamed decodes open windows: the next trip's
   windows that open before it ([body]'s holds that may start before [at]) overlap what this trip may still hold in its
   last nanoseconds. *)
let charge_next_windows at v lo hi ~(trip : idx) (body : hold list) : unit =
  let env = with_enclosing v lo hi loop_env in
  let opening = List.filter (fun h -> not (at_most ~env at h.h_from)) body in
  if opening <> [] then begin
    let before h = match offset_from at h.h_from with Some offset -> -offset | None -> !longest_window in
    let lead = List.fold_left (fun m h -> max m (before h)) 0 opening in
    let this = window_holds ~env (fold (Add (at, trip))) lead body in
    let both = peak_of (this @ window_holds ~env at lead opening) in
    if both > 0 then raise_decoders both
  end

(* The loop, with the decoders it holds from its start to its end (F82) *)
let loop_with_holds (scope : t) (at : idx) v lo hi body : scheduled =
  if not (tracks_holds ()) then schedule_loop scope ~before:[] at v lo hi body
  else begin
    let before = !holds and streamed = !streamed_placed in
    let loop = schedule_loop scope ~before at v lo hi body in
    let body_holds = holds_since before !holds in
    let held = match loop.held with Some n -> n | None -> holds_peak at body_holds in
    if loop.held = None && !streamed_placed > streamed && not (at_most_one lo hi) then
      charge_next_windows at v lo hi ~trip:loop.trip body_holds;
    holds := { h_from = at; h_to = fold (Add (at, loop.length)); h_dec = held } :: before;
    stmt_decoders := 0;
    loop
  end

(* [target] written as [by] in the sums, products and quotients of [e]; None when it is not there *)
let rewritten ~(target : idx) ~(by : idx) (e : idx) : idx option =
  let found = ref false in
  let rec go e =
    if e = target then begin
      found := true;
      by
    end
    else match e with Add _ | Sub _ | Mul _ | Div _ | Mod _ -> map_children go e | e -> e
  in
  let e = go e in
  if !found then Some e else None

(* The loop from [at]: its listing, its length, and the live count its body leaves relative to its entry.  `set-bits`: a
   presence loop on a point table's bit, `for v < T[e]/2^k % 2`, lasts its bound read through the bits table, so an
   enclosing loop's trip span reads its index by a table read. *)
let loop_at (scope : t) (at : idx) v lo hi body : S.prog * idx * int option =
  let { prog; length; live; _ } = loop_with_holds scope at v lo hi body in
  let bit =
    if fold lo = Lit 0 then selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) hi else None
  in
  let through_bits = Option.bind bit (fun by -> rewritten ~target:(fold hi) ~by (fold length)) in
  match through_bits with
  | Some e when not (List.mem v (expr_vars e)) -> (prog, fold e, live)
  | _ -> (prog, length, live)
