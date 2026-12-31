(* The first placement of a segment: its items in program order, each at its earliest start.  A placed item is its
   start and its listing as a function of the start, which the late placement may still move. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Dependences
open Service_load
open Schedule_profile
open Span_bounds
open Footprints
open Packed_items
open Loop_windows
open Body_scope
open Segment_state

(* the earliest start from [earliest] on where the services fit ([probe]) and [n] more live ancillas stay within the
   budget [b], [l0] of them live when the segment starts *)
let budgeted_start ~what ~probe b l0 n earliest =
  if l0 + n > b then refuse "%s %d ancillas exceeds the live-qubit budget %d (%d already live)" what n b l0;
  let rec go t =
    let t = probe t in
    if live_fits b l0 t n then t
    else
      match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
      | [] -> refuse "no schedule keeps the live-qubit budget %d" b
      | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l)
  in
  go earliest

(* `patch-loads`: the maintenance of the blocks a request opens, or a release closes, at [t] *)
let track_load { held_at; carried; _ } o held_load t =
  match (o, !patch_maintenance) with
  | ReqA (b, _, true), Some _ when !patch_loads ->
      Option.iter
        (fun l ->
          open_load l t 1;
          Hashtbl.replace held_at (fold b) l)
        held_load
  | RelA (b, n, true), Some _ when !patch_loads -> (
      match Hashtbl.find_opt held_at (fold b) with
      | Some l ->
          open_load l t (-1);
          Hashtbl.remove held_at (fold b)
      | None -> (
          (* a block of the segment's start: its load from here on *)
          match (lit n, !patch_maintenance) with
          | Some k, Some (block, load) when !carried > 0 ->
              let blocks = min !carried ((k + block - 1) / block) in
              open_load (Array.map (fun v -> v * blocks) load) t (-1);
              carried := !carried - blocks
          | _ -> ()))
  | _ -> ()

let place_op ({ scope; routes; finish; infos; _ } as segment) (o, f) =
  let { ctx; budget; base; live; _ } = scope in
  let dur = match lit f.dur with Some d -> d | None -> assert false in
  let acc = accesses ctx o in
  let license = match o with G2 (_, a, b) -> Route_licences.license routes a b | _ -> None in
  let invalidates = match o with Route _ | ReqA _ | RelA _ | Magic _ -> true | _ -> false in
  let earliest = List.fold_left (fun r a -> max r (ready a)) 0 acc in
  let earliest =
    if invalidates then List.fold_left (fun r a -> max r (Route_licences.bound routes a)) earliest acc
    else earliest
  in
  (* `stream-records`: a band's rounds can run faster than the code's round its window is read at (a cat
     at its own pitch), so the rounds do not place the decode past its window, which the VM asks of a frame *)
  let earliest = if !stream_records then max earliest (item_lead (SOp (o, f))) else earliest in
  (match o with Route qs -> Route_licences.add routes qs acc | _ -> ());
  let d = match f.demand with Some d -> d | None -> assert false in
  (* `factory-supply`: one factory slot over [t, t + output_period), which the unit's span holds;
     the output is held for `dur` only *)
  let slot = match o with Magic (k, _, _) -> M.slot_ns ctx.m k | _ -> None in
  let d =
    if slot = None then d
    else
      let s = Array.copy d in
      s.(1) <- 1;
      s
  in
  let hold = dur in
  let dur = match slot with Some p -> max p dur | None -> dur in
  let grow =
    match o with
    | ReqA (_, n, p) -> request_live n p
    | Magic (_, _, work) -> Some (List.length work)
    | _ -> Some 0
  in
  let held_load =
    match (o, !patch_maintenance) with
    | ReqA (_, n, true), Some (block, load) when !patch_loads ->
        Option.map (fun k -> Array.map (fun v -> v * ((k + block - 1) / block)) load) (lit n)
    | _ -> None
  in
  let earliest = match held_load with Some l -> place_holding ctx d l earliest dur | None -> earliest in
  let t =
    match (budget, !live, grow) with
    | Some b, Some l0, Some n when n > 0 ->
        let t =
          budgeted_start ~what:"a request of" ~probe:(fun t -> place_probe ctx d t dur) b l0 n earliest
        in
        commit d t dur;
        t
    | _ -> place_lead ctx d earliest dur (lead_of f)
  in
  track_load segment o held_load t;
  (match (o, grow) with
  | (ReqA _ | Magic _), Some n when n > 0 -> note_live t n
  | RelA (_, n, p), _ -> (
      match request_live n p with Some k -> note_live t (-k) | None -> release_sym scope)
  | ReqA (_, n, _), None -> request_sym scope ~what:(pp n) ~size:n ()
  | _ -> ());
  List.iter (fun a -> record a (t + hold)) acc;
  (match license with Some r -> Route_licences.credit routes r (t + hold) | None -> ());
  let dl =
    match (o, grow) with
    | (ReqA _ | Magic _), Some n -> n
    | RelA (_, n, p), _ -> ( match request_live n p with Some k -> -k | None -> 0)
    | _ -> 0
  in
  infos :=
    (SOp (o, f), t, dur, (match o with Route _ -> Some (routes.next - 1) | _ -> None), d, dl) :: !infos;
  finish := max !finish (t + dur);
  (t, fun t -> emit o f (fold (Add (!base, Lit t))))

(* A packed call: its footprint as writes over its window, its contract profile as demand, its private ancillas live
   over its window. *)
let place_call ({ scope; routes; _ } as segment) (pk : packed) =
  let { ctx; budget; base; live; _ } = scope in
  if exact_peak_at ctx pk.pname pk.pargs = None then begin
    if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None && !unit_peak_exact then
      Printf.eprintf "[peak] %s: inexact at the packed call of %s\n%!" !current_unit pk.pname;
    unit_peak_exact := false
  end;
  let acc = pk.pacc and dur = pk.pspan and d = pk.pdemand and n = pk.pslots in
  (* `call-windows`: access p is used in [fst w.(p), snd w.(p)) of the call's span *)
  let win = if !call_windows then Hashtbl.find_opt windows pk.pname else None in
  let win = match win with Some w when Array.length w = List.length acc -> Some w | _ -> None in
  let opens p = match win with Some w -> fst w.(p) | None -> 0
  and closes p = match win with Some w -> snd w.(p) | None -> dur in
  let earliest =
    List.fold_left max 0
      (List.mapi (fun p a -> max 0 (max (ready a) (Route_licences.bound routes a) - opens p)) acc)
  in
  let t =
    match (budget, !live) with
    | Some b, Some l0 when n > 0 ->
        let t =
          budgeted_start ~what:"a call opening" ~probe:(fun t -> place_probe ctx d t dur) b l0 n earliest
        in
        commit d t dur;
        t
    | _ when n > 0 -> refuse "a packed call opening ancillas needs a live budget"
    | _ -> place ctx d earliest dur
  in
  List.iteri (fun p a -> record a (t + closes p)) acc;
  add_window segment (SCall pk) t dur d n;
  (t, fun t -> S.Call (pk.pname, call_args ctx pk.pname pk.pargs, fold (Add (!base, Lit t))))

(* A packed loop: as a packed call, its listing shifted to its start. *)
let place_loop ({ scope; routes; _ } as segment) ?(after = 0) (lp : lpacked) =
  let { ctx; budget; base; live; _ } = scope in
  let acc = lp.lacc and dur = lp.lspan and d = lp.ldemand and n = lp.lslots in
  let earliest =
    List.fold_left (fun r a -> max (max r (ready a)) (Route_licences.bound routes a)) after acc
  in
  let t =
    match (budget, !live) with
    | Some b, Some l0 when n > 0 ->
        let t =
          budgeted_start ~what:"a loop holding"
            ~probe:(fun t -> probe_lead ctx d t dur lp.llead)
            b l0 n earliest
        in
        commit_lead d t dur lp.llead 1;
        t
    | _ when n > 0 -> refuse "a packed loop holding ancillas needs a live budget"
    | _ -> place_lead ctx d earliest dur lp.llead
  in
  List.iter (fun a -> record a (t + dur)) acc;
  add_window segment (SLoop lp) t dur d n;
  ( t,
    fun t ->
      let at = fold (Add (!base, Lit t)) in
      S.map_indices (fun e -> if occurs lp.lvar e then clean (subst_idx [ (lp.lvar, at) ] e) else e) lp.lprog
  )

type placement = {
  emit_at : (int -> S.prog) array (* an item's listing at its start *);
  start : int array;
  entry : int array (* the position of an item's last entry in `infos`, from the oldest *);
  guard_of : int array (* the guard that reads the selector an item computes, or -1 *);
}

let item_span = function
  | SOp (_, f) -> ( match lit f.dur with Some d -> d | None -> 0)
  | SCall pk -> pk.pspan
  | SLoop lp -> lp.lspan

(* A packed guard starts no earlier than the read of its selector ends (`selector_reads`), and the late placement keeps
   the read before it.  Without this the body starts when the selector's cells are decoded, without the read's time, and
   the late placement moves the read to the segment's end (F67).  Reads of one selector do not wait for one another, so
   guards on one selector still run side by side. *)
let place_all (segment : t) (items : item array) : placement =
  let read_of, guard_of = selector_reads (Array.map Option.some items) in
  let ends = Array.make (Array.length items) 0 in
  let entry = Array.make (Array.length items) 0 in
  let placed =
    prof "placement items" (fun () ->
        Array.mapi
          (fun j it ->
            let ((t, _) as r) =
              match it with
              | SOp (o, f) -> place_op segment (o, f)
              | SCall pk -> place_call segment pk
              | SLoop lp ->
                  place_loop segment ?after:(if read_of.(j) >= 0 then Some ends.(read_of.(j)) else None) lp
            in
            ends.(j) <- t + item_span it;
            entry.(j) <-
              ((if j = 0 then -1 else entry.(j - 1))
              + match it with (SCall { pslots = n; _ } | SLoop { lslots = n; _ }) when n > 0 -> 2 | _ -> 1);
            r)
          items)
  in
  { emit_at = Array.map snd placed; start = Array.map fst placed; entry; guard_of }
