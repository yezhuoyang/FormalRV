(* What a placed segment adds to the unit's contract: its printed peaks, the window in which it holds a service
   (`derive-contracts`), the maintenance of the blocks it holds (`reserve-maintenance`), and the windows of its accesses
   and of its decoders. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Service_load
open Derived_contract
open Footprints
open Packed_items
open Loop_windows
open Conflicts
open Pipelining
open Body_scope
open Segment_state

let entry_end m (_, t, dur, _, _, _) = max m (t + dur)

(* an entry's services as printed *)
let printed (it, _, dur, _, d, _) = if dur = 0 then d else item_printed it d

(* the entries as (start, duration, services, live), every call and packed loop at its printed peaks (C1.4) *)
let printed_sweep ~base infos =
  if not (tracks_holds ()) then
    List.rev_map (fun ((_, t, dur, _, _, dl) as x) -> (t, dur, printed x, dl)) infos
  else begin
    (* F82: each item's decoders from its window's start, and the holds placed before the segment under the windows that
       open before it *)
    let windowed =
      List.concat_map
        (fun ((it, t, dur, _, _, dl) as x) ->
          let d = printed x in
          let l = if d.(2) > 0 then item_lead it else 0 in
          if l = 0 then [ (t, dur, d, dl) ]
          else
            let dec, rest = decoder_part d in
            [ (t - l, dur + l, dec, 0); (t, dur, rest, dl) ])
        infos
    in
    let lead =
      List.fold_left
        (fun m ((it, t, _, _, _, _) as x) -> if (printed x).(2) > 0 then max m (item_lead it - t) else m)
        0 infos
    in
    let earlier = window_holds ~env:(loop_env ()) base lead !holds in
    if earlier <> [] && Lazy.force f82_trace then
      Printf.eprintf "[f82] %s: a segment's windows open %d ns before it over %d holds\n%!" !current_unit lead
        (List.length earlier);
    List.map
      (fun (a, b, n) ->
        let d = M.zero_services () in
        d.(2) <- n;
        (a, b - a, d, 0))
      earlier
    @ windowed
  end

(* a top-level segment's service window (C1.7): its items that hold a service, and the time a maintained patch is held,
   whether or not an operation holds a service then: from its request (the segment's start when it was held before) to
   its release (the segment's end when it is still held).  [before] and [after] are the patch qubits held at its two
   ends. *)
let log_service_window ~base ~before ~after infos =
  let lo = ref max_int and hi = ref 0 in
  List.iter
    (fun ((it, t, dur, _, _, _) as x) ->
      if dur > 0 && has_service (printed x) then (
        lo := min !lo t;
        hi := max !hi (t + dur));
      (* a packed loop is a statement the VM may time by intervals, as a barrier is *)
      match (it, lit base) with
      | SLoop _, Some b when dur > 0 ->
          first_block := Some (match !first_block with Some f -> min f (b + t) | None -> b + t)
      | _ -> ())
    infos;
  let held =
    List.filter_map
      (fun (it, t, _, _, _, _) ->
        match it with
        | SOp (ReqA (_, _, true), _) -> Some (t, false)
        | SOp (RelA (_, _, true), _) -> Some (t, true)
        | _ -> None)
      infos
  in
  if before <> Some 0 || held <> [] then begin
    let from = if before <> Some 0 then 0 else List.fold_left (fun m (t, _) -> min m t) max_int held in
    let until =
      if after <> Some 0 then List.fold_left entry_end 0 infos
      else List.fold_left (fun m (t, released) -> if released then max m t else m) 0 held
    in
    if until > from then (
      lo := min !lo from;
      hi := max !hi until)
  end;
  if !lo < max_int then busy_log := (fold (Add (base, Lit !lo)), fold (Add (base, Lit !hi))) :: !busy_log

(* `derive-contracts`: the segment's printed peaks and its service window *)
let derive { scope = { base; patch; _ }; infos; _ } =
  let base = !base and infos = !infos in
  let item_flag = !busy_flag in
  segment_sweep := printed_sweep ~base infos;
  let peaks = trip_peaks !segment_sweep in
  raise_printed peaks;
  (* the reserved peaks stay at least the printed ones (a caller reserves a callee's) *)
  if tracks_holds () then unit_peaks.(2) <- max unit_peaks.(2) peaks.(2);
  (* a top-level segment is logged below; a nested one marks its enclosing item *)
  if !win_depth = 1 then busy_flag := item_flag;
  let before = !patch in
  (match (before, patch_sweep (List.rev_map (fun (it, t, dur, _, _, _) -> (it, t, dur)) infos)) with
  | Some a, Some (pk, fin) ->
      note_patch (Some (a + pk));
      patch := Some (a + fin)
  | _ ->
      note_patch None;
      patch := None);
  if !win_depth = 1 then log_service_window ~base ~before ~after:!patch infos

(* `reserve-maintenance`: the VM charges every live `patch` block its maintenance, so C6 checks the segment with those
   loads: each request's blocks until its release, and the blocks held when the segment starts from its start, until the
   release of a base no request of the segment opened (to the segment's end for the rest) *)
let held_loads { scope = { held_patches; _ }; infos; _ } =
  match !patch_maintenance with
  | None -> []
  | Some (block, load) -> (
      let span = List.fold_left entry_end 0 !infos in
      let xs = List.rev_map (fun (it, t, _, _, _, _) -> (it, t)) !infos in
      let own, symbolic, open_blocks = request_holds ~block ~load span xs in
      let timed t u b = if u > t && b > 0 then [ (t, u - t, Array.map (fun v -> v * b) load, 0) ] else [] in
      let requested = release_times ~requests:true xs in
      let opened base t =
        List.exists (fun u -> u <= t) (Option.value ~default:[] (Hashtbl.find_opt requested (fold base)))
      in
      let earlier =
        List.filter_map
          (fun (it, t) ->
            match it with
            | SOp (RelA (base, n, true), _) when not (opened base t) ->
                Some (t, Option.map (fun k -> (k + block - 1) / block) (lit n))
            | _ -> None)
          xs
      in
      let early = List.concat_map (fun (t, b) -> match b with Some b -> timed 0 t b | None -> []) earlier in
      match !held_patches with
      | Some held0 when (not symbolic) && List.for_all (fun (_, b) -> b <> None) earlier ->
          let released = List.fold_left (fun a (_, b) -> a + Option.value ~default:0 b) 0 earlier in
          let rest = max 0 (held0 - released) in
          held_patches := Some (rest + open_blocks);
          timed 0 span rest @ early @ own
      | _ ->
          held_patches := None;
          early @ own)

(* `patch-loads`: the unit's peaks with the maintenance of its blocks, and whether they are exact *)
let combine_patch_loads { scope = { held_patches; _ }; infos; _ } held =
  if !held_patches = None then patch_tight_ok := false;
  List.iter
    (fun (it, _, dur, _, _, _) ->
      match it with
      | SCall pk when dur > 0 ->
          if
            Option.join (Hashtbl.find_opt printed_patch_peaks pk.pname) <> Some 0
            && not (Hashtbl.mem patches_in_printed pk.pname)
          then patch_tight_ok := false
      | SLoop lp when dur > 0 -> if lp.lpatch <> Some 0 && not lp.lpatch_tight then patch_tight_ok := false
      | _ -> ())
    !infos;
  let extras =
    List.filter_map
      (fun (it, t, dur, _, _, _) ->
        match it with
        | SCall pk when dur > 0 -> (
            match Hashtbl.find_opt patch_extra pk.pname with
            | Some e when Array.exists (( <> ) 0) e ->
                let l = if e.(2) > 0 && tracks_holds () then item_lead it else 0 in
                Some (t - l, dur + l, e, 0)
            | _ -> None)
        | _ -> None)
      !infos
  in
  Array.iteri
    (fun i x -> patch_combined.(i) <- max patch_combined.(i) x)
    (trip_peaks (held @ !segment_sweep @ extras))

(* the accesses of an item over [t, until), or each over its own window for a call that exports them ([own]) *)
let log_accesses log ({ ctx; base; _ } : Body_scope.t) ~own it t dur until =
  let at u = fold (Add (!base, Lit u)) in
  let acc = window_accesses ctx it in
  let own_windows =
    match it with SCall pk when own && dur > 0 -> Hashtbl.find_opt windows pk.pname | _ -> None
  in
  match own_windows with
  | Some w when Array.length w = List.length acc ->
      List.iteri (fun p a -> log := ([ a ], at (t + fst w.(p)), at (t + snd w.(p))) :: !log) acc
  | _ -> log := (acc, at t, at until) :: !log

(* an entry in the windows of the unit and of the enclosing guard; the entry as the pipeliner reads it *)
let log_entry { scope; routes; _ } (it, t, dur, route, d, dl) : placed =
  let until =
    match route with Some r -> max (t + dur) (Route_licences.last_gate routes r) | None -> t + dur
  in
  if !win_depth = 1 then log_accesses win_log scope ~own:!call_windows it t dur until;
  if !win_depth = !gwin_depth then begin
    (* `spacelike-trips`: a trip called inside a presence loop or a guard logs its own windows, so the loop's window on
       the carry's records is the trip's (else the loop holds them over the whole trip); its release entry (zero
       duration) carries only the live count, as the pipeliner reads it *)
    let own =
      match it with SCall pk -> !spacelike_trips && !call_windows && is_spacelike_trip pk.pname | _ -> false
    in
    if not (own && dur = 0) then log_accesses gwin_log scope ~own it t dur until
  end;
  { p_item = it; p_t = t; p_dur = dur; p_end = until; p_d = d; p_dl = dl }

(* F82: the segment's decoders, each from its window's start *)
let log_holds { scope = { base; _ }; infos; _ } =
  List.iter
    (fun ((it, t, dur, _, _, _) as x) ->
      let p = (printed x).(2) in
      if dur > 0 && p > 0 then begin
        let l = item_lead it in
        let from = if t >= l then fold (Add (!base, Lit (t - l))) else fold (Sub (!base, Lit (l - t))) in
        holds := { h_from = from; h_to = fold (Add (!base, Lit (t + dur))); h_dec = p } :: !holds
      end)
    !infos
