(* The end of a segment, which places its items; and a barrier, which ends the segment before it. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Dependences
open Service_load
open Derived_contract
open Schedule_profile
open Span_bounds
open Footprints
open Packed_items
open Loop_windows
open Body_scope

let flush ({ ctx; budget; out; base; seg; live; shadow; sym_open; restore; segments; _ } as scope : t) : unit =
  prof "segment placement" @@ fun () ->
    let ops = List.rev !seg in
    let items = Array.of_list (if !yield_decodes then yield ctx ops else ops) in
    seg := [];
    if Array.length items > 0 then begin
      let segment = Segment_state.create scope in
      let live0 = segment.live0 in
      let placement = Early_placement.place_all segment items in
      Late_placement.run segment items placement;
      let placed = Array.map2 (fun emit t -> emit t) placement.emit_at placement.start in
      Array.iteri (fun i v -> unit_peaks.(i) <- max unit_peaks.(i) v) (segment_peaks ());
      note_peak (Option.map (fun l -> l + IM.fold (fun _ v acc -> max acc v) !live_profile 0) live0);
      if !derive_contracts then Segment_contract.derive segment;
      let held = Segment_contract.held_loads segment in
      prof "c6_segment" (fun () ->
        c6_segment (check_capacity_of ctx.m)
          ~budget:(match budget, live0 with Some b, Some l -> Some (b, l) | _ -> None)
          (held @ List.map (fun (_, t, dur, _, d, dl) -> (t, dur, d, dl)) !(segment.infos)));
      if !patch_loads && !derive_contracts then Segment_contract.combine_patch_loads segment held;
      let after = Option.map (fun l -> List.fold_left (fun a (_, d) -> a + d) l !live_events) in
      live := after !live;
      shadow := after !shadow;
      if !restore && !sym_open = 0 then (live := !shadow; restore := false);
      segments := List.rev_map (Segment_contract.log_entry segment) !(segment.infos) :: !segments;
      out := List.rev_append (Array.to_list placed) !out;
      if tracks_holds () then Segment_contract.log_holds segment;
      base := fold (Add (!base, Lit !(segment.finish)))
    end;
    stmt_decoders := 0

(* a statement's accesses from [start] to the end of the scope so far; none known clears [ok] *)
let log_statement { ctx; base; _ } log ok source start =
  match Option.bind source (summarize ctx.formals) with
  | Some fps ->
      let acc = List.map access_of fps in
      log := (acc, start, !base) :: !log
  | None -> ok := false

let barrier ({ out; base; patch; barriers; _ } as scope : t) ?(ledger = false) ?(lead = 0) (prog, span) : unit =
  let own = !stmt_decoders in
  flush scope; incr barriers; out := prog :: !out;
  let start = !base in
  base := clean (Add (!base, span_bound span));
  (* `software-frames`: a loop, guard or dispatch whose body writes the ledger exports its guards' reads up to
     its end; what follows starts one ns later (`ledger_writers`), and after a loop also its trips' lead
     (`ledger_lead`) *)
  if ledger && !software_frames then base := fold (Add (!base, Lit (1 + lead)));
  (* F82: the statement's decoders over its span (a loop records its own, `loop_at`) *)
  if tracks_holds () && own > 0 then holds := { h_from = start; h_to = !base; h_dec = own } :: !holds;
  if !derive_contracts && !win_depth = 1 then begin
    (match lit start, !first_block with
     | Some b, None -> first_block := Some b
     | Some b, Some f -> first_block := Some (min f b)
     | None, _ -> ());
    (* a statement run while a maintained patch is held is charged that patch's load *)
    if !busy_flag || !patch <> Some 0 then busy_log := (start, !base) :: !busy_log
  end;
  if !win_depth = 1 then log_statement scope win_log win_ok !win_item start;
  if !win_depth = !gwin_depth then log_statement scope gwin_log gwin_ok !gwin_item start
