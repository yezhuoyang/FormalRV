(* Re-run the listing checkers (L1, L2, L3, C5, C6, K6) on a listing that the compiler saved.

     SYSC_DUMP_LISTING=DUMP qec_sys_staged ...
     sysc_listing_replay DUMP

   A paper listing takes minutes to compile and seconds to check; this is how the checkers are developed and how a
   refusal is examined.  The dump must be read by a binary built from the same sources as the one that wrote it.

   Environment variables choose a part of the checks, one unit or a planted fault; each module of `listing_replay` lists
   its own:

     Replay_settings          the options, the parameter point and the carried preconditions of the compile
     Replay_allocation        C5 alone, on a C5 dump
     Replay_schedule          spans, kept operations, trips
     Replay_listing_checks    L1, L2, L2b, L3
     Replay_faults            the controls
     SYSC_REPLAY_QUBITS=file  the `qubits` of the derived contracts at that parameter point, without the compile;
                              SYSC_REPLAY_REGION=1 by region
     SYSC_RENDER=path         the listing as text (a refused compile writes none)

   The exit code is 0 when every check passes, 1 when one refuses, 3 when only a part was run. *)

open Formalrv_compile
open Listing_replay
open Replayed_listing

let partial = 3
let when_set name f = Option.iter f (Sys.getenv_opt name)

let read (path : string) : Replayed_listing.t =
  let checked, file = Listing_dump.read path in
  Replay_settings.set_point checked.lasc;
  (* what `Listing_report` sets before it checks: a part of the checks does not go through it *)
  Expand_env.file_codes := if Qec_families.is_multi checked.lqec then checked.lqec.codes else [];
  Operation_durations.charged := Some (Operation_durations.on_machine checked.lmachine);
  { checked; file }

let print_qubits (l : Replayed_listing.t) (point : string) : unit =
  let region = switch_on "SYSC_REPLAY_REGION" and params = Point_file.read_numbers point in
  List.iter print_endline
    (Gexpr.with_physical_fold_cache (fun () -> Qubits_replay.qubits_replay ~region ~params l.checked l.file))

let render (l : Replayed_listing.t) (path : string) : unit =
  Out_channel.with_open_bin path (fun channel -> output_string channel (Sys_render.render l.file))

(* Every check, as at the end of a compile; false when one refuses. *)
let check_all (l : Replayed_listing.t) : bool =
  let started = Unix.gettimeofday () in
  let seconds () = Unix.gettimeofday () -. started in
  match Gexpr.with_physical_fold_cache (fun () -> Listing_report.listing_report l.checked l.file) with
  | exception Sysc_ir.Refused m ->
      Printf.printf "refused in %.1f s: %s\n" (seconds ()) m;
      false
  | lines ->
      List.iter print_endline lines;
      if switch_on "SYSC_SPAN_DETAIL" then Replay_schedule.print_open_spans l;
      Replay_schedule.print_first 20 "C6 VIOLATED: " Order_report.current.violations;
      Printf.printf "accepted in %.1f s (%d case splits, %d prover control evaluations)\n" (seconds ())
        !Sysc_prove.splits !Sysc_prove.controls;
      Printf.printf "simplex certificates: %d re-checked with integers, %d withdrawn\n"
        !Farkas_certificates.leaves_checked !Farkas_certificates.leaves_rejected;
      true

let () =
  let path =
    match Array.to_list Sys.argv with
    | [ _; path ] -> path
    | _ ->
        prerr_endline "usage: sysc_listing_replay dump";
        exit 2
  in
  (* the same normal form of printed operands as at compile time *)
  Canon_emit.enable ();
  Replay_settings.set_options ();
  Replay_settings.report_progress ();
  if switch_on "SYSC_REPLAY_C5" then begin
    Replay_allocation.run path;
    exit 0
  end;
  Replay_settings.set_requires ();
  let listing = read path in
  let alone name run code =
    when_set name (fun text ->
        run listing text;
        exit code)
  in
  alone "SYSC_REPLAY_QUBITS" print_qubits 0;
  when_set "SYSC_RENDER" (render listing);
  alone "SYSC_REPLAY_SPANS" Replay_schedule.run_spans partial;
  alone "SYSC_REPLAY_K6" Replay_schedule.run_kept partial;
  alone "SYSC_REPLAY_TRIPS" Replay_schedule.run_trips partial;
  let helpers = Replay_listing_checks.helpers listing in
  let demand = Replay_listing_checks.demand listing in
  let blocks = Replay_listing_checks.round_blocks listing in
  let listing =
    Option.fold ~none:listing
      ~some:(fun fault -> { listing with file = Replay_faults.read_later listing.file fault })
      (Sys.getenv_opt "SYSC_L3_MUTATE")
  in
  let records = Replay_listing_checks.records listing in
  if helpers || demand || blocks || records then exit partial;
  if not (check_all listing) then exit 1
