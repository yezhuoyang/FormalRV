(* C5 alone: with SYSC_REPLAY_C5=1 the dump is a C5 dump (SYSC_C5_DUMP), and every open separation is printed.

     SYSC_C5_UNITS=a,b            these units only
     SYSC_REPLAY_C5_EXCEPT=a,b    every unit but these (a long paper C5 in parts)
     SYSC_REPLAY_TABLE=name       first the first 80 entries of that listing table *)

open Formalrv_compile

let print_table tables name : unit =
  match List.assoc_opt name tables with
  | None -> Printf.printf "table %s: none\n%!" name
  | Some table ->
      let shown = Array.to_list (Array.sub table 0 (min 80 (Array.length table))) in
      Printf.printf "table %s (%d entries): %s\n%!" name (Array.length table)
        (String.concat " " (List.map string_of_int shown))

let run (path : string) : unit =
  let ((inputs, tables, explicit) : Allocation_stage.c5_dump) = Stage_trace.read_dump path in
  Listing_dump.restore_state tables explicit;
  Option.iter (print_table tables) (Sys.getenv_opt "SYSC_REPLAY_TABLE");
  Replay_settings.set_point inputs.c5_units;
  let leave_out text =
    let units = List.map (fun (u : Sysc_ir.unit_) -> u.uname) inputs.c5_units in
    let left = List.filter (fun u -> not (List.mem u (Replayed_listing.names text))) units in
    Unix.putenv "SYSC_C5_UNITS" (String.concat "," left)
  in
  Option.iter leave_out (Sys.getenv_opt "SYSC_REPLAY_C5_EXCEPT");
  let r, seconds =
    Replayed_listing.timed (fun () -> Gexpr.with_physical_fold_cache (fun () -> Allocation_stage.run inputs))
  in
  Printf.printf "C5 allocation: %d separations proved, %d not proved, %.1f s\n" r.separations
    (List.length r.unproved) seconds;
  if !Allocation_overlap.proved_at_point > 0 then
    Printf.printf "C5 at the parameter point: %d of those separations\n" !Allocation_overlap.proved_at_point;
  List.iter (fun m -> print_endline ("C5 not proved: " ^ m)) (List.rev r.unproved)
