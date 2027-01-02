(* The checks of the clocks on some units only (a paper listing's full checks take hours).

     SYSC_REPLAY_SPANS=a,b   the declared spans (C6); `program` checks the span arguments of the program's calls
     SYSC_REPLAY_K6=a,b      K6, with the order of dependent operations (C6)
     SYSC_REPLAY_TRIPS=1     the order of dependent operations of different trips (C6), on every unit; `a,b`: on these;
                             `-a,b`: on every unit but these.  As in the compile, the span check of the same units runs
                             first: it is what proves a declared-step loop's trips serial
     SYSC_TRIPS_SHOW=n       the first n open trip pairs (default 40)
     SYSC_SPAN_DETAIL=1      after the full checks: the open spans in full (the report shows the first 12) *)

open Formalrv_compile
open Replayed_listing

(* C6 on the declared spans of the units [only], or of all; the seconds it took. *)
let spans ?only (l : t) : Presence_bounds.span_report * float =
  let report = { Presence_bounds.span_proved = 0; span_not_compared = 0; span_open = [] } in
  let with_program = match only with None -> true | Some names -> List.mem "program" names in
  let program = if with_program then Some l.file.body else None in
  let (), seconds =
    timed (fun () -> Declared_spans.c6_spans ~dur:(durations l) ?only ?program report l.file.gadgets)
  in
  (report, seconds)

let print_spans (title : string) ((r : Presence_bounds.span_report), seconds) : unit =
  Printf.printf "C6 spans (%s): %d proved, %d not compared, %d not proved, %.1f s\n%!" title r.span_proved
    r.span_not_compared (List.length r.span_open) seconds;
  if !Span_scope.proved_at_point > 0 then
    Printf.printf "C6 spans at the parameter point: %d of those\n%!" !Span_scope.proved_at_point

let print_first n title lines : unit =
  List.iteri (fun i m -> if i < n then print_endline (title ^ m)) (List.rev lines)

let run_spans (l : t) (text : string) : unit =
  let report, seconds = spans ~only:(units_named l text) l in
  print_spans text (report, seconds);
  print_first 400 "C6 SPAN DETAIL: " report.span_open

let print_open_spans (l : t) : unit =
  let report, _ = spans l in
  print_first max_int "C6 SPAN DETAIL: " report.span_open

(* K6 of one unit against its body in the listing *)
let keeps (l : t) (file : Sys_ast.sys_file) (u : Sysc_ir.unit_) : string =
  let body =
    if u.uprogram then Some file.body
    else
      List.find_opt (fun (g : Sys_ast.gadget) -> g.gname = u.uname) file.gadgets
      |> Option.map (fun (g : Sys_ast.gadget) -> g.gbody)
  in
  let recursive name = List.mem name l.checked.lrecursive in
  match body with
  | None -> "the listing has no such unit"
  | Some body -> (
      match Gexpr.with_physical_fold_cache (fun () -> Kept_schedule.k6 ~recursive u.uname u.ubody body) with
      | () -> "kept"
      | exception Canonical_keys.Changed m -> "REFUSED: " ^ m)

let run_kept (l : t) (text : string) : unit =
  let only = units_named l text in
  let units = List.filter (fun (u : Sysc_ir.unit_) -> List.mem u.uname only) l.checked.lasc in
  if units = [] then begin
    Printf.printf "K6: NO UNIT SELECTED (none of %s is a kept unit of the dump)\n%!" text;
    exit 2
  end;
  let file =
    Option.fold ~none:l.file ~some:(Replay_faults.start_earlier l.file) (Sys.getenv_opt "SYSC_K6_MUTATE")
  in
  Call_footprints.read_listing file.gadgets;
  let report = Order_report.current in
  Order_report.reset ();
  List.iter
    (fun (u : Sysc_ir.unit_) ->
      let verdict, seconds = timed (fun () -> keeps l file u) in
      Printf.printf "K6+C6 %s: %s, %.1f s\n%!" u.uname verdict seconds)
    units;
  Printf.printf "C6 dependences (partial: %s): %d orderings proved, %d not compared, %d violated\n" text
    report.ordered report.not_compared (List.length report.violations);
  print_first 3 "C6 VIOLATED: " report.violations

let trip_units (l : t) (text : string) : string list option =
  if text = "1" then None
  else if text.[0] = '-' then
    let skipped = names (String.sub text 1 (String.length text - 1)) in
    Some (List.filter (fun name -> not (List.mem name skipped)) (all_units l))
  else Some (names text)

(* Under the physical fold cache, as the compile runs C6 (without it a replay of a sum-heavy unit took minutes where the
   compile took seconds). *)
let run_trips (l : t) (text : string) : unit =
  Gexpr.with_physical_fold_cache @@ fun () ->
  let only = trip_units l text in
  let chosen name = match only with None -> true | Some names -> List.mem name names in
  print_spans "before trips" (spans ?only l);
  Call_footprints.read_listing l.file.gadgets;
  let file = if switch_on "SYSC_TRIPS_MUTATE" then Replay_faults.halve_periods l.file else l.file in
  let report = Trip_order.report () in
  let check name body = if chosen name then Trip_order.c6_trips ~dur:(durations l) report name body in
  let (), seconds =
    timed (fun () ->
        List.iter (fun (g : Sys_ast.gadget) -> check g.gname g.gbody) file.gadgets;
        check "program" file.body)
  in
  Printf.printf
    "C6 trips: %d conflicting trip pairs compared, %d loops not compared, %d not proved, %d unverified, %.1f s\n"
    report.pairs report.not_compared (List.length report.conflicts) (List.length report.unverified) seconds;
  print_first max_int "C6 TRIP UNVERIFIED: " report.unverified;
  let shown = Option.fold ~none:40 ~some:int_of_string (Sys.getenv_opt "SYSC_TRIPS_SHOW") in
  print_first shown "C6 TRIP OPEN: " report.conflicts
