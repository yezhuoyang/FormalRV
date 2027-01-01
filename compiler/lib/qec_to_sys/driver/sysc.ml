(* The staged .qec -> .sysprog compiler (docs/design/QEC_TO_SYS_PASSES.md).

     P1 admit      Sysc_admit      invariants A1-A5 on the .qec
     P2 expand     Sysc_expand     templates over virtual qubits            C2 Sysc_templates.check
     P3 maintain   in P2 or P7     idle maintenance, explicit or background
     P4 syscalls   Sysc_syscall    requests, releases, routes               C4 Sysc_check.syscalls
     P5 allocate   Sysc_alloc      ancilla indices, invented records        C5 Allocation_overlap.c5
     P6 schedule   Sysc_schedule   times, periods, machine services         C6 capacity, dependences, spans
     P7 assemble   this module     headers, spans, machine and spec blocks

   Every stage is a separate function over an explicit IR; a checker failure
   refuses the compilation. *)

open Sysc_ir
open Stage_trace
open Compile_job
open Compile_output

(* A pass is a function of its arguments: every module's counters, tables and memos start as a fresh
   process has them (each module's `reset`).  So the pass `local-rounds` runs after a `Reroute` is the
   compile `keep-routes` names, byte for byte, and a compile does not depend on the compiles before it
   in the process (test/pass_state).  Not reset: what the caller sets before a compile (`point` and its tables and texts,
   Expand_maintenance.explicit_maintenance, the printer's normaliser), the hooks modules wire at start-up, and
   Linear_facts.facts_gen, which only stamps memo entries and so never repeats: the default rule moves it on at
   every entry and exit, and under `fact-contexts` a generation names one fact context and one given out
   after a reset is new (Linear_bounds.fresh_gen). *)
let reset_pass_state () =
  List.iter
    (fun reset -> reset ())
    [
      Sysc_ir.reset;
      Sysc_box.reset;
      Sysc_lin.reset;
      Sysc_prove.reset;
      Sysc_syscall.reset;
      Sysc_alloc.reset;
      Sysc_opt.reset;
      Sysc_expand.reset;
      Sysc_templates.reset;
      Sysc_schedule.reset;
      Sysc_keep.reset;
      Sysc_listing.reset;
      Sysc_transversal.reset;
      Sysc_record_cases.reset;
      Sysc_table_cert.reset;
      Sysc_cat_gates.reset;
      Sysc_cover_overlap.reset;
    ]

(* The passes once, on one job. *)
let compile_once ({ machine; keep_ir; derive; f; machine_inputs; listing_checks; _ } as job : t) : output =
  let dumped stage units = if keep_ir then [ dump_units stage units ] else [] in
  Expand_options.set job;
  Schedule_options.check_decoder_window job;
  Helper_spans.compute job;
  let units = Expand_stage.units job in
  let d2 = dumped "P2 expand (VPC)" units in
  let c2 = Expand_stage.check job units in
  let units = Unit_passes.apply job units in
  let vsc = Syscall_stage.units job units in
  let kept = ref 0 in
  let keep = Syscall_stage.keep kept in
  timed "K4 syscalls keep" (fun () ->
      List.iter2
        (fun (a : unit_) (b : unit_) ->
          keep "K4 (the system-call pass keeps the operations)" (fun () ->
              Kept_addresses.k4 a.uname a.ubody b.ubody))
        units vsc);
  let d4 = dumped "P4 syscalls (VSC)" vsc in
  let cover_roles = Syscall_stage.cover_roles job vsc and units_checked = List.length vsc in
  (* P2's helper table is not needed past C2 *)
  Hashtbl.reset Expand_env.dispatch_units;
  let bounds = timed "C4 group bounds" (fun () -> List.concat_map Sysc_check.group_bounds vsc) in
  Syscall_stage.check_bounds bounds;
  let records = Frame_facts.records job vsc in
  let al = Allocation_stage.allocate job records vsc and checkpoints = Checkpoints.make job in
  Allocation_stage.check_kept ~keep checkpoints vsc al;
  let cursors = Frame_facts.check_cursors records al in
  Frame_facts.window_units al;
  let c5 = Allocation_stage.check job al in
  let d5 = dumped "P5 allocate (ASC)" al.Sysc_alloc.aunits in
  (* only the widths outlive P6; the placed programs are consumed by it *)
  let widths = al.Sysc_alloc.unit_widths and placed = al.Sysc_alloc.aunits in
  let vsc = if keep_ir then vsc else [] in
  let boxes = Instance_boxes.compute job placed and ctx = schedule_context job in
  Live_budgets.check_storage job;
  let budget = Live_budgets.budgets job in
  Derived_contract.c6_checked := 0;
  Schedule_options.set job;
  Contract_profiles.set job placed;
  (* K6 below checks C6's dependences too, with the operations' durations on this machine *)
  Scope_order.c6_durations := Some (Scope_order.durations_of machine);
  let alone = Lone_helper.compile job (Lone_helper.no_answers ()) ~budget in
  Background_reserve.set job ~alone;
  Background_reserve.set_margin job;
  Background_reserve.machine_check job;
  let schedule = Schedule_stage.run job ~keep ~budget checkpoints boxes ctx placed in
  let scheduled = schedule.Schedule_stage.units in
  Schedule_checks.runtimes job scheduled;
  let cadence_checked = Schedule_checks.idle_cadence scheduled in
  Schedule_checks.covers job cover_roles scheduled;
  let totals = Unit_totals.totals job records ~widths schedule in
  let program, (body, _) = List.find (fun (u, _) -> u.uprogram) scheduled in
  let maintenance = Maintenance_contracts.derive job ~keep ~alone ctx boxes scheduled in
  (* `derive-contracts`: a round helper compiled only for a maintenance contract is emitted
     (the contract's `round_body` names it) *)
  let gadgets = Unit_totals.gadgets totals (maintenance.Maintenance_contracts.units @ scheduled) in
  let file sblock =
    {
      Sys_ast.mhdr = [];
      mblock = Machine_text.machine_block machine;
      sblock;
      params = f.Qec_ast.params;
      witness = f.Qec_ast.witness;
      gadgets;
      body;
      ftotals = totals program;
    }
  in
  let early = Round_block_verdicts.early job records (file []) in
  let derived =
    if not derive then None
    else
      Some
        (timed "C1 contracts" (fun () ->
             Contract_derivation.derive job boxes ctx ~scheduled ~maintenance ~gadgets ~program ~body))
  in
  let texts = maintenance.Maintenance_contracts.texts
  and machine_specs = Machine_text.machine_specs machine in
  let file =
    file
      (match derived with
      | Some (l, _) ->
          texts @ List.map snd l.Sys_ast.gadget_spec @ l.Sys_ast.program_spec @ machine_specs @ machine_inputs
      | None ->
          List.map (fun (g : Sys_ast.gadget) -> Unit_contracts.contract job scheduled g.Sys_ast.gname) gadgets
          @ [ Unit_contracts.contract job scheduled "program" ]
          @ texts @ machine_specs)
  in
  timed "P7 scope" (fun () -> try Sys_scope.validate file with Sys_scope.Invalid m -> refuse "scope: %s" m);
  let checked =
    Round_block_verdicts.checked job records ~local_rounds:!Expand_checks.local_rounds
      ~placed:schedule.Schedule_stage.placed
  in
  let blocks = Round_block_verdicts.final job early file in
  (* SYSC_DUMP_LISTING=path: the listing and what its checkers read, for
     `tools/sysc_listing_replay` (a paper listing takes minutes to compile and seconds to check) *)
  dump "SYSC_DUMP_LISTING" (fun () ->
      (checked, file, listing_tables (), !Expand_maintenance.explicit_maintenance));
  (* SYSC_LISTING_CHECKS=off (development): the checks of the finished listing are not run; the
     listing is final before them, so the text written is the same (Pinnacle's report-only span
     checks run for hours on one gadget while the VM waits for the file) *)
  let listing =
    if not listing_checks then [ "listing checks: not run" ]
    else if Sys.getenv_opt "SYSC_LISTING_CHECKS" = Some "off" then
      [ "listing checks: not run (SYSC_LISTING_CHECKS=off)" ]
    (* a dump keeps the allocated units for the replay tools; this run checks what a plain
       compile checks (K6 and C6 ran per unit after P6) *)
      else
      timed "L1, L2 listing" (fun () ->
          Sysc_prove.in_checks @@ fun () ->
          Listing_report.listing_report ?blocks:(Option.map fst blocks)
            ~blocks_kept:(match blocks with Some (_, k) -> k | None -> false)
            (if keep_ir || Sys.getenv_opt "SYSC_DUMP_LISTING" = None then checked
             else { checked with Listing_report.lasc = [] })
            file)
  in
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
    prerr_endline ("[sysc] " ^ Farkas_certificates.simplex_stats ());
  let summary = Option.map snd derived in
  let report =
    Compile_report.lines job scheduled
      {
        c2;
        units_checked;
        record_frames = records.Frame_facts.checked;
        cursors;
        bounds;
        kept = !kept;
        c5;
        cadence_checked;
        maintenance_checks = maintenance.Maintenance_contracts.checks;
        listing;
      }
      summary
  in
  { file; dumps = d2 @ d4 @ d5; report; vsc; checked; layout = Option.map fst derived; contracts = summary }

let compile ?(maintain = true) ?(keep_ir = false) ?(opts = []) ?(listing_checks = true)
    ?(budgets : (string * string * int) list = []) ?(machine_inputs : string list = [])
    ~(machine : Sysc_machine.t) ~(spec_text : string) (input : Qec_ast.qec_file) : output =
  Compile_options.check opts;
  (* each further run adds a helper to the routed ones, so there are at most as many runs as
     round helpers, plus one; with the option off there is one run and no judgement.
     Admission control: a plan whose load C6 finds above the machine (a load P6 does not place,
     a live patch's maintenance) is made again with that excess held back (`extra`, the planning
     margin), at most four times; the compile is refused only when that does not end it. *)
  let extra = Sysc_machine.zero_services () and replans = ref 0 and first_over = ref None in
  let job routed =
    (* Bounds over a loop index divide exactly by a divisor that does not mention the index
       (natural division is monotone in its dividend for every fixed divisor).  Without it a
       divisor of unknown lower bound is dropped: `x / gSep` becomes `x`, a 1024-fold loose
       runway-adder period on GE2021. *)
    Gexpr.tight_division := true;
    reset_pass_state ();
    Compile_options.set_prover_options opts;
    Compile_job.make ~routed ~extra ~maintain ~keep_ir ~opts ~listing_checks ~budgets ~machine_inputs ~machine
      ~spec_text input
  in
  let rec run (routed : (string * string) list) =
    Service_load.last_over := None;
    match Gexpr.with_physical_fold_cache (fun () -> compile_once (job routed)) with
    | out -> out
    | exception Round_block_verdicts.Reroute more ->
        List.iter (fun (h, m) -> Printf.eprintf "[sysc] local-rounds: `%s` keeps its routes: %s\n%!" h m) more;
        run (routed @ more)
    | exception (Sysc_ir.Refused msg as e) -> (
        match (!Service_load.last_over, !first_over) with
        (* `replan-once`: the same finding after a plan that held it back: more of it will not help *)
        | Some _, Some first when first = msg && List.mem "replan-once" opts -> raise e
        | Some (i, excess, m), _ when m = msg && excess > 0 && !replans < 4 ->
            incr replans;
            if !first_over = None then first_over := Some msg;
            extra.(i) <- extra.(i) + excess;
            Printf.eprintf "[sysc] admission control: %s; planned again with %d more of %s held back\n%!" msg
              excess Sysc_machine.service_names.(i);
            run routed
        (* planning again did not end it: the refusal names C6's first finding *)
        | _, Some first when first <> msg ->
            raise (Sysc_ir.Refused (Printf.sprintf "%s; planned again with it held back: %s" first msg))
        | _ -> raise e)
  in
  let kept = List.concat (List.filter_map Compile_options.keep_routes_of opts) in
  if kept <> [] && not (List.mem "local-rounds" opts) then refuse "`keep-routes` needs `local-rounds`";
  let out = run (List.map (fun h -> (h, "named by `keep-routes`")) kept) in
  (* a named helper must be a round helper of this listing: a misspelt name would be silently inert *)
  List.iter
    (fun h ->
      if
        not
          (Expand_env.is_round_helper h
          && List.exists (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname = h) out.file.Sys_ast.gadgets)
      then refuse "`keep-routes` names `%s`, which is not a round helper of this listing" h)
    kept;
  out
