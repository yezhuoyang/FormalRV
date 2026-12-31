(* The checkers of the final listing, and what they read besides it. *)

open Sysc_ir

(* What the checkers of the final listing read besides the listing (Sysc_listing). *)
type listing_inputs = {
  lmachine : Sysc_machine.t;
  lcode : Code.block;
  lqec : Qec_ast.qec_file; (* the admitted .qec *)
  lfamily : string; (* its data family *)
  lextent : Gexpr.idx * Gexpr.idx (* the program's .qec record extents: syndrome, c *);
  lasc : unit_ list (* the allocated units, when kept (a dump, the mutation controls) *);
  lrecursive : string list (* units that take their span as a last argument *);
  llocal_rounds : bool;
}
(* `local-rounds`: L1 exempts patch-local round gates from routes *)

(* The listing checkers, on any listing: the report lines, or a refusal.
   L1: the helpers' gate content, read back from the listing as printed.
   L2: the listing against the work the .qec demands. *)
let listing_report ?(blocks : Round_blocks.round_block_counts option) ?(blocks_kept = false)
    (i : listing_inputs) (file : Sys_ast.sys_file) : string list =
  let report_only = Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" in
  let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
  (* L1 header, always on: the listing's program header prints the data width of the `.qec`
     layout (the sum over the data families of count times the size of the family's code; 0
     for a file without a data family), equal at every valuation: identical normal forms, else
     the prover in the empty context (no `requires`, no parameter value).  The VM bounds every
     data operand by the printed width.  Silent when it holds. *)
  (match Data_register.header_prints_width i.lqec file with
  | true -> ()
  | false ->
      refuse
        "L1 (listing header) refused: the program header prints the data width %s, which is not proved equal \
         to the data register %s that the .qec families declare"
        (Gexpr.pp (Gexpr.fold file.Sys_ast.ftotals.Sys_ast.t_data))
        (Gexpr.pp (Data_register.width i.lqec))
  | exception Listing_walk.Refusal m -> refuse "L1 (listing header) refused: %s" m);
  (* the operations' durations: C6's dependence check runs inside K6 *)
  let dur = Scope_order.durations_of i.lmachine in
  Scope_order.c6_durations := Some dur;
  (* the callees' footprints, for a loop of calls as one item *)
  Scope_order.c6_gadgets := file.Sys_ast.gadgets;
  Hashtbl.reset Scope_order.c6_footprints;
  Hashtbl.reset Trip_order.serial_fits;
  let rep = Kept_schedule.c6_report in
  rep.Scope_order.ordered <- 0;
  rep.Scope_order.not_compared <- 0;
  rep.Scope_order.c6_open <- [];
  (* K6 again, on this listing, when the allocated units were kept *)
  List.iter
    (fun (u : unit_) ->
      let body =
        if u.uprogram then Some file.Sys_ast.body
        else
          Option.map
            (fun (g : Sys_ast.gadget) -> g.Sys_ast.gbody)
            (List.find_opt (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname = u.uname) file.Sys_ast.gadgets)
      in
      match body with
      | None -> refuse "K6 (the listing keeps the operations) refused: the listing has no unit `%s`" u.uname
      | Some b ->
          let t0 = Unix.gettimeofday () in
          (try Kept_schedule.k6 ~recursive:(fun n -> List.mem n i.lrecursive) u.uname u.ubody b
           with Canonical_keys.Changed m -> refuse "K6 (the listing keeps the operations) refused: %s" m);
          let dt = Unix.gettimeofday () -. t0 in
          if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   K6+C6 %-22s %8.2f s\n%!" u.uname dt)
    i.lasc;
  (* C6, spans: every unit ends within its declared span (design 4.8) *)
  let sr = { Declared_spans.span_proved = 0; span_not_compared = 0; span_open = [] } in
  Declared_spans.c6_spans ~dur ~program:file.Sys_ast.body sr file.Sys_ast.gadgets;
  (match List.rev sr.Declared_spans.span_open with
  | x :: rest when not report_only ->
      refuse "C6 (declared spans) refused: %s%s" x
        (if rest = [] then "" else Printf.sprintf " (and %d more)" (List.length rest))
  | _ -> ());
  (* C6, dependences between the trips of a loop (F32): from the listing alone *)
  let tr = { Trip_order.trip_pairs = 0; trip_not_compared = 0; trip_open = []; trip_unverified = [] } in
  List.iter
    (fun (g : Sys_ast.gadget) ->
      let t0 = Unix.gettimeofday () in
      Trip_order.c6_trips ~dur tr g.Sys_ast.gname g.Sys_ast.gbody;
      let dt = Unix.gettimeofday () -. t0 in
      if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C6 trips %-22s %8.2f s\n%!" g.Sys_ast.gname dt)
    file.Sys_ast.gadgets;
  Trip_order.c6_trips ~dur tr "program" file.Sys_ast.body;
  (match List.rev tr.Trip_order.trip_open with
  | x :: rest when not report_only ->
      refuse "C6 (dependences between trips) refused: %s%s" x
        (if rest = [] then "" else Printf.sprintf " (and %d more)" (List.length rest))
  | _ -> ());
  let c6_lines =
    (* the first count is of pairs examined: two operations of two trips that overlap in time, or
       that may share a cell; each is proved apart in cells or in order in time, or is listed *)
    [
      Printf.sprintf
        "C6 trips: %d trip pairs examined (apart in cells or in order in time unless listed), %d loops not \
         compared, %d not proved, %d overlapping loops unverified"
        tr.Trip_order.trip_pairs tr.Trip_order.trip_not_compared
        (List.length tr.Trip_order.trip_open)
        (List.length tr.Trip_order.trip_unverified);
    ]
    (* every overlapping loop the check could not compare: an open obligation, listed in full *)
    @ List.map (fun m -> "C6 trips unverified: " ^ m) (List.rev tr.Trip_order.trip_unverified)
    @ (if i.lasc = [] then []
       else
         [
           Printf.sprintf "C6 dependences (within scopes): %d orderings proved, %d not compared, %d violated"
             rep.Scope_order.ordered rep.Scope_order.not_compared
             (List.length rep.Scope_order.c6_open);
         ])
    @ [
        Printf.sprintf
          "C6 spans: %d ends proved within their unit's declared span%s, %d scopes not compared, %d not \
           proved"
          sr.Declared_spans.span_proved
          (if !Allocation_overlap.c6_point_proved = 0 then ""
           else
             Printf.sprintf " (%d of them at the parameter point only, `point-checks`)"
               !Allocation_overlap.c6_point_proved)
          sr.Declared_spans.span_not_compared
          (List.length sr.Declared_spans.span_open);
      ]
    (* report-only mode lists up to 400, as L3 does: the open obligations a prover change is judged on *)
    @ List.filteri
        (fun k _ -> k < if report_only then 400 else 12)
        (List.map (fun m -> "C6 span not proved: " ^ m) (List.rev sr.Declared_spans.span_open))
  in
  (* the round helpers' names are read with the file's codes (a replayed dump has not run P2) *)
  Expand_env.file_codes := if Qec_families.is_multi i.lqec then i.lqec.Qec_ast.codes else [];
  let tm name f =
    let t0 = Unix.gettimeofday () in
    let r = f () in
    let dt = Unix.gettimeofday () -. t0 in
    if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   %-30s %8.2f s\n%!" name dt;
    r
  in
  let l =
    try
      tm "L1 templates" @@ fun () ->
      Helper_check.templates ~local_rounds:i.llocal_rounds ~machine:i.lmachine ~code:i.lcode file
    with Listing_walk.Refusal m -> refuse "L1 (listing templates) refused: %s" m
  in
  (* `local-rounds` only (off, neither check runs): L1r, a completed route
     before every two-qubit gate outside the compiler helpers, and L2b, every call of a
     patch-local round helper names one block *)
  let routed =
    if not i.llocal_rounds then 0
    else
      try Helper_check.routes_present ~machine:i.lmachine file
      with Listing_walk.Refusal m -> refuse "L1 (listing routes) refused: %s" m
  in
  (* L2b accepts only a whole proof: a call that is not proved, or a run over some units only
     (a tool's), refuses.  [blocks]: the judgement `compile` already made of this listing, or
     ([blocks_kept]) of the listing before its contract block was derived, equal to this one in
     everything L2b reads (Round_blocks.round_blocks_or_kept). *)
  let blocks =
    if not i.llocal_rounds then None
    else
      let b =
        match blocks with
        | Some b -> b
        | None -> (
            try Round_blocks.round_blocks ~machine:i.lmachine ~code:i.lcode i.lqec file
            with Listing_walk.Refusal m -> refuse "L2 (round blocks) refused: %s" m)
      in
      if b.Round_blocks.rb_partial then
        refuse "L2 (round blocks) refused: only some units were read (partial); not an acceptance";
      (match b.Round_blocks.rb_unproved with
      | [] -> ()
      | (_, m) :: rest ->
          refuse "L2 (round blocks) refused: %s%s" m
            (if rest = [] then ""
             else Printf.sprintf " (and calls of %d more round helpers)" (List.length rest)));
      Some b
  in
  let d =
    try
      tm "L2 demand" @@ fun () ->
      Work_demand.demand ~code:i.lcode ~data_family:i.lfamily ~extent:i.lextent i.lqec file
    with Listing_walk.Refusal m -> refuse "L2 (listing demand) refused: %s" m
  in
  let line (u, k, h, w) = Printf.sprintf "`%s` %s: the listing has %s, the .qec demands %s" u k h w in
  (match d.Work_demand.unproved with
  | [] -> ()
  | x :: _ ->
      refuse "L2 (listing demand) refused: not proved at least the demand at every valuation: %s%s" (line x)
        (match List.length d.Work_demand.unproved with
        | 1 -> ""
        | n -> Printf.sprintf " (and %d more)" (n - 1)));
  [
    (Printf.sprintf
       "L1 listing templates: in the emitted listing, %d round-helper checks measure their declared rows, %d \
        representative alternatives are their declared rows"
       l.Helper_check.round_checks l.Helper_check.alternatives
    ^
    if l.Helper_check.fan_calls = 0 then ""
    else Printf.sprintf "; %d fan calls pass a requested |0> workspace" l.Helper_check.fan_calls);
  ]
  (* printed with `local-rounds` only, so that every other report is unchanged *)
  @ (match blocks with
    | None -> []
    | Some blocks ->
        [
          Printf.sprintf
            "L1 listing routes: %d two-qubit gates outside the compiler helpers have a completed route over \
             both operands in their scope; round-helper gates within their own patch need none when its code \
             is one planar patch (local-rounds)"
            routed;
          Printf.sprintf
            "L2 round blocks: %d calls of round helpers that use the exemption (their code is one planar \
             patch, a gate of theirs has no route) name one block of their code: %d data calls inside a data \
             family's extent (b = base + k*n, 0 <= k < count), %d data calls aligned only: proved (1) b = \
             k*n, a block boundary of the single-code data register, (2) the listing's program header prints \
             a data width equal to the families' total n*sum(counts), and (3) the calling unit's data frame \
             is within that total; that the window lies inside the register is NOT proved by L2b and rests \
             on the VM's register bound against those printed widths at the executed values (and on K6), %d \
             logical-ancilla calls on one block of a range the unit requests as a patch before the call, \
             every release, `consumes` and call of the unit proved apart from the window until the call \
             ends; 0 not proved; %d calls of planar round helpers that keep every route are not exempt \
             (local-rounds); %s"
            (blocks.Round_blocks.rb_data_extent + blocks.Round_blocks.rb_data_aligned
           + blocks.Round_blocks.rb_held)
            blocks.Round_blocks.rb_data_extent blocks.Round_blocks.rb_data_aligned blocks.Round_blocks.rb_held
            blocks.Round_blocks.rb_routed
            (if blocks_kept then
               "judged before the contract block was derived, the final listing equal in everything the \
                check reads"
             else "judged on the final listing");
        ])
  @ [
      Printf.sprintf
        "L2 listing demand: %d units; %d census entries equal the demand of the .qec, %d exceed it%s; %d \
         compiler-introduced units without a .qec demand"
        d.Work_demand.units d.Work_demand.exact (List.length d.Work_demand.more)
        (if d.Work_demand.at_point = 0 then ""
         else
           Printf.sprintf " (%d of them at the parameter point only, `point-checks`)" d.Work_demand.at_point)
        (List.length d.Work_demand.unchecked);
    ]
  @ (if d.Work_demand.cadence = 0 then []
     else
       [
         Printf.sprintf
           "L2 idle cadence: %d idle-maintenance entries of this multi-code file are checked as listing >= \
            ceil(rounds * wall / span), the wall of the extraction from the scheduled spans of its slots' \
            round helpers and the span of the family's base round helper (the listing's own gadgets)"
           d.Work_demand.cadence;
       ])
  @ List.map (fun x -> "L2 more: " ^ line x) d.Work_demand.more
  @ List.map (fun u -> "L2 unchecked: " ^ u) d.Work_demand.unchecked
  @ (let r =
       try tm "L3 records" @@ fun () -> Record_discipline.records ~machine:i.lmachine file
       with Listing_walk.Refusal m -> refuse "L3 (record discipline) refused: %s" m
     in
     let some tag l =
       List.filteri
         (fun k _ -> k < if Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" then 400 else 6)
         (List.map (fun x -> "L3 " ^ tag ^ ": " ^ x) (List.rev l))
     in
     let fail what l =
       match List.rev l with
       | [] -> ()
       | _ when Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" ->
           () (* development: report, do not refuse *)
       | x :: rest ->
           refuse "L3 (record discipline) refused: %s: %s%s" what x
             (if rest = [] then "" else Printf.sprintf " (and %d more)" (List.length rest))
     in
     fail "a decode band is not tiled exactly by writes" r.Record_discipline.untiled;
     fail "syndrome bits are written and read by no decode" r.Record_discipline.undecoded;
     fail "a decode is not proved to start after its writes" r.Record_discipline.order_open;
     (* a unit whose own decodes and syndrome writes stay unmatched: refused like an untiled
        decode at the top (its records are not handed to callers, which would only grow them) *)
     fail "a unit leaves its own decodes and syndrome writes unmatched" r.Record_discipline.unmatched_units;
     [
       Printf.sprintf
         "L3 record discipline: %d decode bands tiled exactly by writes; the decode starts after its writes: \
          %d proved, %d open; %d decode bands not tiled, %d syndrome writes not decoded, %d units leave \
          records to their callers"
         r.Record_discipline.tiled r.Record_discipline.order_proved
         (List.length r.Record_discipline.order_open)
         (List.length r.Record_discipline.untiled)
         (List.length r.Record_discipline.undecoded)
         (List.length r.Record_discipline.open_units);
     ]
     @ some "NOT TILED" r.Record_discipline.untiled
     @ some "NOT DECODED" r.Record_discipline.undecoded
     @ some "order open" r.Record_discipline.order_open
     @ some "open unit" r.Record_discipline.open_units
     (* every unit whose own records stay unmatched (refused above), listed in full *)
     @ (match r.Record_discipline.unmatched_units with
       | [] -> []
       | l ->
           Printf.sprintf
             "L3 unmatched: %d units leave their own decodes and syndrome writes unmatched (refused; not \
              handed to callers)"
             (List.length l)
           :: List.map (fun m -> "L3 unmatched unit: " ^ m) (List.rev l))
     @
     match r.Record_discipline.masked_units with
     | [] -> []
     | l ->
         [
           Printf.sprintf
             "L3 masked slots: %d units decode slots their extraction never writes (the excluded members of \
              a family merge): %s"
             (List.length l)
             (String.concat ", " (List.rev l));
         ])
  @ c6_lines
