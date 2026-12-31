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

open Gexpr
open Sysc_ir

(* Printed only when asked for: an allocated index printed as a tree can be
   exponentially larger than its shared representation. *)
type stage_dump = { stage : string; text : string Lazy.t }

let dump_units (stage : string) (us : unit_ list) : stage_dump =
  { stage; text = lazy (String.concat "\n\n" (List.map unit_pretty us)) }

(* The authored machine, as the listing's machine block. *)
let machine_block (m : Sysc_machine.t) : string list =
  let order =
    [ "qubits", "qubits"; "decoders", "decoders"; "factories", "factories"
    ; "routes", "routes"; "classical_data_bandwidth", "classical_data_bandwidth"
    ; "qubit_routing_bandwidth", "qubit_routing_bandwidth"; "ancilla_bandwidth", "ancilla_bandwidth"
    ; "max_parallel_gates", "max_parallel_gates"; "decoder_bandwidth", "decoder_bandwidth"
    ; "gate1q", "gate1q_ns"; "gate2q", "gate2q_ns"; "measure", "measure_ns"
    ; "request_ancilla", "reset_ns"; "transit", "route_latency_ns"; "react", "decoder_latency_ns"
    ; "request_magic", "magic_state_latency_ns"; "pauli_frame_update", "pauli_frame_update_ns"
    ; "classical_memory", "classical_memory"; "decoder_window_rounds", "decoder_window_rounds" ] in
  let fields = List.filter_map (fun (k, out) ->
    Option.map (fun v -> Printf.sprintf "%s: %d %s" out v (Machine_decl.unit_for out))
      (List.assoc_opt k m.Sysc_machine.kvs)) order in
  let model = match m.Sysc_machine.decoder_model with
    | Some f -> [ Printf.sprintf "%s: %s ns" Machine_decl.latency_model_key f.Decoder_latency.text ]
    | None -> [] in
  [ "machine { " ^ String.concat ", " (fields @ model) ^ " }" ]

(* `factory-supply`: the contracts that declare their supply *)
let supply_contracts (m : Sysc_machine.t) : Factory_decl.t list =
  List.filter Sysc_machine.supply_declared
    (List.filter_map Fun.id [ m.Sysc_machine.factory; m.Sysc_machine.factory_ccz; m.Sysc_machine.factory_autoccz; m.Sysc_machine.factory_y ])
(* What the VM carries for a whole run: every factory of every such contract, each keeping one finished
   state until a request takes it, and one latency of warm-up: (the services by the machine's order, the
   factories' qubits, warm-up ns). *)
let supply_load (m : Sysc_machine.t) : int array * int * int =
  let f = m.Sysc_machine.factories and field = Sysc_machine.factory_field in
  List.fold_left (fun (v, q, w) c ->
      let held = field c "workspace_qubits" + field c "output_qubits" in
      let per = [| field c "gates"; 0; field c "decoders"; field c "classical_data_bandwidth";
                   field c "qubit_routing_bandwidth"; Sysc_machine.rate held (field c "latency") |] in
      (Array.mapi (fun i x -> if i < Array.length per then x + f * per.(i) else x) v, q + f * held, max w (field c "latency")))
    (Sysc_machine.zero_services (), 0, 0) (supply_contracts m)

(* The machine's own specs (its factories), as the listing prints them back. *)
let machine_specs (m : Sysc_machine.t) : string list =
  (match m.Sysc_machine.factory with Some x -> [ Factory_decl.declaration x ] | None -> [])
  @ (match m.Sysc_machine.factory_ccz with
     | Some x -> [ Factory_decl.declaration_named "factory_ccz" x ] | None -> [])
  @ (match m.Sysc_machine.factory_autoccz with
     | Some x -> [ Factory_decl.declaration_named "factory_autoccz" x ] | None -> [])
  @ (match m.Sysc_machine.factory_y with
     | Some x -> [ Factory_decl.declaration_named "factory_y" x ] | None -> [])
  @ List.map Premise_decl.declaration m.Sysc_machine.premises

(* The canonical text of a machine input: the machine line in the printer's field order, then
   its specs, one block per line pair, no blank line, LF.  Under `derive-contracts` the input
   file is this text, so the stage's machine member is the input file byte for byte. *)
let canonical_machine ?(inputs : string list = []) (m : Sysc_machine.t) : string =
  String.concat "\n" (machine_block m @ machine_specs m @ inputs) ^ "\n"

(* The `spec inputs.<contract>` blocks of a machine file (the interface of generated specs and
   the VM, maintenance): authored values of the fields of a maintenance contract that no body
   verifies.  They are part of the canonical machine text, in the file's order, and are printed
   back with the machine content; the compiler reads no value from them. *)
let machine_inputs (text : string) : string list =
  let lines = String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text)) in
  let rec go = function
    | a :: b :: rest when String.length a > 12 && String.sub a 0 12 = "spec inputs." ->
        (a ^ "\n" ^ b) :: go rest
    | _ :: rest -> go rest
    | [] -> [] in
  go lines

type output =
  { file : Sys_ast.sys_file
  ; dumps : stage_dump list
  ; report : string list
  ; vsc : unit_ list
  ; checked : listing_inputs
  ; layout : Sys_ast.spec_layout option   (* `derive-contracts`: where each spec is printed *)
  ; contracts : contract_summary option } (* `derive-contracts`: what was derived, for the report *)

(* What `derive-contracts` derived (docs/design/QEC_TO_SYS_PASSES.md): every printed value, and
   every place where a value is a fallback instead of a bound the compiler computed. *)
and contract_summary =
  { c_gadgets : (string * (string * int) list) list   (* gadget -> field -> printed value *)
  ; c_program : (string * int) list
  ; c_unreached : string list                          (* gadgets no counted call reaches: no spec *)
  ; c_fallback : (string * string * string) list       (* unit, service, why: printed at capacity *)
  ; c_at_machine : (string * string) list              (* `qubits` printed at the machine's value, and why *)
  ; c_qubits_rule : string                             (* the footprint rule of `qubits` *)
  ; c_per_instance : (string * int * int) list         (* region rule: gadget, printed, per instance, where they differ *)
  ; c_round_room : int option                          (* check ancillas a round may hold at once *)
  ; c_required_inputs : string list                    (* `spec inputs.<contract>` blocks the VM requires in the machine file *)
  ; c_budgets : int                                    (* user budgets the derived contracts were checked against *)
  (* service, the root figure (the program's part and the background maintenance), capacity,
     whether the figure is exact, and what it is made of *)
  ; c_root : (string * int * int * bool * string) list }

(* What the checkers of the final listing read besides the listing (Sysc_listing). *)
and listing_inputs =
  { lmachine : Sysc_machine.t
  ; lcode : Code.block
  ; lqec : Qec_ast.qec_file          (* the admitted .qec *)
  ; lfamily : string                 (* its data family *)
  ; lextent : Gexpr.idx * Gexpr.idx  (* the program's .qec record extents: syndrome, c *)
  ; lasc : unit_ list                (* the allocated units, when kept (a dump, the mutation controls) *)
  ; lrecursive : string list         (* units that take their span as a last argument *)
  ; llocal_rounds : bool }           (* `local-rounds`: L1 exempts patch-local round gates from routes *)

(* The listing checkers, on any listing: the report lines, or a refusal.
   L1: the helpers' gate content, read back from the listing as printed.
   L2: the listing against the work the .qec demands. *)
let listing_report ?(blocks : Round_blocks.round_block_counts option) ?(blocks_kept = false) (i : listing_inputs) (file : Sys_ast.sys_file) : string list =
  let report_only = Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" in
  let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
  (* L1 header, always on: the listing's program header prints the data width of the `.qec`
     layout (the sum over the data families of count times the size of the family's code; 0
     for a file without a data family), equal at every valuation: identical normal forms, else
     the prover in the empty context (no `requires`, no parameter value).  The VM bounds every
     data operand by the printed width.  Silent when it holds. *)
  (match Round_blocks.header_data_width_is_layout i.lqec file with
   | true -> ()
   | false ->
       refuse "L1 (listing header) refused: the program header prints the data width %s, which is not proved equal to the data register %s that the .qec families declare"
         (Gexpr.pp (Gexpr.fold file.Sys_ast.ftotals.Sys_ast.t_data)) (Gexpr.pp (Round_blocks.data_layout_total i.lqec))
   | exception Listing_walk.Refusal m -> refuse "L1 (listing header) refused: %s" m);
  (* the operations' durations: C6's dependence check runs inside K6 *)
  let dur = Scope_order.durations_of i.lmachine in
  Scope_order.c6_durations := Some dur;
  (* the callees' footprints, for a loop of calls as one item *)
  Scope_order.c6_gadgets := file.Sys_ast.gadgets;
  Hashtbl.reset Scope_order.c6_footprints;
  Hashtbl.reset Trip_order.serial_fits;
  let rep = Kept_schedule.c6_report in
  rep.Scope_order.ordered <- 0; rep.Scope_order.not_compared <- 0; rep.Scope_order.c6_open <- [];
  (* K6 again, on this listing, when the allocated units were kept *)
  List.iter (fun (u : unit_) ->
    let body = if u.uprogram then Some file.Sys_ast.body
      else Option.map (fun (g : Sys_ast.gadget) -> g.Sys_ast.gbody)
          (List.find_opt (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname = u.uname) file.Sys_ast.gadgets) in
    match body with
    | None -> refuse "K6 (the listing keeps the operations) refused: the listing has no unit `%s`" u.uname
    | Some b ->
        let t0 = Unix.gettimeofday () in
        (try Kept_schedule.k6 ~recursive:(fun n -> List.mem n i.lrecursive) u.uname u.ubody b
         with Canonical_keys.Changed m -> refuse "K6 (the listing keeps the operations) refused: %s" m);
        let dt = Unix.gettimeofday () -. t0 in
        if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   K6+C6 %-22s %8.2f s\n%!" u.uname dt) i.lasc;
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
  List.iter (fun (g : Sys_ast.gadget) ->
    let t0 = Unix.gettimeofday () in
    Trip_order.c6_trips ~dur tr g.Sys_ast.gname g.Sys_ast.gbody;
    let dt = Unix.gettimeofday () -. t0 in
    if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C6 trips %-22s %8.2f s\n%!" g.Sys_ast.gname dt) file.Sys_ast.gadgets;
  Trip_order.c6_trips ~dur tr "program" file.Sys_ast.body;
  (match List.rev tr.Trip_order.trip_open with
   | x :: rest when not report_only ->
       refuse "C6 (dependences between trips) refused: %s%s" x
         (if rest = [] then "" else Printf.sprintf " (and %d more)" (List.length rest))
   | _ -> ());
  let c6_lines =
    (* the first count is of pairs examined: two operations of two trips that overlap in time, or
       that may share a cell; each is proved apart in cells or in order in time, or is listed *)
    [ Printf.sprintf "C6 trips: %d trip pairs examined (apart in cells or in order in time unless listed), %d loops not compared, %d not proved, %d overlapping loops unverified"
        tr.Trip_order.trip_pairs tr.Trip_order.trip_not_compared (List.length tr.Trip_order.trip_open)
        (List.length tr.Trip_order.trip_unverified) ]
    (* every overlapping loop the check could not compare: an open obligation, listed in full *)
    @ List.map (fun m -> "C6 trips unverified: " ^ m) (List.rev tr.Trip_order.trip_unverified) @
    (if i.lasc = [] then [] else
       [ Printf.sprintf "C6 dependences (within scopes): %d orderings proved, %d not compared, %d violated"
           rep.Scope_order.ordered rep.Scope_order.not_compared (List.length rep.Scope_order.c6_open) ])
    @ [ Printf.sprintf "C6 spans: %d ends proved within their unit's declared span%s, %d scopes not compared, %d not proved"
          sr.Declared_spans.span_proved
          (if !Allocation_overlap.c6_point_proved = 0 then ""
           else Printf.sprintf " (%d of them at the parameter point only, `point-checks`)" !Allocation_overlap.c6_point_proved)
          sr.Declared_spans.span_not_compared (List.length sr.Declared_spans.span_open) ]
    (* report-only mode lists up to 400, as L3 does: the open obligations a prover change is judged on *)
    @ List.filteri (fun k _ -> k < (if report_only then 400 else 12)) (List.map (fun m -> "C6 span not proved: " ^ m) (List.rev sr.Declared_spans.span_open)) in
  (* the round helpers' names are read with the file's codes (a replayed dump has not run P2) *)
  Expand_env.file_codes := (if Qec_families.is_multi i.lqec then i.lqec.Qec_ast.codes else []);
  let tm name f = let t0 = Unix.gettimeofday () in let r = f () in
    let dt = Unix.gettimeofday () -. t0 in
    if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   %-30s %8.2f s\n%!" name dt; r in
  let l = try tm "L1 templates" @@ fun () -> Helper_check.templates ~local_rounds:i.llocal_rounds ~machine:i.lmachine ~code:i.lcode file
    with Listing_walk.Refusal m -> refuse "L1 (listing templates) refused: %s" m in
  (* `local-rounds` only (off, neither check runs): L1r, a completed route
     before every two-qubit gate outside the compiler helpers, and L2b, every call of a
     patch-local round helper names one block *)
  let routed = if not i.llocal_rounds then 0 else
    try Helper_check.routes_present ~machine:i.lmachine file
    with Listing_walk.Refusal m -> refuse "L1 (listing routes) refused: %s" m in
  (* L2b accepts only a whole proof: a call that is not proved, or a run over some units only
     (a tool's), refuses.  [blocks]: the judgement `compile` already made of this listing, or
     ([blocks_kept]) of the listing before its contract block was derived, equal to this one in
     everything L2b reads (Round_blocks.round_blocks_or_kept). *)
  let blocks = if not i.llocal_rounds then None else
    let b = match blocks with
      | Some b -> b
      | None -> (try Round_blocks.round_blocks ~machine:i.lmachine ~code:i.lcode i.lqec file
                 with Listing_walk.Refusal m -> refuse "L2 (round blocks) refused: %s" m) in
    if b.Round_blocks.rb_partial then refuse "L2 (round blocks) refused: only some units were read (partial); not an acceptance";
    (match b.Round_blocks.rb_unproved with
     | [] -> ()
     | (_, m) :: rest -> refuse "L2 (round blocks) refused: %s%s" m
                           (if rest = [] then "" else Printf.sprintf " (and calls of %d more round helpers)" (List.length rest)));
    Some b in
  let d = try tm "L2 demand" @@ fun () -> Work_demand.demand ~code:i.lcode ~data_family:i.lfamily ~extent:i.lextent i.lqec file
    with Listing_walk.Refusal m -> refuse "L2 (listing demand) refused: %s" m in
  let line (u, k, h, w) = Printf.sprintf "`%s` %s: the listing has %s, the .qec demands %s" u k h w in
  (match d.Work_demand.unproved with
   | [] -> ()
   | x :: _ -> refuse "L2 (listing demand) refused: not proved at least the demand at every valuation: %s%s"
                 (line x) (match List.length d.Work_demand.unproved with
                           | 1 -> "" | n -> Printf.sprintf " (and %d more)" (n - 1)));
  [ Printf.sprintf "L1 listing templates: in the emitted listing, %d round-helper checks measure their declared rows, %d representative alternatives are their declared rows"
      l.Helper_check.round_checks l.Helper_check.alternatives
    ^ (if l.Helper_check.fan_calls = 0 then "" else
         Printf.sprintf "; %d fan calls pass a requested |0> workspace" l.Helper_check.fan_calls) ]
  (* printed with `local-rounds` only, so that every other report is unchanged *)
  @ (match blocks with
     | None -> []
     | Some blocks ->
       [ Printf.sprintf "L1 listing routes: %d two-qubit gates outside the compiler helpers have a completed route over both operands in their scope; round-helper gates within their own patch need none when its code is one planar patch (local-rounds)" routed
       ; Printf.sprintf "L2 round blocks: %d calls of round helpers that use the exemption (their code is one planar patch, a gate of theirs has no route) name one block of their code: %d data calls inside a data family's extent (b = base + k*n, 0 <= k < count), %d data calls aligned only: proved (1) b = k*n, a block boundary of the single-code data register, (2) the listing's program header prints a data width equal to the families' total n*sum(counts), and (3) the calling unit's data frame is within that total; that the window lies inside the register is NOT proved by L2b and rests on the VM's register bound against those printed widths at the executed values (and on K6), %d logical-ancilla calls on one block of a range the unit requests as a patch before the call, every release, `consumes` and call of the unit proved apart from the window until the call ends; 0 not proved; %d calls of planar round helpers that keep every route are not exempt (local-rounds); %s"
           (blocks.Round_blocks.rb_data_extent + blocks.Round_blocks.rb_data_aligned + blocks.Round_blocks.rb_held)
           blocks.Round_blocks.rb_data_extent blocks.Round_blocks.rb_data_aligned blocks.Round_blocks.rb_held
           blocks.Round_blocks.rb_routed
           (if blocks_kept then "judged before the contract block was derived, the final listing equal in everything the check reads"
            else "judged on the final listing") ])
  @ [ Printf.sprintf "L2 listing demand: %d units; %d census entries equal the demand of the .qec, %d exceed it%s; %d compiler-introduced units without a .qec demand"
      d.Work_demand.units d.Work_demand.exact (List.length d.Work_demand.more)
      (if d.Work_demand.at_point = 0 then ""
       else Printf.sprintf " (%d of them at the parameter point only, `point-checks`)" d.Work_demand.at_point)
      (List.length d.Work_demand.unchecked) ]
  @ (if d.Work_demand.cadence = 0 then [] else
       [ Printf.sprintf "L2 idle cadence: %d idle-maintenance entries of this multi-code file are checked as \
                         listing >= ceil(rounds * wall / span), the wall of the extraction from the scheduled \
                         spans of its slots' round helpers and the span of the family's base round helper \
                         (the listing's own gadgets)" d.Work_demand.cadence ])
  @ List.map (fun x -> "L2 more: " ^ line x) d.Work_demand.more
  @ List.map (fun u -> "L2 unchecked: " ^ u) d.Work_demand.unchecked
  @ (let r = try tm "L3 records" @@ fun () -> Record_discipline.records ~machine:i.lmachine file
       with Listing_walk.Refusal m -> refuse "L3 (record discipline) refused: %s" m in
     let some tag l = List.filteri (fun k _ -> k < (if Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" then 400 else 6)) (List.map (fun x -> "L3 " ^ tag ^ ": " ^ x) (List.rev l)) in
     let fail what l = match List.rev l with
       | [] -> ()
       | _ when Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" -> ()   (* development: report, do not refuse *)
       | x :: rest -> refuse "L3 (record discipline) refused: %s: %s%s" what x
                        (if rest = [] then "" else Printf.sprintf " (and %d more)" (List.length rest)) in
     fail "a decode band is not tiled exactly by writes" r.Record_discipline.untiled;
     fail "syndrome bits are written and read by no decode" r.Record_discipline.undecoded;
     fail "a decode is not proved to start after its writes" r.Record_discipline.order_open;
     (* a unit whose own decodes and syndrome writes stay unmatched: refused like an untiled
        decode at the top (its records are not handed to callers, which would only grow them) *)
     fail "a unit leaves its own decodes and syndrome writes unmatched" r.Record_discipline.unmatched_units;
     [ Printf.sprintf "L3 record discipline: %d decode bands tiled exactly by writes; the decode starts after its writes: %d proved, %d open; %d decode bands not tiled, %d syndrome writes not decoded, %d units leave records to their callers"
         r.Record_discipline.tiled r.Record_discipline.order_proved (List.length r.Record_discipline.order_open)
         (List.length r.Record_discipline.untiled) (List.length r.Record_discipline.undecoded)
         (List.length r.Record_discipline.open_units) ]
     @ some "NOT TILED" r.Record_discipline.untiled @ some "NOT DECODED" r.Record_discipline.undecoded
     @ some "order open" r.Record_discipline.order_open
     @ some "open unit" r.Record_discipline.open_units
     (* every unit whose own records stay unmatched (refused above), listed in full *)
     @ (match r.Record_discipline.unmatched_units with
        | [] -> []
        | l -> Printf.sprintf "L3 unmatched: %d units leave their own decodes and syndrome writes unmatched (refused; not handed to callers)"
                 (List.length l)
               :: List.map (fun m -> "L3 unmatched unit: " ^ m) (List.rev l))
     @ (match r.Record_discipline.masked_units with
        | [] -> []
        | l -> [ Printf.sprintf "L3 masked slots: %d units decode slots their extraction never writes (the excluded members of a family merge): %s"
                   (List.length l) (String.concat ", " (List.rev l)) ]))
  @ c6_lines

(* A parameter point (`--point`): the obligations a symbolic check leaves open are decided there. *)
let point : (string * int) list option ref = ref None
(* the point's tables given entry by entry (`T=[a, b, ...]`), for `set-bits`; the caller sets it before a compile *)
let point_tables : (string * int array) list ref = ref []
(* the point's other entries as written (a certificate's digest, `TcertMd5=<hex>`, for `table-cert`) *)
let point_texts : (string * string) list ref = ref []

(* The digests of a compile's input files (the .qec, machine, point and budgets texts), set by the
   caller; the P6 checkpoints (SYSC_P6_CACHE) are keyed by them.  Empty: no checkpoints. *)
let checkpoint_inputs : string ref = ref ""

(* What C5 reads of P5's output (dumped by SYSC_C5_DUMP for a replay). *)
type c5_inputs =
  { c5_helper_width : int
  ; c5_widths : (string * idx) list
  ; c5_framed : string list
  ; c5_requires : (string * Requires.t) list
  ; c5_units : unit_ list }

(* C5 on every unit (or those of SYSC_C5_UNITS); per-unit times under SYSC_PROFILE *)
let c5_run (i : c5_inputs) : Allocation_overlap.c5_report =
  let c5 = { Allocation_overlap.separations = 0; c5_open = [] } in
  let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
  List.iter (fun (u : unit_) ->
    let t0 = Unix.gettimeofday () in
    ignore (Allocation_overlap.c5 ~helper_width:i.c5_helper_width
      ~width_of:(fun n -> List.assoc_opt n i.c5_widths)
      ~formals_of:(fun n -> match List.find_opt (fun (x : unit_) -> x.uname = n) i.c5_units with
        | Some x -> x.uformals | None -> [])
      ~framed:(fun n -> List.mem n i.c5_framed)
      ?requires:(List.assoc_opt u.uname i.c5_requires) c5 u);
    let dt = Unix.gettimeofday () -. t0 in
    if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C5 %-22s %8.2f s\n%!" u.uname dt) i.c5_units;
  c5

(* SYSC_PROFILE=1 prints each stage's wall time. *)
let timed (name : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f () else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    Printf.eprintf "[sysc] %-22s %8.2f s  heap %d MB\n%!" name (Unix.gettimeofday () -. t0)
      ((Gc.quick_stat ()).Gc.heap_words * (Sys.word_size / 8) / 1048576);
    r
  end

(* Indices are shared DAGs whose tree size can be exponential: every stage folds
   under the physical-identity memo, so a shared node is folded once. *)
(* `keep_ir`: keep the intermediate programs for `--dump` and `--lean-syscalls`.  Off by
   default: on a large code (LP24's representative helpers) each stage's program is
   millions of operations, and keeping all of them alive exhausts memory. *)
(* The optional passes (docs/design/QEC_TO_SYS_PASSES.md §4.6a), each off by default. *)
let optimizations = ["bit-slots"; "parity-hulls"; "table-cert"; "spacelike-trips"; "guard-cuts"; "contact-rounds"; "merge-maintenance"; "set-bits"; "literal-members"; "record-cases"; "site-blocks"; "independent-decodes"; "factory-supply"; "point-ends"; "software-frames"; "seam-rounds"; "seam-layer"; "patch-loads"; "replan-once"; "magic-in-apart"; "late-requests"; "case-windows"; "call-windows"; "exact-clocks"; "level-clocks"; "cat-labels"; "monus-keys"; "stream-records"; "div-blocks"; "transversal-layers"; "late-holders"; "reset-once"; "frame-layers"; "merge-prep"; "clone-requires"; "pack-calls"; "unroll-small"; "pipeline-loops"; "colour-rounds"; "parallel-decode"; "cat-checks"; "route-rounds"; "trip-clocks"; "round-major"; "peel-first"; "actual-services"; "layered-rounds"; "pack-loops"; "recursion-share"; "late-items"; "yield-decodes"; "adaptive-pitch"; "independent-trips"; "fan-ladders"; "presence-split"; "dyadic-clocks"; "min-arms"; "reserve-maintenance"; "derive-decoders"; "local-rounds"; "derive-contracts"; "region-qubits"; "factory-holds"; "program-room"; "layered-windows"; "stream-decodes"; "prompt-releases"; "frame-order"; "heavy-route"; "cell-decode"; "distance-loops"; "call-ranges"; "memory-tails"; "late-prep"; "wide-loops"; "guard-windows"; "fan-literals"; "exact-quotients"; "table-slots"; "scaled-presences"; "closed-spans"; "coarse-footprints"; "printed-reservations"; "bounded-peaks"; "split-hulls"; "reuse-instances"; "fact-contexts"; "normal-keys"; "presence-cap"; "empty-ranges"; "atom-bounds"; "point-checks"; "opaque-keys"; "census-forms"; "lattice-surgery"; "defer-frames"; "early-readouts"; "frame-widths"; "extractors"; "cat-gates"; "cat-rotations-outside"; "cover-overlap"; "wide-powers"; "table-numbers"; "split-parities"]

(* `NAME=K`: the option NAME with at most K trips at once *)
let cap_of (name : string) (o : string) : int option =
  let pre = name ^ "=" in
  if String.length o > String.length pre && String.sub o 0 (String.length pre) = pre then
    Option.map (max 1) (int_of_string_opt (String.sub o (String.length pre) (String.length o - String.length pre)))
  else None
(* `adaptive-pitch=K` (Loop_windows.adaptive_pitch) *)
let adaptive_cap_of = cap_of "adaptive-pitch"
(* `independent-trips=K` (Loop_windows.independent_trips) *)
let trips_cap_of = cap_of "independent-trips"
(* `round-room=K` (with `derive-contracts`): a round holds at most K check ancillas at once *)
let room_cap_of = cap_of "round-room"
(* `maintenance-routing=K`, `maintenance-classical=K` (Service_load.background_caps): a maintained
   block's round helpers schedule within K qubits/us of routing, K bits/us of classical data *)
let maintenance_routing_of = cap_of "maintenance-routing"
let maintenance_classical_of = cap_of "maintenance-classical"
(* `<service>-headroom=K` (admission control): the scheduler plans within K units of the service
   fewer than the machine has (below, after `reserve-maintenance`) *)
let headrooms = [ ("gate-headroom", 0); ("decoder-headroom", 2); ("classical-headroom", 3);
                  ("routing-headroom", 4); ("ancilla-headroom", 5) ]
let headroom_of (o : string) : (int * int) option =
  List.find_map (fun (name, i) -> Option.map (fun k -> (i, k)) (cap_of name o)) headrooms
(* `keep-routes=H1+H2..` (with `local-rounds`): round helpers that keep their routes from the first
   run.  L2b judges the final listing as always and still reroutes any other helper it does not
   prove; naming a helper whose calls it would prove only routes more gates (an over-charge).
   It saves the first compile when the helpers are known (Gidney2025: `surfaceRound__Surface`,
   whose first run cost 4-5 h only to be discarded). *)
let keep_routes_of (o : string) : string list option =
  let pre = "keep-routes=" in
  if String.length o > String.length pre && String.sub o 0 (String.length pre) = pre then
    Some (List.filter (( <> ) "") (String.split_on_char '+' (String.sub o (String.length pre) (String.length o - String.length pre))))
  else None

(* `listing_checks`: the checkers of the final listing (Sysc_listing); off only for the
   mutation controls, which plant a fault in the listing and run them themselves. *)
(* `local-rounds`: L2b did not prove a call of each of these round helpers (the helper, the
   call).  The rule then does not apply to them: the compile is run again with them routed. *)
exception Reroute of (string * string) list

(* `derive-contracts`: the `qubits` of every gadget a listing calls (Sysc_qubits).  A bound above
   the machine's qubits says nothing a caller can use: the machine's value is printed for it,
   as for a unit with no bound, and the reason is kept for the report.  [helper]: the bound a
   compiler helper has by its construction. *)
type qubits_contracts =
  { q_gadgets : (string * (int * string option * Sysc_qubits.bound)) list   (* printed, why the machine's, parts *)
  ; q_program_live : (int, string) result
  ; q_called : (string * string) list
  ; q_from_program : string list
  (* under the region rule: gadget, printed, the per-instance value, where they differ *)
  ; q_per_instance : (string * int * int) list }

(* how long an operation of a listing lasts on the machine *)
let op_hold (m : Sysc_machine.t) (o : Sys_ast.op) : idx option =
  match o.Sys_ast.kind with
  | Sys_ast.Gate1q _ -> Some (Lit m.Sysc_machine.gate1q_ns)
  | Sys_ast.Gate2q _ -> Some (Lit m.Sysc_machine.gate2q_ns)
  | Sys_ast.Measure _ -> Some (Lit m.Sysc_machine.measure_ns)
  | Sys_ast.Route -> Some (Lit m.Sysc_machine.route_ns)
  | Sys_ast.RequestAncilla _ -> Some (Lit m.Sysc_machine.reset_ns)
  | Sys_ast.ReleaseAncilla _ -> Some (Lit 0)
  (* `factory-supply`: the VM ends a request's frame no earlier than its slot window [t, t + output_period), so a
     trip's extent, and with it how many trips of a loop overlap, runs to the window's end *)
  | Sys_ast.RequestMagic k ->
      let hold = Sysc_machine.magic_hold m k in
      Some (Lit (match Sysc_machine.slot_ns m k with Some p -> max p hold | None -> hold))
  | Sys_ast.DecodeSyndrome _ -> Some (Sysc_machine.decode_latency_idx m (Scope_order.decode_bits o))
  | Sys_ast.DecodeSyndromeInput (_, input) ->
      Some (fold (Add (Sysc_machine.decode_latency_idx m (Scope_order.decode_bits o), input)))
  | Sys_ast.DecodeSyndromeStreamed _ -> Some (Scope_order.durations_of m o)
  | Sys_ast.PauliFrameUpdate | Sys_ast.PauliFrameTable | Sys_ast.ParityRecord _ -> Some (Lit m.Sysc_machine.frame_ns)
  (* a premise lasts its declared latency (docs/design/PREMISE_LAYER.md) *)
  | Sys_ast.Premise n -> Some (Lit (Premise_decl.field (Sysc_machine.premise m n) "latency"))
  | _ -> None

(* a premise's declared workspace, which the VM charges over its latency *)
let premise_workspace (m : Sysc_machine.t) (n : string) : int =
  match List.find_opt (fun (p : Premise_decl.t) -> p.Premise_decl.name = n) m.Sysc_machine.premises with
  | Some p -> Premise_decl.field p "workspace_qubits"
  | None -> 0

let rec qubits_contracts ?(region = false) ~(machine : Sysc_machine.t) ~(patch : (int * int) option)
    ~(params : Sysc_box.env) ~(roots : string list) ~(footprint : string -> Footprints.fp list option)
    ~(data_register : int option) ~(helper : string -> int option) (gadgets : Sys_ast.gadget list)
    (program : Sys_ast.prog) : qubits_contracts =
  let machine_qubits = machine.Sysc_machine.qubits in
  let c = Sysc_qubits.make ~region ~premise_workspace:(premise_workspace machine) ~params ~patch ~hold:(op_hold machine) gadgets in
  let d = Sysc_qubits.derive c ~roots ~footprint ~fixed:helper ~data_register gadgets program in
  { q_gadgets = List.map (fun (name, (b : Sysc_qubits.bound)) ->
      let value, why = match b.Sysc_qubits.qubits with
        | Ok a -> (a, None)
        | Error m -> (machine_qubits, Some m) in
      (name, if value > machine_qubits
             then (machine_qubits, Some (Printf.sprintf "the derived bound %d is above the machine's %d qubits" value machine_qubits), b)
             else (value, why, b))) d.Sysc_qubits.bounds
  ; q_program_live = d.Sysc_qubits.program_live
  ; q_called = d.Sysc_qubits.called; q_from_program = d.Sysc_qubits.from_program
  ; q_per_instance = [] }
  |> fun r ->
  if not region then r else begin
    let one = qubits_contracts ~region:false ~machine ~patch ~params ~roots ~footprint ~data_register ~helper
        gadgets program in
    { r with q_per_instance = List.filter_map (fun (name, (v, _, _)) ->
        match List.assoc_opt name one.q_gadgets with
        | Some (w, _, _) when w <> v -> Some (name, v, w)
        | _ -> None) r.q_gadgets }
  end

(* `derive-contracts`: the program's service peaks as the VM charges them, read from the listing
   (Sysc_qubits.root_peaks): each call at its callee's printed services over its printed window,
   an operation of the program at its own load. *)
let root_services ~(machine : Sysc_machine.t) ~(params : Sysc_box.env)
    ~(callee : string -> (int array * int * int) option) (gadgets : Sys_ast.gadget list) (program : Sys_ast.prog)
    : (int array * string list array, string) result =
  let own at ~(guard : Sys_ast.rec_band list) (o : Sys_ast.op) =
    let load = Sysc_machine.zero_services () in
    let patch = List.exists (fun (st : Sys_ast.site) -> st.Sys_ast.spauli <> None) o.Sys_ast.sites in
    match o.Sys_ast.kind with
    | Sys_ast.PauliFrameUpdate | Sys_ast.PauliFrameTable ->
        let bits = List.fold_left (fun acc (b : Sys_ast.rec_band) -> match acc, at (fold b.Sys_ast.rlen) with
          | Some a, Some n -> Some (a + n) | _ -> None) (Some 0) (guard @ o.Sys_ast.reads) in
        Option.map (fun b ->
          if b > 0 then load.(3) <- Sysc_machine.rate b machine.Sysc_machine.frame_ns;
          (load, machine.Sysc_machine.frame_ns)) bits
    | Sys_ast.ReleaseAncilla _ when not patch -> Some (load, 0)
    | _ -> None in
  Sysc_qubits.root_peaks (Sysc_qubits.make ~params ~patch:None ~hold:(op_hold machine) gadgets) ~services:6 ~callee ~own program

(* [checked_once table ?arg u check]: what [check] says of [u], asked again only when the unit
   kept under [u]'s name and [arg] is not [u] (compared whole).  For a check that reads its unit,
   what [arg] stands for (anything else it is called with) and nothing a pass changes.  A check
   may prove through Sysc_lin, whose forms read the facts in force: a verdict is kept and taken
   only where there is none (`Linear_bounds.has_facts`); under facts the check is asked every
   time.  A check that refuses (raises) keeps nothing. *)
let checked_once (table : (string * string, unit_ * 'a) Hashtbl.t) ?(arg = "") (u : unit_) (check : unit_ -> 'a) : 'a =
  if Linear_bounds.has_facts () then check u else
  match Hashtbl.find_opt table (u.uname, arg) with
  | Some (checked, r) when checked = u -> r
  | _ -> let r = check u in Hashtbl.replace table (u.uname, arg) (u, r); r

(* A pass is a function of its arguments: every module's counters, tables and memos start as a fresh
   process has them (each module's `reset`).  So the pass `local-rounds` runs after a `Reroute` is the
   compile `keep-routes` names, byte for byte, and a compile does not depend on the compiles before it
   in the process (test/pass_state).  Not reset: what the caller sets before a compile (`point` and its tables and texts,
   Expand_maintenance.explicit_maintenance, the printer's normaliser), the hooks modules wire at start-up, and
   Linear_facts.facts_gen, which only stamps memo entries and so never repeats: the default rule moves it on at
   every entry and exit, and under `fact-contexts` a generation names one fact context and one given out
   after a reset is new (Linear_bounds.fresh_gen). *)
let reset_pass_state () =
  List.iter (fun reset -> reset ())
    [ Sysc_ir.reset; Sysc_box.reset; Sysc_lin.reset; Sysc_prove.reset; Sysc_syscall.reset; Sysc_alloc.reset; Sysc_opt.reset
    ; Sysc_expand.reset; Sysc_templates.reset; Sysc_schedule.reset; Sysc_keep.reset; Sysc_listing.reset
    ; Sysc_transversal.reset; Sysc_record_cases.reset; Sysc_table_cert.reset; Sysc_cat_gates.reset
    ; Sysc_cover_overlap.reset ]

(* The options the provers and the listing checks read, set at the start of every pass (and by the
   replay tools, from SYSC_REPLAY_OPTS); each of these rules is opt-in *)
let set_prover_options (opts : string list) =
  Exact_forms.exact_quotients := List.mem "exact-quotients" opts;
  Linear_facts.fact_contexts := List.mem "fact-contexts" opts;
  Linear_facts.normal_keys := List.mem "normal-keys" opts;
  Linear_facts.opaque_keys := List.mem "opaque-keys" opts;
  Allocation_overlap.presence_cap := List.mem "presence-cap" opts;
  Trip_order.empty_ranges := List.mem "empty-ranges" opts;
  Sysc_prove.atom_bounds_checks := List.mem "atom-bounds" opts;
  Work_demand.census_forms := List.mem "census-forms" opts

let rec compile ?(maintain = true) ?(keep_ir = false) ?(opts = []) ?(listing_checks = true)
    ?(budgets : (string * string * int) list = []) ?(machine_inputs : string list = [])
    ~(machine : Sysc_machine.t) ~(spec_text : string) (input : Qec_ast.qec_file) : output =
  List.iter (fun o -> if not (List.mem o optimizations) && adaptive_cap_of o = None && trips_cap_of o = None
                         && room_cap_of o = None && keep_routes_of o = None && headroom_of o = None
                         && maintenance_routing_of o = None && maintenance_classical_of o = None
                         && cap_of "unit-share" o = None
                         && cap_of "footprint-limit" o = None
                         && not (String.length o > 12 && String.sub o 0 12 = "share-roots=")
                         && not (String.length o > 8 && String.sub o 0 8 = "premise=") then
    refuse "unknown optimization `%s` (known: %s)" o (String.concat ", " optimizations)) opts;
  (* each further run adds a helper to the routed ones, so there are at most as many runs as
     round helpers, plus one; with the option off there is one run and no judgement.
     Admission control: a plan whose load C6 finds above the machine (a load P6 does not place,
     a live patch's maintenance) is made again with that excess held back (`extra`, the planning
     margin), at most four times; the compile is refused only when that does not end it. *)
  let extra = Sysc_machine.zero_services () and replans = ref 0 and first_over = ref None in
  let rec run (routed : (string * string) list) =
    Service_load.last_over := None;
    match Gexpr.with_physical_fold_cache (fun () ->
        compile_shared ~routed ~extra ~maintain ~keep_ir ~opts ~listing_checks ~budgets ~machine_inputs ~machine ~spec_text input) with
    | out -> out
    | exception Reroute more ->
        List.iter (fun (h, m) -> Printf.eprintf "[sysc] local-rounds: `%s` keeps its routes: %s\n%!" h m) more;
        run (routed @ more)
    | exception (Sysc_ir.Refused msg as e) ->
        (match !Service_load.last_over, !first_over with
         (* `replan-once`: the same finding after a plan that held it back: more of it will not help *)
         | Some _, Some first when first = msg && List.mem "replan-once" opts -> raise e
         | Some (i, excess, m), _ when m = msg && excess > 0 && !replans < 4 ->
             incr replans;
             if !first_over = None then first_over := Some msg;
             extra.(i) <- extra.(i) + excess;
             Printf.eprintf "[sysc] admission control: %s; planned again with %d more of %s held back\n%!"
               msg excess Sysc_machine.service_names.(i);
             run routed
         (* planning again did not end it: the refusal names C6's first finding *)
         | _, Some first when first <> msg ->
             raise (Sysc_ir.Refused (Printf.sprintf "%s; planned again with it held back: %s" first msg))
         | _ -> raise e) in
  let kept = List.concat (List.filter_map keep_routes_of opts) in
  if kept <> [] && not (List.mem "local-rounds" opts) then refuse "`keep-routes` needs `local-rounds`";
  let out = run (List.map (fun h -> (h, "named by `keep-routes`")) kept) in
  (* a named helper must be a round helper of this listing: a misspelt name would be silently inert *)
  List.iter (fun h ->
    if not (Expand_env.is_round_helper h && List.exists (fun (g : Sys_ast.gadget) -> g.Sys_ast.gname = h) out.file.Sys_ast.gadgets)
    then refuse "`keep-routes` names `%s`, which is not a round helper of this listing" h) kept;
  out

and compile_shared ~routed ~(extra : int array) ~maintain ~keep_ir ~opts ~listing_checks ~budgets ~machine_inputs ~(machine : Sysc_machine.t) ~(spec_text : string) (input : Qec_ast.qec_file) : output =
  (* Bounds over a loop index divide exactly by a divisor that does not mention the index
     (natural division is monotone in its dividend for every fixed divisor).  Without it a
     divisor of unknown lower bound is dropped: `x / gSep` becomes `x`, a 1024-fold loose
     runway-adder period on GE2021. *)
  Gexpr.tight_division := true;
  reset_pass_state ();
  set_prover_options opts;
  (* The one-basis model (`check_bases: 1 total` in the machine's `spec inputs.maintenance`, CainXu2026 F22): a CSS
     code's X checks and Z checks become the check phases `x` and `z`, whose rounds alternate on one set of measure
     qubits; the maintenance contract states it (`check_bases`) and the VM charges the larger basis. *)
  let one_basis = machine.Sysc_machine.check_bases = Some 1 in
  let input = if not one_basis then input
    else { input with Qec_ast.codes = List.map Code.with_basis_phases input.Qec_ast.codes } in
  (* `derive-contracts`: every printed contract is derived, and the schedule is a function of
     the machine, the parameter point and the options only: no authored contract is read
     ([spec_text] is ignored), a packed call reserves its callee's derived profile, and a
     user's [budgets] are requirements checked on the derived contracts after scheduling *)
  let derive = List.mem "derive-contracts" opts in
  (* `region-qubits` (with `derive-contracts`): `qubits` per summarised region instead of per
     called instance (Sysc_qubits): a compatibility rule for a VM that measures a callee once
     for a whole loop of calls *)
  let region_qubits = List.mem "region-qubits" opts in
  if region_qubits && not derive then
    refuse "`region-qubits` selects the footprint rule of the derived `qubits`: it needs `derive-contracts`";
  if derive && !point = None then
    refuse "`derive-contracts` prints bounds over the instances called at one parameter point: give the point (--point)";
  if budgets <> [] && not derive then refuse "budgets are requirements on derived contracts: they need `derive-contracts`";
  List.iter (fun o ->
    let pre = "round-room=" in
    let n = String.length pre in
    if String.length o >= n && String.sub o 0 n = pre then
      match int_of_string_opt (String.sub o n (String.length o - n)) with
      | Some k when k >= 1 -> ()
      | _ -> refuse "`%s`: a round holds at least one check ancilla (round-room=K, K >= 1)" o) opts;
  if List.exists (fun o -> room_cap_of o <> None) opts && not derive then
    refuse "`round-room=K` caps the derived round room: it needs `derive-contracts`";
  let declarations = if derive then [] else System_contracts.parse spec_text in
  (* P1 *)
  let adm = timed "P1 admit" (fun () -> Sysc_admit.admit input) in
  let code = adm.Sysc_admit.code in
  let f = match !point with
    | Some point -> Record_parities.normalize ~point adm.Sysc_admit.file
    | None -> adm.Sysc_admit.file in
  (* a multi-code file (P2-sys): its typed families; each block of family F is |F's code| qubits *)
  let families = adm.Sysc_admit.families in
  (* the program's data register, in qubits: every data family's blocks times its code's size *)
  let data_width = match families with
    | None -> fold (Mul (adm.Sysc_admit.data_blocks, Lit code.Code.n))
    | Some fs -> Qec_families.physical_width fs in
  (* The measure qubits of the data register under background maintenance (F50): every data
     block is maintained for the whole program, and the VM charges each its code's check
     qubits beside its data qubits.  They are part of what the machine must hold before any
     ancilla is requested, in a single-code file and in a multi-family one alike. *)
  let background_measure : idx =
    if not maintain then Lit 0 else
    match families with
    | None -> fold (Mul (adm.Sysc_admit.data_blocks, Lit (Code.measure_count ~one_basis code)))
    | Some fs -> List.fold_left (fun acc (fm : Qec_families.family) ->
        fold (Add (acc, Mul (fm.Qec_families.count, Lit (Code.measure_count ~one_basis fm.Qec_families.code)))))
        (Lit 0) (Qec_families.data fs) in
  (* the block size of a compiler helper: its own code's (multi-code), else the file's *)
  let helper_n name =
    if Expand_env.is_round_helper name then (Expand_env.helper_code code name).Code.n
    else (Expand_env.tagged_code code name).Code.n in
  (* `derive-contracts`: the check ancillas a round holds at once.  Without the option it is
     the round helper's authored qubit limit; with it, what the machine has beside the qubits
     the VM charges before any ancilla is requested at the point: the data register and, under
     background maintenance of a single code, its blocks' measure qubits.  At least one. *)
  let derived_room : int option =
    if not derive then None else
    let at x = match List.assoc_opt x (Option.get !point) with
      | Some v -> v
      | None -> (match List.assoc_opt x adm.Sysc_admit.file.Qec_ast.witness with
          | Some v -> v | None -> raise Not_found) in
    match (try Some (Gexpr.idx_eval at (fold data_width)) with _ -> None) with
    | None -> None
    | Some dw ->
        let measure = if maintain && families = None then dw / code.Code.n * Code.measure_count ~one_basis code else 0 in
        (* the derivation cannot see the ancillas a caller holds when it calls a round (the
           round is compiled before its callers): `round-room=K` caps the room for a program
           that needs the room left to its callers *)
        let cap = List.fold_left (fun acc o -> match room_cap_of o with Some k -> min acc k | None -> acc) max_int opts in
        Some (max 1 (min cap (machine.Sysc_machine.qubits - dw - measure))) in
  (* P2 *)
  Hashtbl.reset Sys_ast.listing_tables;
  (* a synthesized rotation walks its certified word, so its tables are known: the listing states
     those that the point leaves out *)
  if !point <> None then
    List.iter (fun (name, entries) ->
      if not (List.mem_assoc name !point_texts) then Sys_ast.register_table name entries)
      (Rotation_synthesis.tables ());
  Sys_ast.certificates := [];
  Expand_checks.colour_rounds := List.mem "colour-rounds" opts;
  Expand_checks.route_rounds := List.mem "route-rounds" opts;
  Expand_windows.layered_windows := List.mem "layered-windows" opts;
  Table_numbers.enabled := List.mem "table-numbers" opts;
  Service_demand.stream_decodes := List.mem "stream-decodes" opts;
  Service_demand.stream_records := List.mem "stream-records" opts;
  Round_blocks.div_blocks := List.mem "div-blocks" opts;
  Round_blocks.site_blocks := List.mem "site-blocks" opts;
  Expand_checks.round_major := List.mem "round-major" opts || List.mem "seam-rounds" opts;
  Expand_checks.layered_rounds := List.mem "layered-rounds" opts;
  Expand_checks.transversal_layers := List.mem "transversal-layers" opts;
  Expand_checks.reset_once := List.mem "reset-once" opts;
  Expand_checks.merge_prep := List.mem "merge-prep" opts;
  Expand_checks.seam_rounds := List.mem "seam-rounds" opts;
  (* `premise=NAME` (docs/design/PREMISE_LAYER.md): a paper's undemonstrated construction lowered to the
     machine file's `spec premise.NAME`; a figure that uses one is conditional on it *)
  (* `premise=NAME@CODE`: only the constructions whose blocks are all of code CODE, a code of the program *)
  Expand_premise.premise_codes := [];
  (* `premise=NAME:GADGET` (the `call` kind): each call of GADGET or of a copy of it is the declared premise *)
  Expand_premise.premise_calls := List.filter_map (fun o ->
      if String.length o > 8 && String.sub o 0 8 = "premise=" && String.contains o ':' then begin
        let k = String.sub o 8 (String.length o - 8) in
        let i = String.index k ':' in
        let name = String.sub k 0 i and g = String.sub k (i + 1) (String.length k - i - 1) in
        if name = "" || g = "" then refuse "`premise=%s`: the call kind is `premise=NAME:GADGET`" k;
        if List.mem name Expand_premise.premise_kinds then
          refuse "`premise=%s`: `%s` names a lowering of its own; a call premise needs a name of its own" k name;
        let n = String.length g in
        if not (List.exists (fun (x : Qec_ast.gadget) -> let x = x.Qec_ast.gname in
            x = g || (String.length x > n + 2 && String.sub x 0 (n + 2) = g ^ "__")) input.Qec_ast.gadgets) then
          refuse "`premise=%s`: the program has no gadget `%s`, nor a copy of it (`%s__…`)" k g g;
        ignore (Sysc_machine.premise machine name);
        Some (name, g)
      end else None) opts;
  Expand_premise.premises := List.filter_map (fun o ->
      if String.length o > 8 && String.sub o 0 8 = "premise=" && String.contains o ':' then
        Some (String.sub o 8 (String.index o ':' - 8))
      else if String.length o > 8 && String.sub o 0 8 = "premise=" then begin
        let k = String.sub o 8 (String.length o - 8) in
        let k = match String.index_opt k '@' with
          | None -> k
          | Some i ->
              let name = String.sub k 0 i and c = String.sub k (i + 1) (String.length k - i - 1) in
              let codes = List.map (fun (b : Code.block) -> b.Code.name) input.Qec_ast.codes in
              if not (List.mem c codes) then
                refuse "`premise=%s@%s`: `%s` is not a code of the program (its codes: %s)" name c c (String.concat ", " codes);
              Expand_premise.premise_codes := (name, c) :: !Expand_premise.premise_codes;
              name in
        if not (List.mem k Expand_premise.premise_kinds) then
          refuse "`premise=%s`: no lowering is named `%s` (known: %s)" k k (String.concat ", " Expand_premise.premise_kinds);
        ignore (Sysc_machine.premise machine k);
        Some k
      end else None) opts;
  Expand_checks.seam_layer := List.mem "seam-layer" opts;
  Expand_checks.literal_members := List.mem "literal-members" opts;
  Expand_checks.cat_labels := List.mem "cat-labels" opts;
  Expand_env.contact_rounds := List.mem "contact-rounds" opts;
  Address_separation.kbase_apart := List.mem "contact-rounds" opts;
  Gexpr.keep_wide_powers := List.mem "seam-layer" opts || List.mem "wide-powers" opts;
  Expand_checks.clone_requires := List.mem "clone-requires" opts;
  Expand_checks.heavy_route := List.mem "heavy-route" opts;
  Expand_checks.local_rounds := List.mem "local-rounds" opts;
  Expand_checks.local_rounds_code := (if !Expand_checks.local_rounds then Some code else None);
  Expand_checks.routed_helpers := List.map fst routed;
  (* `local-rounds`: P4's patch-local operands of a round helper, and C4's own rule (neither
     for a helper that keeps its routes) *)
  let p4_local (u : unit_) = Sysc_syscall.patch_local ~code u in
  let c4_local (u : unit_) = Expand_checks.c4_local_rounds code u.uname in
  (* The codes whose blocks background maintenance covers (a multi-code file: its data families'
     codes in order, then the encoded-ancilla code), and the round helpers their contracts are
     derived from. *)
  let maintained_codes () : Code.block list = match families with
    | None -> [ code ]
    | Some fs ->
        let codes = List.fold_left (fun acc (fm : Qec_families.family) ->
            if List.exists (fun (c : Code.block) -> c.Code.name = fm.Qec_families.code.Code.name) acc then acc
            else acc @ [ fm.Qec_families.code ]) [] (Qec_families.data fs) in
        if List.exists (fun (c : Code.block) -> c.Code.name = code.Code.name) codes then codes
        else codes @ [ code ] in
  (* a helper's code tag: a multi-code file's (Expand_env.code_tag, which P2 sets up; here from
     the families, so that the names are right before P2 too) *)
  let maintenance_rounds (c : Code.block) : string list =
    let tag = if families = None then None else Some c.Code.name in
    match c.Code.phases with
    | [] -> [ Expand_env.round_helper_name ?code:tag ~port:false None ]
    | phases -> List.map (fun (ph : Code.phase) ->
        Expand_env.round_helper_name ?code:tag ~port:false (Some ph.Code.pname)) phases in
  (* `maintenance-routing=K`, `maintenance-classical=K`: every maintenance round helper is routed
     (P4) and scheduled (P6) within K qubits/us of routing, K bits/us of classical data, before
     any of them is compiled: the reserve, the program's calls and the contracts of P3 read the
     same helper.  A round of all its checks at once is bursty (its measurements' bits in one
     measurement time); a share spreads it, and the block is charged at most the share. *)
  Hashtbl.reset Service_load.background_caps;
  let share of_opt = List.fold_left (fun acc o -> match of_opt o with Some k -> min acc k | None -> acc) max_int opts in
  let routing_share = share maintenance_routing_of and classical_share = share maintenance_classical_of in
  if routing_share < max_int || classical_share < max_int then begin
    if not maintain then
      refuse "`maintenance-routing=K` and `maintenance-classical=K` cap the rounds of background maintenance: they need it";
    let cap = Array.make 5 max_int in
    cap.(3) <- classical_share;
    cap.(4) <- routing_share;
    List.iter (fun name -> Hashtbl.replace Service_load.background_caps name cap)
      (List.concat_map maintenance_rounds (maintained_codes ()))
  end;
  (* P4's route size: one route holds what the routing bandwidth delivers in a route's latency;
     a helper under a share is routed within its share *)
  let p4_limit (u : unit_) : int = match Hashtbl.find_opt Service_load.background_caps u.uname with
    | Some cap -> Sysc_syscall.route_limit { machine with Sysc_machine.routing_bw = min machine.Sysc_machine.routing_bw cap.(4) }
    | None -> Sysc_syscall.route_limit machine in
  Expand_checks.route_capacity := Sysc_syscall.route_limit machine;
  (* An authored resource_interface bounds the private qubits a call holds at once
     (`private_qubits`, checked by the VM against the call's peak less its borrows). *)
  let interface_private name =
    match List.find_opt (fun d -> d.System_contracts.name = name) declarations with
    | Some { System_contracts.interface = Some line; _ } ->
        let key = "private_qubits:" in
        let rec find i =
          if i + String.length key > String.length line then None
          else if String.sub line i (String.length key) = key then
            let rest = String.trim (String.sub line (i + String.length key)
                                      (String.length line - i - String.length key)) in
            (match String.split_on_char ' ' rest with
             | v :: "total;" :: _ | v :: "total" :: _ | v :: "total}" :: _ -> int_of_string_opt v
             | _ -> None)
          else find (i + 1) in
        find 0
    | _ -> None in
  let cap_private name b = match interface_private name, b with
    | Some p, Some b -> Some (min p b) | Some p, None -> Some p | None, b -> b in
  Expand_checks.round_room := (fun name -> cap_private name @@
    match List.find_opt (fun d -> d.System_contracts.name = name) declarations with
    | Some d -> Option.map (fun q -> q - helper_n name) (List.assoc_opt "qubits" d.System_contracts.fields)
    | None -> derived_room);
  Expand_checks.parallel_decode := List.mem "parallel-decode" opts;
  Expand_checks.independent_decodes := List.mem "independent-decodes" opts;
  Expand_checks.cell_decode := List.mem "cell-decode" opts;
  Expand_checks.cat_checks := List.mem "cat-checks" opts;
  Expand_lattice.lattice_surgery := List.mem "lattice-surgery" opts;
  Expand_env.defer_frames := List.mem "defer-frames" opts;
  Expand_ladders.frame_widths := List.mem "frame-widths" opts;
  Expand_extractor.extractors := List.mem "extractors" opts;
  Service_load.early_readouts := List.mem "early-readouts" opts;
  Expand_ladders.fan_ladders := List.mem "fan-ladders" opts;
  Expand_ladders.fan_literals := List.mem "fan-literals" opts;
  (* `factory-holds` is read by P2 (the request check), P6 and C6: set before all of them *)
  Sysc_machine.factory_holds := List.mem "factory-holds" opts;
  Sysc_machine.factory_supply := List.mem "factory-supply" opts;
  (* the VM reads a contract's supply whatever the options: a listing must be compiled the same way *)
  if (not !Sysc_machine.factory_supply) && supply_contracts machine <> [] then
    refuse "the machine's factory contracts declare `output_period`: compile with `factory-supply`";
  List.iter (fun c ->
      let field = Sysc_machine.factory_field c in
      if field "output_period" < field "latency" then
        refuse "a factory contract's `output_period` %d ns is below its `latency` %d ns: a factory makes one state per latency at best; declare more factories"
          (field "output_period") (field "latency"))
    (supply_contracts machine);
  if !Sysc_machine.factory_supply && List.mem "late-requests" opts then
    refuse "`factory-supply` and `late-requests` do not go together: a supply request has no latency to move";
  Expand_ladders.fan_cap := min 256 machine.Sysc_machine.max_parallel_gates;
  Hashtbl.reset Expand_ladders.fan_widths;
  Hashtbl.reset Expand_checks.independent_binders;
  Address_separation.reset_apart ();
  Hashtbl.reset Expand_checks.family_binders;
  Expand_checks.family_conditions := [];
  Expand_checks.families_proved := 0;
  (* The scheduler's options, set before P6 and before the helper-span pre-pass below. *)
  let set_schedule_flags () =
    (* pack-calls: the profile the VM reserves for each authored contract *)
    Footprints.pack_calls := List.mem "pack-calls" opts;
    Loop_windows.pipeline_loops := List.mem "pipeline-loops" opts;
    Loop_windows.pack_loops := List.mem "pack-loops" opts;
    Loop_clocks.trip_clocks := List.mem "trip-clocks" opts;
    Loop_clocks.set_bits := List.mem "set-bits" opts;
    Footprints.merge_maintenance := List.mem "merge-maintenance" opts;
    if !Loop_clocks.set_bits then List.iter (fun (t, a) -> Hashtbl.replace Loop_clocks.point_tables t a) !point_tables;
    Loop_clocks.dyadic_clocks := List.mem "dyadic-clocks" opts;
    Span_bounds.min_arms := List.mem "min-arms" opts;
    Pipelining.reuse_instances := List.mem "reuse-instances" opts;
    Service_demand.derive_decoders := List.mem "derive-decoders" opts || (derive && maintain);
    (* `derive-contracts`: the contract declares the round's routing, and it is charged *)
    Service_demand.maintenance_routing := derive;
    Footprints.actual_services := List.mem "actual-services" opts || derive;
    Service_load.recursion_share := List.mem "recursion-share" opts;
    Service_load.late_items := List.mem "late-items" opts;
    Service_load.late_holders := List.mem "late-holders" opts;
    Address_separation.magic_in_apart := List.mem "magic-in-apart" opts;
    Service_load.late_requests := List.mem "late-requests" opts;
    Service_load.frame_layers := List.mem "frame-layers" opts;
    Service_load.prompt_releases := List.mem "prompt-releases" opts;
    Packed_items.memory_tails := List.mem "memory-tails" opts;
    Service_load.late_prep := List.mem "late-prep" opts;
    Service_demand.software_frames := List.mem "software-frames" opts;
    Service_load.patch_loads := List.mem "patch-loads" opts;
    Pipelining.wide_loops := List.mem "wide-loops" opts;
    Loop_windows.guard_windows := List.mem "guard-windows" opts;
    Loop_windows.guard_cuts := List.mem "guard-cuts" opts;
    Loop_windows.case_windows := List.mem "case-windows" opts;
    Loop_windows.call_windows := List.mem "call-windows" opts;
    Footprints.spacelike_trips := List.mem "spacelike-trips" opts;
    Loop_clocks.exact_clocks := List.mem "exact-clocks" opts;
    Span_bounds.bit_slots := List.mem "bit-slots" opts;
    Dependences.parity_hulls := List.mem "parity-hulls" opts;
    Loop_clocks.level_clocks := List.mem "level-clocks" opts;
    Operation_keys.monus_keys := List.mem "monus-keys" opts;
    Footprints.yield_decodes := List.mem "yield-decodes" opts;
    Loop_windows.adaptive_cap := List.fold_left (fun acc o -> match adaptive_cap_of o with
      | Some k -> min acc k | None -> acc) max_int opts;
    Loop_windows.adaptive_pitch := List.mem "adaptive-pitch" opts || !Loop_windows.adaptive_cap < max_int;
    Loop_windows.enclosing_loops := [];
    Loop_windows.trips_cap := List.fold_left (fun acc o -> match trips_cap_of o with
      | Some k -> min acc k | None -> acc) max_int opts;
    Loop_windows.independent_trips := List.mem "independent-trips" opts || !Loop_windows.trips_cap < max_int;
    Sysc_ir.closed_spans := List.mem "closed-spans" opts;
    Declared_spans.point_ends := List.mem "point-ends" opts;
    Footprints.coarse_footprints := List.mem "coarse-footprints" opts;
    Footprints.split_hulls := List.mem "split-hulls" opts;
    Footprints.printed_reservations := List.mem "printed-reservations" opts && derive;
    Footprints.bounded_peaks := List.mem "bounded-peaks" opts;
    Footprints.fp_limit_ref := List.fold_left (fun acc o -> match cap_of "footprint-limit" o with
      | Some k -> max acc k | None -> acc) 4096 opts;
    Service_load.unit_share := List.fold_left (fun acc o ->
      match String.split_on_char '=' o with
      | [ "unit-share"; k ] -> (try max acc (int_of_string k) with _ -> acc) | _ -> acc) 1 opts;
    Loop_windows.trip_conditions := [];
    Footprints.fp_guards := !Loop_windows.independent_trips;
    Derived_contract.derive_contracts := derive;
    Service_load.decoder_bw_bound := machine.Sysc_machine.decoder_bw in
  (* `derive-decoders` (given, or implied by `derive-contracts` under background maintenance)
     prints `decode_batch_rounds` in every maintenance contract, and only the machine's
     `decoder_window_rounds` bounds that batch: the VM refuses the field on a machine without it
     (MAINTENANCE_DECODE).  Refused here, before any pass runs, instead of compiling a listing
     that cannot be validated. *)
  if maintain && (derive || List.mem "derive-decoders" opts)
     && machine.Sysc_machine.decoder_window_rounds = None then
    refuse "%s needs the machine field `decoder_window_rounds` (the rounds of syndrome a decoder may \
            buffer): it prints `decode_batch_rounds` in the maintenance contracts, which only that field \
            bounds, and the VM refuses such a listing on a machine without it (MAINTENANCE_DECODE)"
      (if List.mem "derive-decoders" opts then "`derive-decoders`"
       else "`derive-contracts` under background maintenance");
  (* Multi-code explicit maintenance by wall time (Expand_maintenance.maintain_register's [wall]): an
     idle block gets the rounds of its own helper that cover the extraction's wall time, so P2
     needs each round helper's scheduled span before it expands anything.  Every round helper
     of the file's codes (data and port registers, every phase and all checks) is compiled
     here on its own with the passes an emitted one gets (the optional loop passes, P4, C4, P5,
     P6), as the maintenance-only helpers of background mode are; one that does not compile
     alone has no span, and P2 refuses only if it needs it.  Single-code files and the other
     maintenance modes skip this: their bytes cannot move. *)
  Hashtbl.reset Expand_maintenance.helper_spans;
  if families <> None && !Expand_maintenance.explicit_maintenance then
    timed "P2 helper spans" (fun () ->
      Expand_env.file_codes := f.Qec_ast.codes;
      set_schedule_flags ();
      let batch_limit = match Ancilla_prepare.capacity ~qubits_per_us:machine.Sysc_machine.ancilla_bw
          ~latency_ns:machine.Sysc_machine.reset_ns with
        | Ok n when n >= 1 -> n
        | _ -> refuse "the ancilla bandwidth cannot prepare one qubit per reset" in
      let ctx = { Service_demand.m = machine; spans = Hashtbl.create 16; formals = Hashtbl.create 16
                ; batch_limit; helper = false; counter = 0 } in
      let span_of name =
        let u = Round_helpers.round_helper_named code name in
        let u = if List.mem "peel-first" opts then { u with ubody = Sysc_opt.peel_first u.ubody } else u in
        let u = if List.mem "unroll-small" opts then { u with ubody = Unit_rewrites.unroll_small u.ubody } else u in
        let u = Sysc_syscall.unit_ ~one_route:!Expand_checks.route_rounds ?local:(p4_local u) ~limit:(p4_limit u) u in
        Sysc_check.syscalls ?local_rounds:(c4_local u) u;
        if Sysc_check.group_bounds u <> [] then refuse "group bounds";
        let saved = Hashtbl.copy Sysc_alloc.recursions in
        let placed = Fun.protect ~finally:(fun () ->
            Hashtbl.reset Sysc_alloc.recursions;
            Hashtbl.iter (Hashtbl.replace Sysc_alloc.recursions) saved)
          (fun () -> Sysc_alloc.file ~maintain ~qec_syn:(Lit 0) ~qec_rec:(Lit 0) [ u ]) in
        let u = List.hd placed.Sysc_alloc.aunits in
        let budget = cap_private name
            (match List.find_opt (fun d -> d.System_contracts.name = name) declarations with
             | Some d -> Option.map (fun q -> q - helper_n name) (List.assoc_opt "qubits" d.System_contracts.fields)
             | None -> None) in
        Hashtbl.reset Sysc_syscall.key_memo;
        let _, sp = Gexpr.with_physical_fold_cache (fun () -> Sysc_schedule.unit_ ctx ~budget u) in
        match fold sp with Lit v -> Some v | _ -> None in
      List.iter (fun (c : Code.block) ->
        List.iter (fun port ->
          List.iter (fun phase ->
            let name = Expand_env.round_helper_name ~code:c.Code.name ~port phase in
            match (try span_of name with
                   | Sysc_ir.Refused _ | Sysc_check.Violation _ | Failure _ | Invalid_argument _ -> None) with
            | Some v -> Hashtbl.replace Expand_maintenance.helper_spans name v
            | None -> ())
            (None :: List.map (fun (ph : Code.phase) -> Some ph.Code.pname) c.Code.phases))
          [ false; true ])
        f.Qec_ast.codes);
  let ex = timed "P2 expand" (fun () -> Sysc_expand.expand_file ?families ~code ~machine
      ~data_family:adm.Sysc_admit.data_family ~data_blocks:adm.Sysc_admit.data_blocks f) in
  (* the word walks of synthesized rotations, after every item is expanded *)
  let ex = { ex with Sysc_expand.units =
    Sysc_expand.walk_units f @ ex.Sysc_expand.units } in
  (* `premise=NAME:GADGET`: the calls of GADGET, and of its copies, become the premise *)
  let ex = { ex with Sysc_expand.units = Expand_premise.lower_premise_calls ~code ~units:ex.Sysc_expand.units } in
  let d2 = if keep_ir then [ dump_units "P2 expand (VPC)" ex.Sysc_expand.units ] else [] in
  (* C2: the emitted templates against the declared code. *)
  let c2 = try timed "C2 templates" (fun () -> Sysc_templates.check ~code ex.Sysc_expand.units)
    with Fragment_simulation.Mismatch m -> refuse "C2 (templates) refused: %s" m in
  (* C2's verdict as soon as it is known: a long compile may end before the report *)
  Printf.eprintf "[sysc] C2: %d helper checks, %d merges, %d representative alternatives, %d dispatched merges (%d parametric), %d unverified, %d side conditions\n%!"
    c2.Merge_checks.helper_checks c2.Merge_checks.merges c2.Merge_checks.dispatch_alternatives
    c2.Merge_checks.dispatched_merges c2.Merge_checks.parametric_merges
    (List.length c2.Merge_checks.unverified) (List.length c2.Merge_checks.side_conditions);
  Printf.eprintf "[sysc] C2 families: %d instances of emitted family merges\n%!" c2.Merge_checks.family_cases;
  if !Expand_checks.seam_rounds then
    Printf.eprintf "[sysc] seam-rounds: %d merges read their seam within their rounds\n%!" !Expand_prog.seam_fused;
  List.iter (fun k -> Printf.eprintf "[sysc] premise %s: %d constructions lowered to `spec premise.%s` (a figure conditional on it)\n%!"
      k (Option.value ~default:0 (Hashtbl.find_opt Expand_premise.premise_counts k)) k)
    (List.concat_map (fun k -> if k = "expected_fixup" then [ k; "expected_fixup2" ] else [ k ]) (List.sort_uniq compare !Expand_premise.premises));
  (* presences the carried preconditions decide (always on; Unit_rewrites.decide_presences): the
     body is the same program at every call, where the precondition holds *)
  let units = List.map (fun (u : unit_) ->
    match Hashtbl.find_opt Expand_env.unit_requires u.uname with
    | None -> u
    | Some r ->
        let ge, ne = Linear_bounds.facts_of_requires r in
        Linear_bounds.with_facts ~ge ~ne (fun () ->
          { u with ubody = Unit_rewrites.monus_bounds (Unit_rewrites.map_idx_prog (fun x -> Unit_rewrites.decide_presences x) u.ubody) }))
    ex.Sysc_expand.units in
  let ex = { ex with Sysc_expand.units } in
  (* optional: the controls of product measurements and the merge qubits in the conjugate basis,
     so that a unit holds CNOT gates, X and Z readouts and preparations of |0> and |+> only
     (Sysc_cat_gates; after C2, which checked the units as P2 wrote them) *)
  let ex = if List.mem "cat-gates" opts then begin
      (* `cat-rotations-outside`: the item gadgets of a rotation's Clifford+T word (`synthItem..`) hold
         Hadamard, S and Y-controlled gates, which a cat qubit does not have and the pass cannot
         rewrite.  With the option they stay as P2 wrote them and are counted; the listing's census
         (`gate_alphabet --cat`) then reports their gates outside the alphabet.  Without it such a
         unit refuses the compile.  On a block with several logical qubits an item's factor is a call
         of its row's ladder (Sysc_cat_gates.left_as_written): an item that calls a Z ladder is
         rewritten with it, and a Y ladder only kept items call stays as written with them, its
         contract printed over every arm (Derived_contract.every_arm). *)
      let is_item = Expand_env.has_prefix "synthItem" in
      let items, ladders = if not (List.mem "cat-rotations-outside" opts) then ([], []) else
          Sysc_cat_gates.left_as_written ~item:is_item
            (List.map (fun (u : unit_) -> (u.uname, u.ubody)) ex.Sysc_expand.units) in
      Derived_contract.every_arm := ladders;
      let ex = { ex with Sysc_expand.units = List.map (fun (u : unit_) ->
          if List.mem u.uname items || List.mem u.uname ladders then u else
          try { u with ubody = Sysc_cat_gates.apply u.uname u.ubody }
          with Sysc_cat_gates.Not_cat m -> refuse "cat-gates refused: %s" m) ex.Sysc_expand.units } in
      if items <> [] then
        Printf.eprintf "[sysc] cat-rotations-outside: %d rotation item gadgets left as written, outside a cat qubit's operations%s\n%!"
          (List.length items)
          (if ladders = [] then "" else Printf.sprintf ", with %d Y ladders they call" (List.length ladders));
      Printf.eprintf "[sysc] cat-gates: %d product measurements with their control in the conjugate basis, %d merge groups conjugated, %d Hadamards kept as preparations of |+> on fresh qubits%s\n%!"
        !Sysc_cat_gates.windows !Sysc_cat_gates.conjugated !Sysc_cat_gates.plus_preparations
        (if !Sysc_cat_gates.dispatched = 0 then ""
         else Printf.sprintf ", %d Z ladders with their alternatives conjugated" !Sysc_cat_gates.dispatched);
      ex end else ex in
  (* optional: a guard and the negated guard on one band, one after the other, as a record case
     (Sysc_record_cases) *)
  let ex = if List.mem "record-cases" opts then begin
      let ex = { ex with Sysc_expand.units = List.map (fun (u : unit_) ->
          { u with ubody = Sysc_record_cases.apply u.ubody }) ex.Sysc_expand.units } in
      Printf.eprintf "[sysc] record-cases: %d guard pairs as record cases\n%!" !Sysc_record_cases.count;
      ex end else ex in
  (* optional: a word of a bounded table written bit by bit runs its set bits only, from the table's set-bit
     certificate the point gives (Sysc_table_cert; Pinnacle F22) *)
  let ex = if List.mem "table-cert" opts then begin
      let scalars = Option.value ~default:[] !point in
      if Sysc_table_cert.configure ~scalars ~tables:!point_tables ~texts:!point_texts = [] then
        refuse "table-cert: the point gives no set-bit certificate (TcertBase, TcertWidth, Tpop, Tpos)";
      let env = List.map (fun (k, v) -> (k, Gexpr.Lit v)) scalars in
      let value e = match Gexpr.fold (Gexpr.subst_env env e) with Gexpr.Lit n -> Some n | _ -> None in
      let ex = { ex with Sysc_expand.units = List.map (fun (u : unit_) ->
          { u with ubody = Sysc_table_cert.apply ~value u.ubody }) ex.Sysc_expand.units } in
      Printf.eprintf "[sysc] table-cert: %d bit nests run their certified set bits, %d left as they were\n%!"
        !Sysc_table_cert.rewritten !Sysc_table_cert.left;
      ex end else ex in
  (* optional: a table bit's if/else in R1's presence form (Unit_rewrites.table_presences), before P5
     reserves and P6 schedules it *)
  Unit_rewrites.table_slots := 0;
  let ex = if List.mem "table-slots" opts then
      { ex with Sysc_expand.units = timed "opt table-slots" (fun () -> List.map (fun (u : unit_) ->
          { u with ubody = Unit_rewrites.table_presences u.ubody }) ex.Sysc_expand.units) }
    else ex in
  if List.mem "table-slots" opts then
    Printf.eprintf "[sysc] table-slots: %d loops on a table bit in presence form\n%!" !Unit_rewrites.table_slots;
  (* optional: small literal loops unrolled (after C2, which checked their bodies) *)
  let units = if List.mem "peel-first" opts then
      timed "opt peel-first" (fun () -> List.map (fun u -> { u with ubody = Sysc_opt.peel_first u.ubody })
        ex.Sysc_expand.units)
    else ex.Sysc_expand.units in
  let ex = { ex with Sysc_expand.units } in
  (* optional: a parity too wide for the classical link in steps that fit (Split_parities) *)
  let ex = if not (List.mem "split-parities" opts) then ex else begin
      Split_parities.count := 0;
      let reads = Split_parities.reads machine in
      let units = List.map (fun u -> { u with ubody = Split_parities.apply ~reads u.ubody }) ex.Sysc_expand.units in
      Printf.eprintf "[sysc] split-parities: %d parities in steps of at most %d records\n%!" !Split_parities.count reads;
      { ex with Sysc_expand.units } end in
  let unroll = if List.mem "unroll-small" opts then Some Unit_rewrites.unroll_small
    else if List.mem "empty-ranges" opts then Some Unit_rewrites.settled_loops
    else None in
  let units = match unroll with
    | Some unroll -> timed "opt unroll-small" (fun () ->
        List.map (fun u -> { u with ubody = unroll u.ubody }) ex.Sysc_expand.units)
    | None -> ex.Sysc_expand.units in
  (* optional: loops cut at a presence's breakpoint, under the unit's carried preconditions
     (after unroll-small: a one-trip binder is substituted first, so the presence reads the
     outer index) *)
  Presence_split.presence_splits := 0; Presence_split.presence_split_refused := 0;
  Presence_split.scaled_presences := List.mem "scaled-presences" opts;
  if !Presence_split.scaled_presences && not (List.mem "presence-split" opts) then
    refuse "scaled-presences extends presence-split; name both";
  let units = if List.mem "presence-split" opts then
      timed "opt presence-split" (fun () -> List.map (fun (u : unit_) ->
        let run () = { u with ubody = Presence_split.presence_split u.ubody } in
        match Hashtbl.find_opt Expand_env.unit_requires u.uname with
        | None -> run ()
        | Some r ->
            let ge, ne = Linear_bounds.facts_of_requires r in
            Presence_split.split_pre := Linear_bounds.ge_pairs r;
            Fun.protect ~finally:(fun () -> Presence_split.split_pre := [])
              (fun () -> Linear_bounds.with_facts ~ge ~ne run)) units)
    else units in
  if List.mem "presence-split" opts then
    Printf.eprintf "[sysc] presence-split: %d loops cut, %d cuts not taken (the second proof or the work census disagreed)
%!"
      !Presence_split.presence_splits !Presence_split.presence_split_refused;
  (* optional: a nest whose inner trips call word walks at the distance to the outer index is cut
     so that the distance is the inner index, and a far trip's call of an empty walk is written
     at the walk's first empty index (after presence-split; the walks are units of this list) *)
  let units = if List.mem "distance-loops" opts then
      timed "opt distance-loops" (fun () ->
        let callee name = Option.map (fun (u : unit_) -> (u.uformals, u.ubody))
            (List.find_opt (fun (u : unit_) -> u.uname = name) units) in
        List.map (fun (u : unit_) ->
          let run () =
            let before = !Distance_split.distance_cuts + !Distance_split.depth_cuts in
            let body = Distance_split.distance_loops callee u.ubody in
            if !Distance_split.distance_cuts + !Distance_split.depth_cuts > before then
              Distance_split.distance_units := u.uname :: !Distance_split.distance_units;
            { u with ubody = body } in
          match Hashtbl.find_opt Expand_env.unit_requires u.uname with
          | None -> run ()
          | Some r ->
              let ge, ne = Linear_bounds.facts_of_requires r in
              Presence_split.split_pre := Linear_bounds.ge_pairs r;
              Fun.protect ~finally:(fun () -> Presence_split.split_pre := [])
                (fun () -> Linear_bounds.with_facts ~ge ~ne run)) units)
    else units in
  if List.mem "distance-loops" opts then
    Printf.eprintf "[sysc] distance-loops: %d nests cut, %d loops cut at the depth their walks are empty, %d calls of an empty walk written at its first empty index, %d cuts not taken (a proof or the work census disagreed)
%!"
      !Distance_split.distance_cuts !Distance_split.depth_cuts !Distance_split.distance_empty_calls
      (!Distance_split.distance_refused + !Distance_split.depth_refused);
  (* optional: a loop of one call printed as ranges of its index (after distance-loops, which
     gives a callee the forms the ranges separate).  The points are found at the parameter
     point, in a unit whose formals have one value each over its call sites; they decide the
     cost only (Range_split.cut_ranges prints the same program for any points) *)
  Range_split.range_cuts := 0; Range_split.range_refused := 0;
  let units = if List.mem "call-ranges" opts then
      timed "opt call-ranges" (fun () ->
        let params = match !point with
          | Some p -> p
          | None -> refuse "`call-ranges` chooses its ranges at one parameter point: give the point (--point)" in
        let callee name = Option.map (fun (u : unit_) -> (u.uformals, u.ubody))
            (List.find_opt (fun (u : unit_) -> u.uname = name) units) in
        (* a unit's formals at the point: the program's are the point; a gadget's are known when
           it is called at one place, a statement of its caller's body outside any loop or
           `case`, with arguments that have numbers there *)
        (* a name's number in an environment; a cell `t[k]` of one of the compiler's own tables *)
        let lookup (env : (string * int) list) (x : string) : int = match List.assoc_opt x env with
          | Some v -> v
          | None ->
              (match String.index_opt x '[' with
               | Some i when x.[String.length x - 1] = ']' ->
                   let t = String.sub x 0 i
                   and k = int_of_string (String.sub x (i + 1) (String.length x - i - 2)) in
                   (Hashtbl.find Sys_ast.listing_tables t).(k)
               | _ -> raise Not_found) in
        let rec numbers (u : unit_) (depth : int) : (string * int) list option =
          if u.uprogram then Some params else if depth > 8 then None else begin
            let sites = List.concat_map (fun (c : unit_) ->
              let top = List.filter_map (function Call (g, args) when g = u.uname -> Some args | _ -> None) (items c.ubody) in
              let all = fold_prog (fun n -> function Call (g, _) when g = u.uname -> n + 1 | _ -> n) 0 c.ubody in
              if all = 0 then [] else if all = List.length top then List.map (fun a -> Some (c, a)) top else [ None ]) units in
            match sites with
            | [ Some (c, args) ] when List.length args = List.length u.uformals ->
                (* a formal whose argument has no number there (an address that reads a group)
                   is left without one; a formal hides a parameter of its name *)
                Option.map (fun env ->
                  let known = List.concat (List.map2 (fun f a ->
                    match idx_eval (lookup env) a with v -> [ (f, v) ] | exception _ -> []) u.uformals args) in
                  known @ List.filter (fun (k, _) -> not (List.mem k u.uformals)) params)
                  (numbers c (depth + 1))
            | _ -> None
          end in
        List.map (fun (u : unit_) ->
          let callees = !Distance_split.distance_units in
          if not (List.exists (function For (_, Lit _, _, Call (g, _)) -> List.mem g callees | _ -> false) (items u.ubody))
          then u else match numbers u 0 with
          | None -> u
          | Some env ->
            let lookup = lookup env in
            let points v lo hi body =
              let ps = Range_split.regime_points callee lookup v lo hi body in
              if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
                Printf.eprintf "[ranges] %s, loop %s from %d: %d points%s\n%!" u.uname v lo (List.length ps)
                  (if ps = [] then "" else ": " ^ String.concat "," (List.map string_of_int ps));
              ps in
            { u with ubody = Range_split.call_ranges ~callees points u.ubody }) units)
    else units in
  if List.mem "call-ranges" opts then
    Printf.eprintf "[sysc] call-ranges: %d loops printed as ranges, %d not (an order proof or the work census disagreed)
%!"
      !Range_split.range_cuts !Range_split.range_refused;
  (* P4 and C4 *)
  let vsc = timed "P4 syscalls" (fun () -> List.map (fun (u : unit_) ->
      Sysc_syscall.unit_ ~one_route:(!Expand_checks.route_rounds && (Expand_env.is_round_helper u.uname
                                       || (!Expand_windows.layered_windows && Expand_windows.is_window_unit u.uname)
                                       || Expand_lattice.is_lattice_unit u.uname))
        ?local:(p4_local u) ~limit:(p4_limit u) u) units) in
  timed "C4 syscalls" (fun () -> List.iter (fun u ->
    try Sysc_check.syscalls ?local_rounds:(c4_local u) u
    with Sysc_check.Violation m -> refuse "C4 (system calls) refused: %s" m) vsc);
  (* K4, K5, K6: the passes after C2 keep each unit's operations (Sysc_keep) *)
  let kept = ref 0 in
  let keep stage f =
    try f (); incr kept
    with Canonical_keys.Changed m ->
      if Sys.getenv_opt "SYSC_KEEP_REPORT" = Some "1" then Printf.eprintf "[keep] %s: %s\n%!" stage m
      else refuse "%s refused: %s" stage m in
  timed "K4 syscalls keep" (fun () -> List.iter2 (fun (a : unit_) (b : unit_) ->
    keep "K4 (the system-call pass keeps the operations)" (fun () -> Kept_addresses.k4 a.uname a.ubody b.ubody)) units vsc);
  let d4 = if keep_ir then [ dump_units "P4 syscalls (VSC)" vsc ] else [] in
  (* optional: the covering blocks of each unit and the operations on them, read here, where a group has
     its name and its request; their lifetimes are compared on the schedule, after P6 (Sysc_cover_overlap) *)
  let cover_roles = if not (List.mem "cover-overlap" opts) then None else
      Some (timed "cover-overlap roles" (fun () ->
        try Sysc_cover_overlap.roles vsc
        with Sysc_cover_overlap.Overlap m -> refuse "cover-overlap refused: %s" m)) in
  let n_vsc = List.length vsc in
  (* P2's helper table is not needed past C2 *)
  Hashtbl.reset Expand_env.dispatch_units;
  let bounds = timed "C4 group bounds" (fun () -> List.concat_map Sysc_check.group_bounds vsc) in
  (* SYSC_C4=report: the VM checks register bounds itself; the listing is then not C4-checked *)
  let c4_report = Sys.getenv_opt "SYSC_C4" = Some "report" in
  if bounds <> [] && c4_report then
    Printf.eprintf "[sysc] C4 group bounds, not proved (SYSC_C4=report): %d\n%!" (List.length bounds)
  else if bounds <> [] then refuse "C4 (group bounds) refused: %s" (String.concat "; " bounds);
  (* P5 *)
  let extents = timed "record extents" (fun () -> Sysc_expand.qec_extents f) in
  (* `frame-order`, C4c before allocation: every `.qec` band, every band of a compiler-added unit
     and every `.qec` frame handed to a gadget inside its unit's extent or an invented group *)
  let frame_order = List.mem "frame-order" opts in
  let unit_formals vs name = Option.map (fun (x : unit_) -> x.uformals) (List.find_opt (fun (x : unit_) -> x.uname = name) vs) in
  let c4c_refuse (bad : string list) =
    if bad <> [] then begin
      if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
        List.iter (fun m -> Printf.eprintf "[sysc] C4 record frames, not proved: %s\n%!" m) bad;
      refuse "C4 (record frames, `frame-order`) refused, %d not proved: %s%s" (List.length bad)
        (String.concat "; " (List.filteri (fun i _ -> i < 6) bad)) (if List.length bad > 6 then "; ..." else "")
    end in
  let c4c = if not frame_order then None else Some (timed "C4 record frames" (fun () ->
    let r = Sysc_check.record_frames ~extents ~requires:(Hashtbl.find_opt Expand_env.unit_requires)
        ~decide:(fun e -> Unit_rewrites.decide_presences e) ~round_helper:Expand_env.is_round_helper
        ~base_var:(fun v -> if Expand_env.is_base_var v then Some (Expand_env.group_of_base_var v) else None)
        ~syn_frame:Expand_env.qec_syn_frame ~rec_frame:Expand_env.qec_rec_frame vsc in
    c4c_refuse r.Sysc_check.rf_unproved; r)) in
  (* each unit's invented frames lie above its `.qec` frames' extents (P6's frame facts) *)
  Hashtbl.reset Pipelining.frame_facts;
  List.iter (fun (name, (syn, rc)) ->
    Hashtbl.replace Pipelining.frame_facts name
      [ (Sysc_alloc.frame_is, Expand_env.qec_syn_frame, syn)
      ; (Sysc_alloc.frame_ic, Expand_env.qec_rec_frame, rc) ]) extents;
  let qec_syn, qec_rec = List.assoc "program" extents in
  let al = timed "P5 allocate" (fun () -> Sysc_alloc.file ~maintain ~qec_syn ~qec_rec vsc) in
  (* SYSC_P6_CACHE=dir: per-unit checkpoints.  After P6 schedules a unit (before K6, so a K6
     refusal keeps the schedule) its Sysc_schedule.unit_checkpoint is written; a later compile with
     the same key restores the unit instead of scheduling it again, and K6 checks it again.  A
     unit K5 accepted leaves a marker the same way.  The key is the compiler binary, the input
     digests (`checkpoint_inputs`), the SYSC_ settings that change a compile, this pass's options
     and the unit; SYSC_P6_CACHE_KEY=tag stands in for the binary (a change outside P1-P6, such as a
     checker, under the user's responsibility), and SYSC_P6_CACHE_BINARY=path keys them by another
     binary's digest (a change that keeps every answer, gated byte-identical). *)
  let ck_dir = match Sys.getenv_opt "SYSC_P6_CACHE" with
    | Some d when !checkpoint_inputs <> "" -> (try if not (Sys.file_exists d) then Sys.mkdir d 0o755 with _ -> ()); Some d
    | _ -> None in
  let ck_key = lazy (
    (* SYSC_P6_CACHE_FORCE_KEY=key: the checkpoints written under that key (a checkpoint file's
       name starts with it), under the user's responsibility: a change that keeps every restored
       schedule valid, such as a machine capacity raised (a schedule within the old capacities is
       within the new ones).  K6 checks each restored unit again; the VM checks the listing *)
    match Sys.getenv_opt "SYSC_P6_CACHE_FORCE_KEY" with Some k -> k | None ->
    let binary = match Sys.getenv_opt "SYSC_P6_CACHE_KEY" with
      | Some tag -> "key:" ^ tag
      | None ->
          (* SYSC_P6_CACHE_BINARY=path: the checkpoints of that binary, read by this one (a change
             that keeps every answer, such as a prover speed-up gated byte-identical) *)
          let exe = Option.value ~default:Sys.executable_name (Sys.getenv_opt "SYSC_P6_CACHE_BINARY") in
          (try Digest.to_hex (Digest.file exe) with _ -> "unknown binary") in
    let settings = List.sort compare (List.filter (fun kv ->
        String.length kv > 5 && String.sub kv 0 5 = "SYSC_"
        && not (List.exists (fun p -> String.starts_with ~prefix:p kv)
                  [ "SYSC_P6_CACHE"; "SYSC_PROFILE"; "SYSC_BACKTRACE"; "SYSC_DUMP_"; "SYSC_KEEP_REPORT";
                    "SYSC_LISTING_REPORT_ONLY"; "SYSC_LISTING_CHECKS"; "SYSC_C5="; "SYSC_C4="; "SYSC_P6_ONLY" ]))
        (Array.to_list (Unix.environment ()))) in
    let pass = Digest.to_hex (Digest.string (Marshal.to_string
        (opts, Array.to_list extra, maintain, listing_checks, budgets, machine_inputs, spec_text, machine, routed)
        [ Marshal.Closures ])) in
    Digest.to_hex (Digest.string (String.concat "\000" (binary :: !checkpoint_inputs :: pass :: settings)))) in
  let ck_file name ext = Option.map (fun d ->
      Filename.concat d (Lazy.force ck_key ^ "-" ^ Digest.to_hex (Digest.string name) ^ ext)) ck_dir in
  let ck_restored = ref 0 and ck_written = ref 0 in
  let ck_write name ext v = match ck_file name ext with
    | Some f ->
        (try
           let tmp = f ^ ".tmp" in
           let oc = open_out_bin tmp in
           Marshal.to_channel oc v []; close_out oc;
           (try Sys.remove f with _ -> ()); Sys.rename tmp f; incr ck_written
         with e -> Printf.eprintf "[sysc] checkpoint %s%s not written: %s\n%!" name ext (Printexc.to_string e))
    | None -> () in
  let ck_read name ext = match ck_file name ext with
    | Some f when Sys.file_exists f ->
        (try let ic = open_in_bin f in
           Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () -> Some (Marshal.from_channel ic))
         with _ -> None)
    | _ -> None in
  timed "K5 allocation keeps" (fun () -> List.iter (fun (b : unit_) ->
    match List.find_opt (fun (a : unit_) -> a.uname = b.uname) vsc with
    | Some _ when (ck_read b.uname ".k5" : bool option) = Some true -> incr ck_restored
    | Some a ->
        let accepted = ref false in
        let t0 = Unix.gettimeofday () in
        keep "K5 (the allocator keeps the operations)" (fun () -> Kept_addresses.k5 a b; accepted := true);
        if Sysc_alloc.p5_stats then
          Printf.eprintf "[k5 unit] %s: %.1f s, heap %d MB\n%!" b.uname (Unix.gettimeofday () -. t0)
            ((Gc.quick_stat ()).Gc.heap_words * 8 / 1048576);
        if !accepted then ck_write b.uname ".k5" true
    | None -> refuse "K5 (the allocator keeps the operations) refused: the allocator returned a unit `%s` that it was not given" b.uname) al.Sysc_alloc.aunits);
  (* `frame-order`, C4c after allocation: every callee's invented frames at or above its caller's,
     and above the callee's own `.qec` frame where the caller hosts that in an invented group;
     then the rule is in force for P6, K6, C6 and the listing checks (`Address_separation.frame_apart`) *)
  let c4c_cursors, c4c_hosted = match c4c with
    | None -> (0, 0)
    | Some r ->
        let counts = List.fold_left (fun (n, h) (u : unit_) ->
          let bases = if u.uprogram then (qec_syn, qec_rec)
            else (Var Sysc_alloc.frame_is, Var Sysc_alloc.frame_ic) in
          let k, hk, bad = Sysc_check.frame_cursors ~formals:(unit_formals al.Sysc_alloc.aunits)
              ~extents:r.Sysc_check.rf_extents ~requires:(Hashtbl.find_opt Expand_env.unit_requires)
              ~syn_frame:Expand_env.qec_syn_frame ~rec_frame:Expand_env.qec_rec_frame
              ~inv_syn:Sysc_alloc.frame_is ~inv_rec:Sysc_alloc.frame_ic ~bases
              ~program_hosts:r.Sysc_check.rf_program_hosts u in
          c4c_refuse bad;
          (n + k, h + hk)) (0, 0) al.Sysc_alloc.aunits in
        Address_separation.frame_atoms := [ (Expand_env.qec_rec_frame, Sysc_alloc.frame_ic); (Expand_env.qec_syn_frame, Sysc_alloc.frame_is) ];
        counts in
  (* the window round units' frame facts (Expand_windows.window_unit), each proved at every call as
     placed (after C4c, whose rule can show an invented band above a `.qec` one); then P6 and C6
     read them.  Without them P6 serialized every row touching the window
     band against every check qubit (LP24 window0, 1.09 ms a round).  A port block's order against
     the band is the one every call has (none when the calls disagree: slower, never unsound). *)
  let unit_calls = Hashtbl.create 8 in
  (* each call with the ranges of the loops around it (lo <= v and v + 1 <= hi: inside the body the loop has
     a trip, which `v <= hi - 1` with a truncated subtraction does not say where hi may be 0), as its prover
     context *)
  let rec walk (caller : string) (ranges : (idx * idx) list) (p : prog) = match p with
    | Seq _ -> List.iter (walk caller ranges) (Sysc_ir.items p)
    | For (v, lo, hi, b) -> walk caller ((Var v, lo) :: (hi, fold (Add (Var v, Lit 1))) :: ranges) b
    | Guard (_, b) | GuardNot (_, b) -> walk caller ranges b
    | Cases (_, alts) -> List.iter (fun (_, b) -> walk caller ranges b) alts
    | Call (name, args) when Expand_windows.is_window_unit name ->
        let callee = match List.find_opt (fun (c : unit_) -> c.uname = name) al.Sysc_alloc.aunits with
          | Some c -> c | None -> refuse "a call of the window unit `%s`, which the allocator (P5) did not place" name in
        let bound = try List.combine callee.uformals args with Invalid_argument _ ->
          refuse "the call of `%s` in `%s` has %d arguments for %d formals" name caller (List.length args) (List.length callee.uformals) in
        Hashtbl.replace unit_calls name ((caller, bound, ranges) :: Option.value ~default:[] (Hashtbl.find_opt unit_calls name))
    | _ -> () in
  List.iter (fun (u : unit_) -> walk u.uname [] u.ubody) al.Sysc_alloc.aunits;
  Hashtbl.iter (fun name (wu : Expand_windows.window_unit) ->
    let calls = Option.value ~default:[] (Hashtbl.find_opt unit_calls name) in
    let holds (a, b, k) = List.for_all (fun (caller, bound, ranges) ->
        let arg f = match List.assoc_opt f bound with
          | Some x -> x | None -> refuse "the call of `%s` in `%s` passes no `%s`" name caller f in
        let c0 = Sysc_prove.empty () in
        let ctx = List.fold_left (fun c (x, y) ->
            Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) c0 ranges in
        Sysc_prove.geq ~ctx ~retry:true (arg a) (fold (Add (arg b, k))) || Address_separation.frame_above (arg a) (arg b)) calls in
    (* the frame above the window band, and above a port block *)
    let facts = (Sysc_alloc.frame_anc, "wtop", Lit 0)
                :: (if wu.Expand_windows.wu_port then [ (Sysc_alloc.frame_anc, "dbase", Lit wu.Expand_windows.wu_n) ] else [])
                @ wu.Expand_windows.wu_facts in
    let optional = List.filter holds wu.Expand_windows.wu_optional in
    List.iter (fun ((a, b, k) as fact) -> if not (holds fact) then
        refuse "allocator (P5): a call of `%s` does not establish its fact %s >= %s + %s" name a b (pp k)) facts;
    let order = if not wu.Expand_windows.wu_port then [] else
      let above = [ ("dbase", "wtop", Lit 0) ]
      and below = ("pbase", "dbase", Lit wu.Expand_windows.wu_n)
                  :: (if wu.Expand_windows.wu_bqbase <> None then [ ("bqbase", "dbase", Lit wu.Expand_windows.wu_n) ]
                      else List.init wu.Expand_windows.wu_bridges (fun j -> (Expand_windows.bq_formal j, "dbase", Lit wu.Expand_windows.wu_n))) in
      if List.for_all holds above then above else if List.for_all holds below then below else [] in
    Hashtbl.replace Pipelining.frame_facts name (facts @ optional @ order)) Expand_windows.window_units;
  (* C5: the ancilla allocations of every placed unit never overlap *)
  let c5_in = { c5_helper_width = Code.check_count code
              ; c5_widths = List.map (fun (n, w) -> (n, w.Sysc_alloc.w_anc)) al.Sysc_alloc.unit_widths
              ; c5_framed = List.filter_map (fun (x : unit_) ->
                  if x.uname <> "program" && not (Expand_env.is_local_helper x.uname) && not x.uprogram
                  then Some x.uname else None) al.Sysc_alloc.aunits
              ; c5_requires = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Expand_env.unit_requires []
              ; c5_units = al.Sysc_alloc.aunits } in
  (* SYSC_C5_DUMP=path: what C5 reads, for `sysc_listing_replay` with SYSC_REPLAY_C5 *)
  (match Sys.getenv_opt "SYSC_C5_DUMP" with
   | Some path ->
       let oc = open_out_bin path in
       let tables = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Sys_ast.listing_tables [] in
       Marshal.to_channel oc (c5_in, tables, !Expand_maintenance.explicit_maintenance) [];
       close_out oc
   | None -> ());
  (* `point-checks`: C5's open obligations are decided at the parameter
     point, each unit at its formals over the instances called there (Sysc_box, as C1.2 below) *)
  if List.mem "point-checks" opts then begin
    let pt = match !point with
      | Some p -> p
      | None -> refuse "`point-checks` decides open obligations at one parameter point: give the point (--point)" in
    let b = timed "C5 point boxes" (fun () -> Sysc_box.compute ~params:pt
        ~roots:(if maintain then List.concat_map maintenance_rounds (maintained_codes ()) else []) al.Sysc_alloc.aunits) in
    Allocation_overlap.point_env := (fun n -> Some (Sysc_box.env_of b n));
    Point_instances.environments := Sysc_box.envs_of b;
    (* and L2's open entries, under each instance's environment *)
    Work_demand.l2_point_envs := Some (Sysc_box.envs_of b)
  end;
  let c5 = timed "C5 allocation" (fun () -> Sysc_prove.in_checks (fun () -> c5_run c5_in)) in
  if Sys.getenv_opt "SYSC_KEEP_REPORT" = Some "1" then
    List.iter (fun m -> Printf.eprintf "[c5] %s\n%!" m) (List.rev c5.Allocation_overlap.c5_open);
  let d5 = if keep_ir then [ dump_units "P5 allocate (ASC)" al.Sysc_alloc.aunits ] else [] in
  (* only the widths outlive P6; the placed programs are consumed by it *)
  let unit_widths = al.Sysc_alloc.unit_widths and aunits = al.Sysc_alloc.aunits in
  let vsc = if keep_ir then vsc else [] in
  (* C1.2 (`derive-contracts`): the instance box of every unit a call reaches at the point.  A
     maintenance contract's round is a call of its helper at zero arguments. *)
  let boxes = if not derive then None else Some (timed "C1 instance boxes" (fun () ->
    Sysc_box.compute ~params:(Option.get !point)
      ~roots:(if maintain then List.concat_map maintenance_rounds (maintained_codes ()) else []) aunits)) in
  (* the box of a round helper compiled only for a maintenance contract *)
  let round_envs : (string, Sysc_box.env) Hashtbl.t = Hashtbl.create 4 in
  let contract_env (name : string) : Sysc_box.env = match boxes, Hashtbl.find_opt round_envs name with
    | _, Some e -> e
    | Some b, None -> Sysc_box.env_of b name
    | None, None -> [] in
  (* one environment per called instance, where the instances are kept (Sysc_box) *)
  let contract_envs (name : string) : Sysc_box.env list = match boxes, Hashtbl.find_opt round_envs name with
    | _, Some e -> [ e ]
    | Some b, None -> Sysc_box.envs_of b name
    | None, None -> [ [] ] in
  (* P6 *)
  let batch_limit = match Ancilla_prepare.capacity ~qubits_per_us:machine.Sysc_machine.ancilla_bw
      ~latency_ns:machine.Sysc_machine.reset_ns with
    | Ok n when n >= 1 -> n
    | Ok _ -> refuse "the ancilla bandwidth cannot prepare one qubit per reset"
    | Error m -> refuse "%s" m in
  let ctx = { Service_demand.m = machine; spans = Hashtbl.create 16; formals = Hashtbl.create 16
            ; batch_limit; helper = false; counter = 0 } in
  (* Live-ancilla budgets from the authored contracts and the machine: a round
     helper may hold (contract qubits - block size) ancillas; the program
     (qubits - data width).  Other gadgets are checked by the VM against their
     contracts. *)
  let witness = f.Qec_ast.witness in
  let eval e = match fold (subst_idx (List.map (fun (k, v) -> (k, Lit v)) witness) e) with
    | Lit v -> Some v | _ -> None in
  (* `derive-contracts`: an authored gadget schedules against the machine's own qubits and
     capacities (a compiler helper and the program as always) *)
  let unlimited name =
    derive && name <> "program" && not (Expand_env.is_local_helper name || Expand_env.is_walk name) in
  let contract_qubits name =
    match List.find_opt (fun d -> d.System_contracts.name = name) declarations with
    | Some d -> List.assoc_opt "qubits" d.System_contracts.fields
    | None -> if unlimited name then Some machine.Sysc_machine.qubits else None in
  (* an extent at the instance's own values, else at the parameter point (--point) *)
  let eval_at_point (e : idx) = match eval e with
    | Some v -> Some v
    | None -> (match !point with
        | None -> None
        | Some pt -> (try Some (Gexpr.idx_eval (fun x -> match List.assoc_opt x pt with
                                  | Some v -> v | None -> raise Not_found) (fold e))
                      with _ -> None)) in
  (* refused before anything is scheduled (F50), at the parameter point where the width reads
     the program's parameters *)
  (match eval_at_point data_width, eval_at_point background_measure with
   | Some dw, Some bm when dw + bm > machine.Sysc_machine.qubits ->
       refuse "C6 (machine qubits) refused: the data register (%d qubits) and the measure qubits of its \
               maintained blocks (%d) are %d qubits, above the machine's %d, before any ancilla is requested"
         dw bm (dw + bm) machine.Sysc_machine.qubits
   | _ -> ());
  (* `program-room`: an authored gadget is scheduled within the room the program leaves, the
     machine's qubits less the data register and its blocks' measure qubits.  No call of the gadget
     can hold more private ancillas than that, so a schedule above it would only be refused at its
     call (the loose contracts of a paper machine bound nothing). *)
  let program_room =
    if not (List.mem "program-room" opts) then None else
    match eval_at_point data_width, eval_at_point background_measure with
    | Some dw, Some bm ->
        let cap = match contract_qubits "program" with
          | Some q -> min q machine.Sysc_machine.qubits | None -> machine.Sysc_machine.qubits in
        Some (max 0 (cap - dw - bm))
    | _ -> None in
  let budget (u : unit_) = cap_private u.uname @@
    if Expand_env.is_round_helper u.uname then
      (if derive then derived_room else Option.map (fun q -> q - helper_n u.uname) (contract_qubits u.uname))
    else if u.uprogram then
      (* at the parameter point when the widths read the program's parameters, as the check before
         scheduling: without it a `--point` compile has no live budget, and a schedule above the
         machine's qubits reaches the VM *)
      match eval_at_point data_width, eval_at_point background_measure with
      | Some dw, Some bm ->
          let cap = match contract_qubits "program" with
            | Some q -> min q machine.Sysc_machine.qubits | None -> machine.Sysc_machine.qubits in
          if cap - dw - bm < 0 then
            refuse "C6 (program qubits) refused: the data register (%d qubits) and the measure qubits of its maintained blocks (%d) are above the program's qubit limit %d"
              dw bm cap;
          Some (cap - dw - bm)
      | _ -> None
    else
      (* An authored gadget: its private ancillas may not exceed its contract's qubits (the
         VM checks borrowed plus private against the same number). *)
      let b = match contract_qubits u.uname, program_room with
        | Some q, Some r -> Some (min q r)
        | q, None -> q
        | None, r -> r in
      Service_load.share_budget u.uname b in
  Derived_contract.c6_checked := 0;
  set_schedule_flags ();

  Hashtbl.reset Footprints.footprints;
  Hashtbl.reset Footprints.live_peaks; Hashtbl.reset Footprints.peak_exact;
  Hashtbl.reset Footprints.contract_services;
  Hashtbl.reset Derived_contract.printed_services;
  Hashtbl.reset Derived_contract.printed_fallbacks;
  Hashtbl.reset Derived_contract.printed_windows;
  Hashtbl.reset Footprints.printed_patch_peaks;
  Hashtbl.reset Footprints.contract_footprints;
  Derived_contract.box_env := [];
  List.iter (fun (u : unit_) ->
    if not u.uprogram && unlimited u.uname then
      Hashtbl.replace Footprints.contract_services u.uname
        (Array.init Sysc_machine.n_services (fun i ->
           if i < 6 then (Sysc_machine.capacity machine).(i)
           else match machine.Sysc_machine.routes with Some x -> x | None -> 0))) aunits;
  List.iter (fun (d : System_contracts.declaration) ->
    let get k = List.assoc_opt k d.System_contracts.fields in
    match get "gates", get "factories", get "decoders", get "classical_data_bandwidth",
          get "qubit_routing_bandwidth", get "ancilla_bandwidth" with
    | Some g, Some f, Some dc, Some c, Some r, Some a ->
        Hashtbl.replace Footprints.contract_services d.System_contracts.name
          [| g; f; dc; c; r; a; (match machine.Sysc_machine.routes with Some x -> x | None -> 0) |]
    | _ -> ()) declarations;
  (* An emitted gadget whose authored profile exceeds the machine can never be called:
     the VM reserves the whole profile for every call. *)
  let cap = Sysc_machine.capacity machine in
  List.iter (fun (u : unit_) ->
    match Hashtbl.find_opt Footprints.contract_services u.uname with
    | Some d when not u.uprogram ->
        for i = 0 to 5 do
          if d.(i) > cap.(i) then
            refuse "the contract of `%s` reserves %d %s, above the machine's %d: no call of it can be admitted"
              u.uname d.(i) Sysc_machine.service_names.(i) cap.(i)
        done
    | _ -> ()) aunits;
  (* What P7 needs of a derived helper's body (its footprint), taken before the body
     is dropped: after P6 a unit is kept without its body, so the placed program of a
     large helper is not held alongside its listing. *)
  let helper_port : (string, bool) Hashtbl.t = Hashtbl.create 8 in
  let helper_reads : (string, band list) Hashtbl.t = Hashtbl.create 8 in
  let units = Array.of_list aunits in
  (* the allocated units are kept only for a dump or the mutation controls *)
  let keep_asc = keep_ir || not listing_checks || Sys.getenv_opt "SYSC_DUMP_LISTING" <> None in
  let asc_kept = ref [] in
  (* K6 below checks C6's dependences too, with the operations' durations on this machine *)
  Scope_order.c6_durations := Some (Scope_order.durations_of machine);
  (* SYSC_P6_ONLY=unit (development): P6 of that unit and its callees only, then exit; a
     profile harness for one unit without the hours of the others *)
  let p6_only = match Sys.getenv_opt "SYSC_P6_ONLY" with
    | None -> None
    | Some target ->
        let by_name = Hashtbl.create 64 in
        Array.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
        let need = Hashtbl.create 16 in
        let rec calls (p : prog) = match p with
          | Call (n, _) -> visit n
          | Seq (a, b) -> calls a; calls b
          | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> calls b
          | Cases (_, arms) -> List.iter (fun (_, b) -> calls b) arms
          | _ -> ()
        and visit n =
          if not (Hashtbl.mem need n) then begin
            Hashtbl.replace need n ();
            match Hashtbl.find_opt by_name n with Some u -> calls u.ubody | None -> ()
          end in
        visit target; Some (target, need) in
  (* A round helper compiled alone with the passes an emitted one gets (C2, the optional loop
     passes, P4, C4, P5, P6), on the given scheduling context; its span. *)
  let helper_last : (unit_ * Sys_ast.prog) option ref = ref None in
  (* A helper is compiled alone twice in a pass: for `reserve-maintenance` before the scheduler and
     for its maintenance contract after it.  C2 reads the code and the helper; C4 the helper after
     P4 and whether its rounds are local (`c4_local`: this pass's options and routed helpers): each
     is asked once per helper of the pass (`checked_once`; Gidney2025's yoked inner round: 20 s and
     3.5 s a time).  The tables are this pass's own: a second pass, with other routed helpers,
     starts with none.  P4, P5 and P6 run every time: the last two read the context and the
     reserve, which differ between the two. *)
  let alone_c2 : (string * string, unit_ * int) Hashtbl.t = Hashtbl.create 4 in
  let alone_c4 : (string * string, unit_ * unit) Hashtbl.t = Hashtbl.create 4 in
  let helper_alone hctx name =
    let u = Round_helpers.round_helper_named code name in
    let checks = checked_once alone_c2 u (fun u ->
        try Round_templates.check_helper code u
        with Fragment_simulation.Mismatch m -> refuse "C2 (templates) refused: %s" m) in
    let u = if List.mem "peel-first" opts then { u with ubody = Sysc_opt.peel_first u.ubody } else u in
    let u = if List.mem "unroll-small" opts then { u with ubody = Unit_rewrites.unroll_small u.ubody } else u in
    let u = Sysc_syscall.unit_ ~one_route:!Expand_checks.route_rounds ?local:(p4_local u) ~limit:(p4_limit u) u in
    checked_once alone_c4 ~arg:(match c4_local u with Some _ -> "local rounds" | None -> "") u (fun u ->
      (try Sysc_check.syscalls ?local_rounds:(c4_local u) u with Sysc_check.Violation m -> refuse "C4 (system calls) refused: %s" m);
      (match Sysc_check.group_bounds u with
       | [] -> ()
       | b when Sys.getenv_opt "SYSC_C4" = Some "report" ->
           Printf.eprintf "[sysc] C4 group bounds, not proved (SYSC_C4=report): %d\n%!" (List.length b)
       | b -> refuse "C4 (group bounds) refused: %s" (String.concat "; " b)));
    (* P5 resets its table of self-recursive units; the program's are kept *)
    let saved = Hashtbl.copy Sysc_alloc.recursions in
    let placed = Fun.protect ~finally:(fun () ->
        Hashtbl.reset Sysc_alloc.recursions;
        Hashtbl.iter (Hashtbl.replace Sysc_alloc.recursions) saved)
      (fun () -> Sysc_alloc.file ~maintain ~qec_syn:(Lit 0) ~qec_rec:(Lit 0) [ u ]) in
    let u = List.hd placed.Sysc_alloc.aunits in
    let body, span = Sysc_schedule.unit_ hctx ~budget:(budget u) u in
    helper_last := Some (u, body);
    (checks, span) in
  (* `reserve-maintenance`: the load of one maintained block, from its round helper compiled
     alone on a context of its own, and the data register's at the parameter point *)
  Service_load.patch_maintenance := None;
  Service_load.background_reserve := None;
  (* admission control: a maintained patch's live count includes its measure qubits (Sysc_schedule) *)
  Service_demand.patch_measure := if maintain then Some (code.Code.n, Code.check_count code) else None;
  if List.mem "reserve-maintenance" opts && maintain then begin
    (* One maintained block of code [c]: the sum of its round helpers' loads (one helper, or one
       per phase: the VM charges a block every contract of its code), each from the helper
       compiled alone on a context of its own. *)
    let block_load (c : Code.block) : int array =
      List.fold_left (fun acc name ->
        let hctx = { Service_demand.m = machine; spans = Hashtbl.create 16; formals = Hashtbl.create 16
                   ; batch_limit; helper = false; counter = 0 } in
        set_schedule_flags ();
        let _, span = Gexpr.with_physical_fold_cache (fun () -> helper_alone hctx name) in
        let round = match fold span with Lit v -> v | e -> refuse "maintenance round `%s` is not a literal" (pp e) in
        let peaks = match Hashtbl.find_opt Service_load.last_peaks name with
          | Some p -> p | None -> Sysc_machine.zero_services () in
        let per = List.length (Expand_env.helper_checks code name) in
        (* the contract P3 prints: gates, decoders, classical and ancilla rates *)
        let load = Service_demand.maintenance_services machine ~checks:per ~round peaks in
        Printf.eprintf "[sysc] reserve-maintenance: `%s` %d checks, round %d ns, peaks %s, load %s\n%!" name per round
          (String.concat "," (Array.to_list (Array.map string_of_int peaks)))
          (String.concat "," (Array.to_list (Array.map string_of_int load)));
        Array.mapi (fun i x -> Gexpr.checked_add x load.(i)) acc)
        (Sysc_machine.zero_services ()) (maintenance_rounds c) in
    let at_point what (e : idx) : int = match fold e, !point with
      | Lit v, _ -> v                                  (* a literal count needs no point *)
      | _, None -> refuse "`reserve-maintenance` needs the parameter point (--point): the data register's \
                        maintenance load is its block count times one block's"
      | _, Some pt ->
          (match (try Some (Gexpr.idx_eval (fun x -> match List.assoc_opt x pt with
                              | Some v -> v | None -> raise Not_found) (fold e))
                  with _ -> None) with
           | Some b -> b
           | None -> refuse "`reserve-maintenance`: %s %s does not evaluate at the given point" what (pp (fold e))) in
    (* every maintained code with its data blocks at the point: the file's one code, or each
       data family's (a code without a data family, the encoded ancillas', has none) *)
    let loads = List.map (fun (c : Code.block) ->
      let blocks = match families with
        | None -> at_point "the data register" adm.Sysc_admit.data_blocks
        | Some fs -> List.fold_left (fun acc (fm : Qec_families.family) ->
            if fm.Qec_families.code.Code.name = c.Code.name
            then acc + at_point ("the family " ^ fm.Qec_families.name) fm.Qec_families.count else acc)
            0 (Qec_families.data fs) in
      (c, block_load c, blocks)) (maintained_codes ()) in
    (* a `patch` request is a block of the file's code *)
    (match List.find_opt (fun ((c : Code.block), _, _) -> c.Code.name = code.Code.name) loads with
     | Some (_, load, _) -> Service_load.patch_maintenance := Some (code.Code.n, load)
     | None -> ());
    let reserve = List.fold_left (fun acc (_, load, blocks) ->
        Array.mapi (fun i x -> Gexpr.checked_add x (Gexpr.checked_mul load.(i) blocks)) acc)
        (Sysc_machine.zero_services ()) loads in
    Array.iteri (fun i c ->
      if c <> max_int && reserve.(i) > c then
        refuse "`reserve-maintenance`: the background maintenance of the data blocks needs %d of %s, above \
                the machine's %d (%s)" reserve.(i) Sysc_machine.service_names.(i) c
          (String.concat "; " (List.map (fun ((cd : Code.block), load, blocks) ->
             Printf.sprintf "`%s`: %d blocks of %d" cd.Code.name blocks load.(i)) loads)))
      (Sysc_machine.capacity machine);
    Service_load.background_reserve := Some reserve;
    let show (v : int array) = String.concat " " (List.filter_map (fun i -> if v.(i) = 0 then None else
        Some (Printf.sprintf "%s=%d" Sysc_machine.service_names.(i) v.(i))) [ 0; 2; 3; 4; 5 ]) in
    List.iter (fun ((c : Code.block), load, blocks) ->
      Printf.eprintf "[sysc] reserve-maintenance: `%s` one block %s; %d data blocks\n%!" c.Code.name (show load) blocks) loads;
    Printf.eprintf "[sysc] reserve-maintenance: reserved (%s)\n%!" (show reserve)
  end;
  (* `factory-supply`: the factories' load comes off every service *)
  (let load, _, _ = supply_load machine in
   if !Sysc_machine.factory_supply && Array.exists (( <> ) 0) load then
     Service_load.background_reserve := Some (match !Service_load.background_reserve with
       | Some r -> Array.mapi (fun i x -> x + load.(i)) r
       | None -> load));
  (* Admission control's planning margin (Service_load.headroom): `<service>-headroom=K`
     (`decoder-headroom`, `classical-headroom`, `gate-headroom`, `routing-headroom`,
     `ancilla-headroom`) and [extra], the excess C6 found on an earlier plan of this compile
     (`compile` plans again with it).  P6 plans with the margin held back; C6 and the listing keep
     the machine, which the VM judges.  P6's count of a service can fall short of the VM's and C6's:
     a live `patch` is charged its blocks' maintenance from its request to its release, which P6
     places only in a pipelined loop's trips (Gidney2025 at 1,240 decoders: one `Surface` patch's 3
     decoders above the machine). *)
  let margin = Array.copy extra in
  List.iter (fun o -> match headroom_of o with
    | None -> ()
    | Some (i, k) -> margin.(i) <- Gexpr.checked_add margin.(i) k) opts;
  Array.iteri (fun i k ->
    if k > 0 then begin
      let reserve = match !Service_load.background_reserve with Some r -> r.(i) | None -> 0 in
      let c = (Sysc_machine.capacity machine).(i) in
      if c <> max_int && reserve + k >= c then
        refuse "admission control: with %d of %s held for maintenance and %d held back, the machine's %d leave none to plan with"
          reserve Sysc_machine.service_names.(i) k c;
      Printf.eprintf "[sysc] admission control: %d of %s held back, %s planned for the program\n%!" k
        Sysc_machine.service_names.(i) (if c = max_int then "all" else string_of_int (c - reserve - k))
    end) margin;
  Service_load.headroom := margin;
  (* SYSC_MACHINE_CHECK=1: the machine's admission of what no schedule can avoid, before P6.
     The storage of the data register and its maintained blocks' measure qubits, and the steady
     background maintenance (under `reserve-maintenance`), have been checked above; a machine
     below either was refused there.  Their figures are printed as one JSON line and the compile
     stops: a sweep learns in a minute whether a setting can be compiled at all. *)
  if Sys.getenv_opt "SYSC_MACHINE_CHECK" = Some "1" then begin
    let num = function Some v -> string_of_int v | None -> "null" in
    let services (v : int array) = String.concat "," (List.filter_map (fun i ->
        if v.(i) = max_int then None
        else Some (Printf.sprintf "\"%s\":%d" Sysc_machine.service_names.(i) v.(i)))
        (List.init (Array.length v) Fun.id)) in
    Printf.printf "{\"machine_check\":\"admitted\",\"machine_qubits\":%d,\"data_qubits\":%s,\
                   \"maintained_measure_qubits\":%s,\"maintenance_reserve\":%s,\"machine_capacity\":{%s}}\n%!"
      machine.Sysc_machine.qubits (num (eval_at_point data_width)) (num (eval_at_point background_measure))
      (match !Service_load.background_reserve with
       | Some r -> "{" ^ services r ^ "}" | None -> "null")
      (services (Sysc_machine.capacity machine));
    exit 0
  end;
  (* `share-roots=G1+G2..` (with `unit-share=N`): the named units and every unit they reach *)
  (match List.find_map (fun o ->
       let pre = "share-roots=" in
       if String.length o > String.length pre && String.sub o 0 (String.length pre) = pre then
         Some (String.split_on_char '+' (String.sub o (String.length pre) (String.length o - String.length pre)))
       else None) opts with
   | None -> Service_load.share_units := None
   | Some roots ->
       let t = Hashtbl.create 64 in
       let body = Hashtbl.create 64 in
       Array.iter (fun u -> Hashtbl.replace body u.uname u.ubody) units;
       let rec visit g =
         if not (Hashtbl.mem t g) then begin
           Hashtbl.replace t g ();
           match Hashtbl.find_opt body g with
           | Some b -> ignore (fold_prog (fun () -> function Call (h, _) -> visit h | _ -> ()) () b)
           | None -> ()
         end in
       List.iter visit roots;
       Printf.eprintf "[sysc] unit-share applies to %d units reached from %s\n%!" (Hashtbl.length t) (String.concat "+" roots);
       Service_load.share_units := Some t);
  let scheduled = timed "P6 schedule" (fun () ->
    Array.to_list (Array.mapi (fun i u ->
     match p6_only with
     | Some (_, need) when not (Hashtbl.mem need u.uname) -> ({ u with ubody = Skip }, (Sys_ast.Skip, Lit 0))
     | _ ->
     units.(i) <- { u with ubody = Skip };
     if keep_asc then asc_kept := u :: !asc_kept;
     if Expand_env.is_derived_helper u.uname then begin
       let ops = ops_of u.ubody in
       Hashtbl.replace helper_port u.uname (List.exists (function
         | QP e -> List.mem "dbase" (expr_vars e) | _ -> false) (List.concat_map op_qubits ops));
       Hashtbl.replace helper_reads u.uname (List.sort_uniq compare (List.concat_map op_reads ops))
     end;
     ({ u with ubody = Skip }, Sysc_ir.timed_hook ("P6 " ^ u.uname)
      (fun () ->
        (* Caches of expression analyses grow with every expression a unit builds;
           they are dropped between units (each unit folds under its own physical
           cache).  Sysc_lin's atom table is not a cache: it is kept. *)
        Hashtbl.reset Sysc_syscall.key_memo;
        Hashtbl.reset Sysc_ir.vars_memo; Sysc_ir.vars_added := 0;
        Exact_forms.PhysMemo.reset Exact_forms.exact_memo;
        Exact_forms.PhysMemo.reset Polynomial_forms.poly_memo;
        Exact_forms.PhysMemo.reset Polynomial_forms.simp_memo;
        Gexpr.with_physical_fold_cache (fun () ->
          if derive then Derived_contract.box_env := contract_env u.uname;
          (* a unit's checkpoint is its `.p6` record and the listing tables scheduling it
             registered (`.tables`); a `.p6` without them derives its step tables again *)
          let tables_back (c : Sysc_schedule.unit_checkpoint) =
            match (ck_read u.uname ".tables" : (string * int array) list option) with
            | Some ts -> List.iter (fun (n, e) -> Sys_ast.register_table n e) ts; true
            | None -> Sysc_schedule.rederive_step_tables ctx u c.Sysc_schedule.ck_body in
          let r = match (ck_read u.uname ".p6" : Sysc_schedule.unit_checkpoint option) with
            | Some c when c.Sysc_schedule.ck_name = u.uname && tables_back c ->
                incr ck_restored;
                Printf.eprintf "[sysc] scheduler (P6): %s restored from its checkpoint\n%!" u.uname;
                Sysc_schedule.restore_checkpoint ctx u c
            | _ ->
                let known = Hashtbl.copy Sys_ast.listing_tables in
                let r = Sysc_schedule.unit_ ctx ~budget:(budget u) u in
                ck_write u.uname ".p6" (Sysc_schedule.checkpoint_of ctx u.uname r);
                ck_write u.uname ".tables" (Hashtbl.fold (fun n e acc ->
                    if Hashtbl.mem known n then acc else (n, e) :: acc) Sys_ast.listing_tables []);
                r in
          keep "K6 (the scheduler keeps the operations)" (fun () ->
            Kept_schedule.k6 ~recursive:(Hashtbl.mem Sysc_alloc.recursions) u.uname u.ubody (fst r));
          (match p6_only with
           | Some (target, _) when target = u.uname ->
               Printf.eprintf "[sysc] SYSC_P6_ONLY: %s scheduled, span %s; stopping
%!" target (pp (fold (snd r)));
               (* SYSC_P6_ONLY_OUT=FILE: the unit's scheduled body, as the listing would print it *)
               (match Sys.getenv_opt "SYSC_P6_ONLY_OUT" with
                | Some path ->
                    let oc = open_out_bin path in
                    List.iter (fun l -> output_string oc l; output_char oc '
') (Sys_lines.prog_lines 1 (fst r));
                    close_out oc
                | None -> ());
               exit 0
           | _ -> ());
          r)))) units)) in
  if ck_dir <> None then
    Printf.eprintf "[sysc] checkpoints (SYSC_P6_CACHE): %d restored, %d written\n%!" !ck_restored !ck_written;
  (* C6: a literal span within the authored literal runtime.  The scheduler does not search
     for a schedule under that bound; an overrun is refused here, not left to the VM. *)
  List.iter (fun ((u : unit_), (_, sp)) ->
    let name = if u.uprogram then "program" else u.uname in
    match List.find_opt (fun d -> d.System_contracts.name = name) declarations, fold sp with
    | Some d, Lit v ->
        (match List.assoc_opt "runtime" d.System_contracts.fields with
         | Some r when v > r ->
             refuse "the schedule of `%s` spans %d ns, above its authored runtime %d ns" name v r
         | _ -> ())
    | _ -> ()) scheduled;
  (* C6, idle cadence (multi-code explicit maintenance).  P2 counted the idle rounds of every
     extraction from the span its slot loops would take, run one after another
     (Expand_maintenance.cadence_certs).  Here the scheduled loops are read back: from the first
     one's start to the last one's end is at most that span, so the idle rounds cover the
     extraction as scheduled.  A loop that is not found, or a time that is not compared,
     refuses: the count is never left below what the wall time requires. *)
  let cadence_checked = ref 0 in
  List.iter (fun (c : Expand_maintenance.cadence_cert) ->
    let what = Printf.sprintf "C6 (idle cadence) refused: in `%s`" c.Expand_maintenance.cc_unit in
    let body = match List.find_opt (fun ((u : unit_), _) ->
        (if u.uprogram then "program" else u.uname) = c.Expand_maintenance.cc_unit) scheduled with
      | Some (_, (b, _)) -> b
      | None -> refuse "%s: the unit was not scheduled" what in
    let span_of name = match List.find_opt (fun ((u : unit_), _) -> u.uname = name && not u.uprogram) scheduled with
      | Some (_, (_, sp)) -> sp
      | None -> refuse "%s: an extraction loop calls `%s`, which was not scheduled" what name in
    (* the starts and ends of a scheduled body, in its first trip's times *)
    let rec extent (p : Sys_ast.prog) : idx list * idx list = match p with
      | Sys_ast.Skip -> ([], [])
      | Sys_ast.Seq (a, b) -> let s, e = extent a and s', e' = extent b in (s @ s', e @ e')
      | Sys_ast.Call (n, _, at) -> ([ at ], [ fold (Add (at, span_of n)) ])
      | Sys_ast.ForRange (v, lo, hi, per, b) ->
          if Sys_ast.declared_step v per then refuse "%s: an extraction loop has a declared step" what;
          let s, e = extent b in
          (s, List.map (fun x -> fold (Add (x, Mul (Sub (Sub (hi, lo), Lit 1), per)))) e)
      | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> extent b
      | Sys_ast.Op _ | Sys_ast.Case _ -> refuse "%s: an extraction loop holds more than calls of round helpers" what in
    (* each slot loop with its presence: the trip count of the 0/1-trip loop around it
       (Expand_operands.when_present), 1 when there is none *)
    let found = ref [] in
    let rec find (present : idx) (p : Sys_ast.prog) = match p with
      | Sys_ast.Skip | Sys_ast.Op _ | Sys_ast.Call _ -> ()
      | Sys_ast.Seq (a, b) -> find present a; find present b
      | Sys_ast.ForRange (v, lo, hi, _, b) ->
          if List.mem v c.Expand_maintenance.cc_loops then found := (v, (extent p, present)) :: !found
          else if Expand_env.has_prefix "rv_case" v && fold lo = Lit 0 then find (fold (Mul (present, hi))) b
          else find present b
      | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> find present b
      | Sys_ast.Case (_, arms) -> List.iter (fun (_, b) -> find present b) arms in
    find (Lit 1) body;
    List.iter (fun v -> if not (List.mem_assoc v !found) then
      refuse "%s: the extraction loop over `%s` is not in the schedule, so its span is not compared with \
              the wall time its idle maintenance covers" what v) c.Expand_maintenance.cc_loops;
    let starts = List.concat_map (fun (_, ((s, _), _)) -> s) !found
    and ends = List.concat_map (fun (_, ((_, e), present)) -> List.map (fun x -> (x, present)) e) !found in
    List.iter (fun s -> List.iter (fun (e, present) ->
      let within e = match fold (Add (s, c.Expand_maintenance.cc_wall)), fold e with
        | Lit a, Lit b -> a >= b
        | a, b -> Sysc_prove.geq a b in
      (* an absent slot (presence 0) ends nothing *)
      let ok = within e || (present <> Lit 1 && within (Add (s, Mul (present, Sub (e, s))))) in
      if not ok then
        refuse "%s: the extraction is scheduled from %s ns to %s ns, more than the %s ns its idle \
                maintenance covers" what (pp s) (pp e) (pp c.Expand_maintenance.cc_wall)) ends) starts;
    incr cadence_checked) !Expand_maintenance.cadence_certs;
  (* optional: no two covering blocks that may face one qubit are alive at once in the schedule
     (Sysc_cover_overlap; after P6, whose printed starts it reads; it changes no unit) *)
  (match cover_roles with
   | None -> ()
   | Some roles ->
       timed "cover-overlap" (fun () ->
         try Sysc_cover_overlap.check ~measure_ns:machine.Sysc_machine.measure_ns
               ~decode_fit:(Service_demand.decode_fit machine) roles
               (List.map (fun ((u : unit_), (body, _)) -> (u.uname, u.uformals, body)) scheduled)
         with Sysc_cover_overlap.Overlap m -> refuse "cover-overlap refused: %s" m);
       Printf.eprintf "[sysc] cover-overlap: %d covers in %d units, no two that may face one qubit alive at once; %d pairs alive together face different qubits\n%!"
         !Sysc_cover_overlap.covers !Sysc_cover_overlap.units_with_covers !Sysc_cover_overlap.together);
  (* P7 *)
  let n = code.Code.n and per = Code.check_count code in
  let widths name = List.assoc name unit_widths in
  let qec_gadget name = List.find (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) f.Qec_ast.gadgets in
  let data_width_of (g : Qec_ast.gadget) =
    match families with
    | None ->
        List.fold_left (fun acc -> function
          | Qec_ast.FFam (_, count, fam) when fam = adm.Sysc_admit.data_family -> fold (Mul (count, Lit n))
          | _ -> acc) (Var "rv_datawidth") g.Qec_ast.gformals
    | Some fs ->
        (* every data family the gadget keeps (all of them: Qec_families), each at its code's size *)
        (match List.filter_map (function
           | Qec_ast.FFam (_, count, fam) when fam <> "LogicalAncilla" ->
               Some (count, (Qec_families.code fs fam).Code.n)
           | _ -> None) g.Qec_ast.gformals with
         | [] -> Var "rv_datawidth"
         | parts -> List.fold_left (fun sum (count, k) -> fold (Add (sum, Mul (count, Lit k)))) (Lit 0) parts) in
  (* the checks one round of a round helper measures: every check, or its phase's *)
  let helper_per name = List.length (Expand_env.helper_checks code name) in
  (* a contact round's cat qubits (`contact-rounds`), ancilla[kbase, kbase + k) *)
  let contacts_of name = match Hashtbl.find_opt Expand_env.contact_variants name with
    | Some (_, cs) -> List.length cs | None -> 0 in
  let with_contacts name (anc : idx) = match contacts_of name with
    | 0 -> anc
    | k -> Add (anc, Add (Var "kbase", Lit k)) in
  let totals (u : unit_) : Sys_ast.totals =
    match Expand_env.round_helper_kind u.uname with
    | Some (false, _) ->
      let per = helper_per u.uname and n = helper_n u.uname in
      { Sys_ast.t_data = Add (Var "dbase", Lit n); t_anc = with_contacts u.uname (Add (Var "abase", Lit per))
      ; t_c = Lit 0; t_syn = Add (Var "cbase", Lit per) }
    | Some (true, _) ->
      let per = helper_per u.uname and n = helper_n u.uname in
      { Sys_ast.t_data = Lit 0; t_anc = with_contacts u.uname (Add (Add (Var "dbase", Lit n), Add (Var "abase", Lit per)))
      ; t_c = Lit 0; t_syn = Add (Var "cbase", Lit per) }
    | None ->
    if Expand_env.is_walk u.uname then begin
      let w = widths u.uname in
      (* its items address the program's data register through the wires *)
      { Sys_ast.t_data = data_width
      ; t_anc = fold (Add (Var Sysc_alloc.frame_anc, w.Sysc_alloc.w_anc))
      ; t_c = fold (Add (Var Sysc_alloc.frame_ic, w.Sysc_alloc.w_ic))
      ; t_syn = fold (Add (Var Sysc_alloc.frame_is, w.Sysc_alloc.w_is)) }
    end
    else if Expand_windows.is_window_unit u.uname then begin
      (* a surgery window's round unit (Expand_windows.window_unit): its check qubits in its frame, its
         window-band qubits below `wtop`, a data block of the program's register or an encoded
         ancilla block at `dbase`, outcomes at `cbase`; the absolute ancilla ends are summed (a bound) *)
      let w = widths u.uname in
      let wu = Hashtbl.find Expand_windows.window_units u.uname in
      let port = if wu.Expand_windows.wu_port then Add (Var "dbase", Lit wu.Expand_windows.wu_n) else Lit 0 in
      (* an extractor's round unit also names records through its formals (Expand_windows.extractor_unit_records) *)
      let named = List.fold_left (fun acc (f, k) -> Add (acc, Add (Var f, Lit k))) (Lit 0)
          (Option.value ~default:[] (Hashtbl.find_opt Expand_windows.extractor_unit_records u.uname)) in
      { Sys_ast.t_data = data_width
      ; t_anc = fold (Add (Add (Var Sysc_alloc.frame_anc, w.Sysc_alloc.w_anc), Add (Var "wtop", port)))
      ; t_c = fold (Add (Add (Var Sysc_alloc.frame_ic, w.Sysc_alloc.w_ic), named))
      ; t_syn = fold (Add ((match wu.Expand_windows.wu_bands with
                            | [] -> Add (Var "cbase", Lit wu.Expand_windows.wu_rows)
                            (* a lattice unit's bands, summed (a bound) *)
                            | bands -> List.fold_left (fun acc (f, k) -> Add (acc, Add (Var f, Lit k))) (Lit 0) bands),
                           Add (Var Sysc_alloc.frame_is, w.Sysc_alloc.w_is))) }
    end
    else if Expand_env.is_derived_helper u.uname then begin
      (* absolute operands: the block at dbase, the check qubit cq, the read bands *)
      let port = Option.value ~default:false (Hashtbl.find_opt helper_port u.uname) in
      let block = Add (Var "dbase", Lit (helper_n u.uname)) in
      let cq = if List.mem "cq" u.uformals then Add (Var "cq", Lit 1) else Lit 0 in
      (* a fan helper's workspace [cw, cw + M) *)
      let cw = match Hashtbl.find_opt Expand_ladders.fan_widths u.uname with
        | Some w -> Add (Var "cw", Lit w) | None -> Lit 0 in
      let reads = Option.value ~default:[] (Hashtbl.find_opt helper_reads u.uname) in
      let ends k = List.fold_left (fun acc -> function
        | BA (k', b, len) when k' = k -> fold (Add (acc, Add (b, len))) | _ -> acc) (Lit 0) reads in
      { Sys_ast.t_data = (if port then Lit 0 else block)
      ; t_anc = fold (Add (Add ((if port then block else Lit 0), cq), cw))
      ; t_c = ends Rec; t_syn = ends Syn }
    end
    else
      let w = widths u.uname in
      if u.uprogram then
        { Sys_ast.t_data = data_width; t_anc = w.Sysc_alloc.w_anc
        ; t_c = fold (Add (qec_rec, w.Sysc_alloc.w_ic)); t_syn = fold (Add (qec_syn, w.Sysc_alloc.w_is)) }
      else
        let g = qec_gadget u.uname in
        let esyn, erec = List.assoc u.uname extents in
        let frame f = if List.mem f u.uformals then Var f else Lit 0 in
        { Sys_ast.t_data = data_width_of g
        ; t_anc = fold (Add (Var Sysc_alloc.frame_anc, w.Sysc_alloc.w_anc))
        ; t_c = fold (Add (Add (frame Expand_env.qec_rec_frame, erec), Add (Var Sysc_alloc.frame_ic, w.Sysc_alloc.w_ic)))
        ; t_syn = fold (Add (Add (frame Expand_env.qec_syn_frame, esyn), Add (Var Sysc_alloc.frame_is, w.Sysc_alloc.w_is))) } in
  let gadgets = List.filter_map (fun (u, (body, span)) ->
    if u.uprogram then None
    else if Hashtbl.mem Sysc_alloc.recursions u.uname then
      (* the span is the caller's argument (Loop_windows.call_args) *)
      Some { Sys_ast.gname = u.uname; gformals = u.uformals @ [ Loop_windows.span_formal ]
           ; gspan = Var Loop_windows.span_formal; gbody = body; gtotals = totals u }
    else Some { Sys_ast.gname = u.uname; gformals = u.uformals; gspan = span; gbody = body; gtotals = totals u })
    scheduled in
  let prog_u, (prog_body, _) = List.find (fun (u, _) -> u.uprogram) scheduled in
  (* Exactly the contracts of the emitted units: each emitted gadget and the
     program must have one; a contract for a unit that is not emitted is dropped. *)
  let derived_contract name =
    (* A representative helper is introduced by the compiler, so its contract is too:
       its own span, the machine's services, and the qubits it may borrow (a block and cq). *)
    let table_max (e : Gexpr.idx) =
      (* every table read at its largest entry: an upper bound of a monotone span *)
      let rec go e = match e with
        | Arr (t, _) | TableMax (t, _) when Hashtbl.mem Sys_ast.listing_tables t ->
            Lit (Array.fold_left max 0 (Hashtbl.find Sys_ast.listing_tables t))
        | Add (a, b) -> Add (go a, go b) | Mul (a, b) -> Mul (go a, go b)
        | Div (a, b) -> Div (go a, b)
        | Sum (_, bound, body) -> Mul (go bound, go body)
        | e -> e in
      fold (go e) in
    let span = match List.find_opt (fun (u, _) -> u.uname = name) scheduled with
      | Some (_, (_, sp)) -> (match table_max (fold sp) with Lit v -> v
          | e -> refuse "representative helper `%s` has the symbolic span `%s`" name (pp e))
      | None -> refuse "representative helper `%s` was not scheduled" name in
    (* Services: the measured peaks, over every segment and every nested loop.  A
       service an operation of symbolic demand may use (a frame update over a band of
       symbolic width: placed alone and unmeasured) is declared at the machine's
       capacity, which no emitted operation exceeds.  A call's own callees are charged by
       the VM from their contracts, so a helper that calls (a walk) is at capacity too. *)
    let pk = Packed_items.derived_services machine ~walk:(Expand_env.is_walk name) name in
    Printf.sprintf "spec %s:\n  resource { qubits: %d total, runtime: %d ns, gates: %d total, \
                    factories: %d total, decoders: %d total, classical_data_bandwidth: %d bits/us, \
                    qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us }"
      name (if Expand_env.is_walk name then machine.Sysc_machine.qubits
            else if Expand_windows.is_window_unit name then Option.get (Expand_windows.window_unit_qubits name)
            else if Expand_env.is_round_helper name then helper_n name + helper_per name + contacts_of name
            else helper_n name + 1
                 + Option.value ~default:0 (Hashtbl.find_opt Expand_ladders.fan_widths name))
      (max 1 span) pk.(0) pk.(1) pk.(2) pk.(3) pk.(4) pk.(5) in
  let contract name = match List.find_opt (fun d -> d.System_contracts.name = name) declarations with
    | Some d -> d.System_contracts.text
    | None when Expand_env.is_derived_helper name || Expand_env.is_walk name
                || Expand_env.is_round_helper name || Expand_windows.is_window_unit name -> derived_contract name
    | None -> refuse "missing system resource contract for `%s`" name in
  (* P3: every data block, and every logical-ancilla block while it is live, is
     maintained in the background.  Its load is the round helper's own: the block's n
     qubits, |S| measure qubits, the helper's peak services, one decoder, the round
     span.  Nothing here is authored; it is derived from the compiled helper. *)
  (* A round helper the program never calls, compiled only for a maintenance contract: the
     same passes as an emitted one (C2, P4, C4, P5, P6), but not emitted.  Handed straight to
     P6, the P2 helper's unplaced `Def`s would refuse every background compile that calls no
     `surfaceRound` ("an unplaced statement reached scheduling"). *)
  let maintenance_checks = ref 0 in
  (* `derive-contracts`: a maintenance contract names its round (`round_body`), which the VM
     measures; so a round helper compiled only for the contract is emitted, with its spec. *)
  let maintenance_units : (unit_ * (Sys_ast.prog * idx)) list ref = ref [] in
  let maintenance_helper name =
    match List.find_opt (fun (u, _) -> u.uname = name) scheduled with
    | Some (_, (_, sp)) -> sp
    | None ->
        if not derive then begin
          let checks, span = helper_alone ctx name in
          maintenance_checks := !maintenance_checks + checks;
          span
        end else begin
          match List.find_opt (fun ((x : unit_), _) -> x.uname = name) !maintenance_units with
          | Some (_, (_, sp)) -> sp
          | None ->
              let formals = (Round_helpers.round_helper_named code name).uformals in
              let env = List.map (fun f -> (f, Sysc_box.point 0)) formals
                        @ List.map (fun (k, v) -> (k, Sysc_box.point v)) (Option.get !point) in
              Hashtbl.replace round_envs name env;
              Derived_contract.box_env := env;
              let checks, sp = helper_alone ctx name in
              maintenance_checks := !maintenance_checks + checks;
              (match !helper_last with
               | Some (u, body) when u.uname = name ->
                   keep "K6 (the scheduler keeps the operations)" (fun () ->
                     Kept_schedule.k6 ~recursive:(Hashtbl.mem Sysc_alloc.recursions) u.uname u.ubody body);
                   maintenance_units := !maintenance_units @ [ ({ u with ubody = Skip }, (body, sp)) ]
               | _ -> refuse "`derive-contracts`: the round `%s` of a maintenance contract was not scheduled" name);
              sp
        end in
  (* `derive-contracts`: per maintained code, its block size, the load and the measure qubits
     the VM charges for one block (the base contract's and every phase's), and its data blocks *)
  let maintenance_loads : (string * int * int array * int * idx option) list ref = ref [] in
  let maintenance = timed "P3 maintenance contract" @@ fun () ->
    if not maintain then [] else
    (* The load of one round of a round helper, from its compiled body: its checks, its
       peak services, its span. *)
    let load name =
      let span = maintenance_helper name in
      let peaks = match Hashtbl.find_opt Service_load.last_peaks name with
        | Some p -> p | None -> Sysc_machine.zero_services () in
      let round = match fold span with Lit v -> v | e -> refuse "maintenance round `%s` is not a literal" (pp e) in
      (helper_per name, peaks, round) in
    (* The contracts of the blocks of code [c]: `spec <stem>` and one `spec <stem>.<phase>` per
       phase but the base one.  [lead] opens every resource block, [trail] closes the base one. *)
    let contracts_of ?blocks (c : Code.block) ~(stem : string) ~(lead : string) ~(trail : string) =
      let tag = Expand_env.code_tag c in
      let noted = ref (Array.make 6 0, 0) in
      let note ~per (d : int array) =
        noted := (Array.mapi (fun i x -> x + d.(i)) (fst !noted), snd !noted + per) in
      (* the contract's round, as a call the VM measures *)
      let round_body helper =
        if not derive then "" else
        Printf.sprintf "\n  round_body %s(%s)" helper
          (String.concat ", " (List.map (fun _ -> "0")
             (Option.value ~default:[] (Hashtbl.find_opt ctx.Service_demand.formals helper)))) in
      (* The syndrome history a decoder keeps for one maintained block, when the machine
         declares its window: |S| bits per round, S the checks of `spec maintenance` (a phased
         code: its period-1 phase's).  Only `spec maintenance` carries it: the VM refuses the
         field on any other spec, so the history of the other phases, and of every code of a
         multi-code file, is not declared (an open item of the classical-memory model). *)
      let buffer ~name per = match machine.Sysc_machine.decoder_window_rounds with
        | Some _ when name <> "maintenance" -> ""
        | Some w ->
            if per > 0 && w > max_int / per then
              refuse "spec %s: buffer_bits = measure_qubits %d x decoder_window_rounds %d overflows" name per w;
            Printf.sprintf ", buffer_bits: %d bits" (per * w)
        | None -> "" in
      (* The storage cadence (the VM's idle cadence, Zhou2025 F30): `spec maintenance` of one code without phases
         carries the machine file's `idle_period`, a model input restated in its `spec inputs.maintenance`. *)
      let idle ~name = match machine.Sysc_machine.idle_period with
        | Some p when name = "maintenance" -> Printf.sprintf ", idle_period: %d ns" p
        | _ -> "" in
      (* the one-basis model: the base contract states that its rounds and its phase's alternate on one set of measure
         qubits *)
      let basis_rounds = match c.Code.phases with
        | [ px; pz ] -> one_basis && (px.Code.pname, pz.Code.pname) = Code.basis_phase_names
        | _ -> false in
      let bases ~name = if basis_rounds && name = stem then ", check_bases: 1 total" else "" in
      (* `derive-contracts`: the round's routing, declared when the round body has any (the VM
         measures the body's and charges the declared value per maintained block) *)
      let routing (d : int array) =
        if derive && d.(4) > 0 then Printf.sprintf ", qubit_routing_bandwidth: %d qubits/us" d.(4) else "" in
      let contract name ~per ~peaks ~round =
        (* the decoders the block holds: 1 by default (a model input no checker verifies);
           with `derive-decoders`, the least count that keeps up, and its batch (F44) *)
        let batch =
          if !Service_demand.derive_decoders then
            Printf.sprintf ", decode_batch_rounds: %d total" (snd (Service_demand.maintenance_decoding machine ~checks:per ~round))
          else "" in
        (* the same numbers `reserve-maintenance` reserves *)
        let d = Service_demand.maintenance_services machine ~checks:per ~round peaks in
        note ~per d;
        let batch = routing d ^ batch in
        Printf.sprintf "spec %s:\n  resource { %sblock_qubits: %d total, measure_qubits: %d total, \
                        gates: %d total, decoders: %d total, classical_data_bandwidth: %d bits/us, \
                        ancilla_bandwidth: %d qubits/us, round: %d ns%s%s%s }"
          name lead c.Code.n per d.(0) d.(2) d.(3) d.(5) round batch (buffer ~name per ^ idle ~name ^ bases ~name) trail in
      let texts = match c.Code.phases with
      | [] ->
          let helper = Expand_env.round_helper_name ?code:tag ~port:false None in
          let per, peaks, round = load helper in
          [ contract stem ~per ~peaks ~round ^ round_body helper ]
      | phases when machine.Sysc_machine.idle_period <> None && stem = "maintenance" ->
          ignore phases;
          refuse "the machine declares idle_period (spec inputs.maintenance), which is for one code without phases; `%s` has phases" c.Code.name
      | phases ->
          (* A phased code (YOKED_COLD_STORAGE_PROPOSAL.md, P3): `spec maintenance` is the first
             period-1 phase, charged every round, so the all-checks helper is never charged.
             Every other phase has its own `spec maintenance.<phase>`, charged once every
             `period` rounds of the first phase; its rates are its own helper's, over that
             helper's own round. *)
          let every_round = List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases in
          let base = match every_round with
            | Some ph -> ph
            | None -> refuse "background maintenance of the phased code `%s` needs a phase of period 1 \
                              (its declared periods: %s)" c.Code.name
                        (String.concat ", " (List.map (fun (ph : Code.phase) ->
                           ph.Code.pname ^ " every " ^ pp ph.Code.period) phases)) in
          let helper (ph : Code.phase) = Expand_env.round_helper_name ?code:tag ~port:false (Some ph.Code.pname) in
          let per, peaks, round = load (helper base) in
          (contract stem ~per ~peaks ~round ^ round_body (helper base))
          :: List.filter_map (fun (ph : Code.phase) ->
               if ph == base then None else
               let per, peaks, r = load (helper ph) in
               (* a phase's load as its contract states it: the machine's numbers with the one
                  decoder the phase line prints; under `derive-contracts` the decoders that keep up
                  with its syndrome, |phase| bits once a period, and their batch (the VM recomputes
                  them from the batch: job(b) <= k x b x period) *)
               let d = Service_demand.maintenance_services machine ~checks:per ~round:r peaks in
               (* the one-basis model: the phase's round follows the base's, so its period is the full syndrome *)
               let period = if basis_rounds then Lit (round + r) else fold (Mul (ph.Code.period, Lit round)) in
               let decoders, batch = match period with
                 | Lit p when derive && per > 0 ->
                     let k, b = Service_demand.maintenance_decoding machine ~checks:per ~round:p in
                     (k, Printf.sprintf ", decode_batch_rounds: %d total" b)
                 | _ -> (1, "") in
               d.(2) <- decoders;
               note ~per d;
               Some (Printf.sprintf "spec %s.%s:\n  resource { %smeasure_qubits: %d total, \
                                     gates: %d total, decoders: %d total, classical_data_bandwidth: %d bits/us, \
                                     ancilla_bandwidth: %d qubits/us, round: %d ns, period: %s ns, \
                                     syndrome_bits: %d total%s }"
                       stem ph.Code.pname lead per (max 1 peaks.(0)) decoders (max (Sysc_machine.rate per r) peaks.(3))
                       (max 1 peaks.(5)) r (pp period) per
                       (routing d ^ batch ^ buffer ~name:(stem ^ "." ^ ph.Code.pname) per)
                     ^ round_body (helper ph))) phases in
      maintenance_loads := !maintenance_loads @ [ (c.Code.name, c.Code.n, fst !noted, snd !noted, blocks) ];
      texts in
    match families with
    | None -> contracts_of code ~stem:"maintenance" ~lead:"" ~trail:""
    | Some _ when machine.Sysc_machine.idle_period <> None ->
        refuse "the machine declares idle_period (spec inputs.maintenance), which is for one code; this file has several"
    | Some fs ->
        (* A multi-code file (P2-sys): one set of contracts per code, `spec maintenance@<Code>` and
           `spec maintenance@<Code>.<phase>`, each opening with `blocks`, the data blocks of that
           code (the sum of its families' extents).  The data register is the families in
           declaration order, family F's blocks |F's code| qubits each (Qec_families.base).  The
           code of the LogicalAncilla family closes its base contract with `logical_ancilla: 1`:
           every live encoded-ancilla patch is a block of it.  The codes are the data families'
           in order, then the encoded-ancilla code when no data family has it (`blocks: 0`). *)
        let data = Qec_families.data fs in
        let codes = maintained_codes () in
        List.concat_map (fun (c : Code.block) ->
          let blocks = List.fold_left (fun sum (fm : Qec_families.family) ->
              if fm.Qec_families.code.Code.name = c.Code.name then fold (Add (sum, fm.Qec_families.count)) else sum)
              (Lit 0) data in
          contracts_of ~blocks c ~stem:("maintenance@" ^ c.Code.name)
            ~lead:(Printf.sprintf "blocks: %s total, " (pp blocks))
            ~trail:(if c.Code.name = code.Code.name then ", logical_ancilla: 1 total" else "")) codes in
  (* `derive-contracts`: a round helper compiled only for a maintenance contract is emitted
     (the contract's `round_body` names it) *)
  let gadgets = List.map (fun ((u : unit_), (body, span)) ->
      { Sys_ast.gname = u.uname; gformals = u.uformals; gspan = span; gbody = body; gtotals = totals u })
      !maintenance_units @ gadgets in
  (* `local-rounds`, a pass with no helper routed yet: L2b's judgement before the contracts are derived.
     It reads the listing's parameters, gadgets, body and totals, which are final here, and not its
     contract block; a helper it does not prove keeps its routes whatever follows, so that pass is
     abandoned now and not after C1 (GidneyEkera2021: 20 of the first pass's 25 minutes).  This only
     abandons a pass: a refusal is left to the judgement of the finished listing below.  The
     judgement of a pass that is kept is kept too, with the digest of everything it read
     (Round_blocks.round_blocks_reads): the finished listing is judged again unless it reads the
     same. *)
  let l2b_kept : (Digest.t * Round_blocks.round_block_counts) option ref = ref None in
  if !Expand_checks.local_rounds && routed = [] then begin
    let early = { Sys_ast.mhdr = []; mblock = []; sblock = []; params = f.Qec_ast.params; witness = f.Qec_ast.witness
                ; gadgets; body = prog_body; ftotals = totals prog_u } in
    (* SYSC_DUMP_EARLY=path (development): this listing in the format of SYSC_DUMP_LISTING, written
       before the judgement, so that `SYSC_REPLAY_L2B` can read a pass the judgement abandons *)
    (match Sys.getenv_opt "SYSC_DUMP_EARLY" with
     | Some path ->
         let oc = open_out_bin path in
         let tables = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Sys_ast.listing_tables [] in
         let inputs = { lmachine = machine; lcode = code; lqec = f; lfamily = adm.Sysc_admit.data_family
                      ; lextent = (qec_syn, qec_rec); lasc = []
                      ; lrecursive = Hashtbl.fold (fun n _ acc -> n :: acc) Sysc_alloc.recursions []
                      ; llocal_rounds = true } in
         Marshal.to_channel oc (inputs, early, tables, !Expand_maintenance.explicit_maintenance) [];
         close_out oc
     | None -> ());
    let reads = Round_blocks.round_blocks_reads ~machine ~code f early in
    match timed "L2b round blocks, early" (fun () ->
        try Some (Round_blocks.round_blocks ~machine ~code f early)
        with Listing_walk.Refusal _ -> None) with
    | None -> ()
    | Some b ->
        (match b.Round_blocks.rb_unproved, reads with
         | [], Some d -> l2b_kept := Some (d, b)
         | [], None -> ()
         | more, _ -> raise (Reroute more))
  end;
  (* `derive-contracts` (C1.4-C1.8): one block of literals per gadget a counted call reaches, each
     value a bound over the instances called at the point, read from the tables P6 filled:
     the span over the unit's instance box, the printed peaks (callees at their own printed
     peaks), the busy window, and the borrowed and live qubits.  A maintained patch is charged by
     the VM to the frame that holds it (the load and the measure qubits of the patch code's
     maintenance contract, per block), so both are added for the most patch blocks held at once.
     Nothing here is read by a scheduling decision. *)
  let derived = if not derive then None else Some (timed "C1 contracts" (fun () ->
    (* the listing's tables are final here: a sum met again is not evaluated again *)
    Sysc_box.with_sums @@ fun () ->
    let bx = Option.get boxes in
    let cap = Sysc_machine.capacity machine in
    let fields = [| "gates", "total"; "factories", "total"; "decoders", "total"
                  ; "classical_data_bandwidth", "bits/us"; "qubit_routing_bandwidth", "qubits/us"
                  ; "ancilla_bandwidth", "qubits/us" |] in
    let fallback = ref [] and at_machine = ref [] and over_cap = ref [] in
    let patch_load = if not maintain then None
      else List.find_opt (fun (c, _, _, _, _) -> c = code.Code.name) !maintenance_loads in
    let patch_blocks name = match patch_load with
      | None -> Some 0
      | Some (_, bn, _, _, _) ->
          Option.map (fun q -> (q + bn - 1) / bn)
            (Option.join (Hashtbl.find_opt Footprints.printed_patch_peaks name)) in
    let box_text name = String.concat ", " (List.map (fun (k, i) -> k ^ " in " ^ Sysc_box.pretty i)
        (List.filter (fun (k, _) -> not (List.mem_assoc k bx.Sysc_box.params)) (contract_env name))) in
    let runtime_of name envs span = match Sysc_box.upper_over envs (fold span) with
      | Some v -> v
      | None -> refuse "`derive-contracts`: the span `%s` of `%s` has no literal bound over the instances called at the point (%s)"
                  (pp (fold span)) name (box_text name) in
    (* the six printed peaks: P6's, plus the maintenance load of the patches held *)
    let services name =
      let printed = Option.value ~default:(Sysc_machine.zero_services ())
          (Hashtbl.find_opt Derived_contract.printed_services name) in
      let fb = List.filter (fun (i, _) -> i < 6)
          (Option.value ~default:[] (Hashtbl.find_opt Derived_contract.printed_fallbacks name)) in
      List.iter (fun (i, what) -> fallback := (name, fst fields.(i), what) :: !fallback) fb;
      let blocks = patch_blocks name in
      let v = Array.init 6 (fun i ->
        if List.exists (fun (j, _) -> j = i) fb then cap.(i)
        else match patch_load, blocks with
          | None, _ -> printed.(i)
          (* `patch-loads`: the sweep reads one trip of a loop, so it is printed only where the sum of the peak and
             the patches' load does not fit the machine; a sweep too low for overlapping trips is a refused listing *)
          | Some _, _ when Hashtbl.mem Service_load.patches_in_printed name ->
              (* P6 decided it (`Service_load.patch_extra`), so that callers charged what is printed here *)
              printed.(i) + (match Hashtbl.find_opt Service_load.patch_extra name with Some e -> e.(i) | None -> 0)
          | Some (_, _, load, _, _), Some b -> printed.(i) + b * load.(i)
          | Some (_, _, load, _, _), None ->
              if load.(i) = 0 then printed.(i)
              else (fallback := (name, fst fields.(i), "maintained patches of no literal size") :: !fallback; cap.(i))) in
      (* a gadget contract above the machine is refused, as an authored one is; the program has no
         service contract: its peaks go to the root pre-check, and the VM decides *)
      if name <> prog_u.uname then Array.iteri (fun i x -> if x > cap.(i) then
        over_cap := Printf.sprintf "`%s` holds %s %d at once, above the machine's %d" name (fst fields.(i)) x cap.(i)
                    :: !over_cap) v;
      v in
    (* `qubits`: the listing's live peak and the lent sites of the footprint (Sysc_qubits) *)
    let at e = Sysc_box.upper bx.Sysc_box.params (fold e) in
    let data = at data_width in
    let helper name =
      if Expand_env.is_walk name then None
      else if Expand_windows.is_window_unit name then Expand_windows.window_unit_qubits name
      else if Expand_env.is_round_helper name then Some (helper_n name + helper_per name + contacts_of name)
      else if Expand_env.is_derived_helper name then
        Some (helper_n name + 1 + Option.value ~default:0 (Hashtbl.find_opt Expand_ladders.fan_widths name))
      else None in
    let qb = timed "C1 qubits" (fun () ->
      qubits_contracts ~region:region_qubits ~machine
        ~patch:(Option.map (fun (_, bn, _, per, _) -> (bn, per)) patch_load) ~params:bx.Sysc_box.params
        ~roots:(List.map (fun ((u : unit_), _) -> u.uname) !maintenance_units)
        ~footprint:(fun name -> Option.join (Hashtbl.find_opt Footprints.contract_footprints name))
        ~data_register:data ~helper gadgets prog_body) in
    let gadget_values (u : unit_) (span : idx) : (string * int) list =
      let name = u.uname in
      let envs = contract_envs name in
      let runtime = runtime_of name envs span in
      let sv = services name in
      let lo, hi = match Hashtbl.find_opt Derived_contract.printed_windows name with
        | Some (lo, (_ :: _ as ends)) when patch_blocks name <> None ->
            (* at each instance: the latest end of a busy item, within that instance's span *)
            let hi = List.fold_left (fun acc e1 ->
              let at e = Sysc_box.upper e1 (fold e) in
              let latest = List.fold_left (fun acc e -> match acc, at e with
                | Some a, Some b -> Some (max a b) | _ -> None) (Some 0) ends in
              let h = match latest, at span with
                | Some h, Some r -> min h r | Some h, None -> h | None, Some r -> r | None, None -> runtime in
              max acc (min h runtime)) 0 envs in
            (min lo hi, hi)
        | _ -> (0, runtime) in
      let qubits = match List.assoc_opt name qb.q_gadgets, helper name with
        | Some (q, None, _), _ -> q
        | Some (q, Some why, _), _ -> at_machine := (name, why) :: !at_machine; q
        | None, Some h -> h
        | None, None ->
            at_machine := (name, "the listing holds no call of it") :: !at_machine; machine.Sysc_machine.qubits in
      [ "qubits", qubits; "runtime", runtime; "window_lo", lo; "window_hi", hi ]
      @ Array.to_list (Array.mapi (fun i x -> (fst fields.(i), x)) sv) in
    let reached name = Sysc_box.reached bx name || Hashtbl.mem round_envs name in
    let emitted = List.filter (fun ((u : unit_), _) -> not u.uprogram)
        (!maintenance_units @ scheduled) in
    let c_gadgets = List.filter_map (fun ((u : unit_), (_, span)) ->
        if reached u.uname then Some (u.uname, gadget_values u span) else None) emitted in
    let c_unreached = List.filter_map (fun ((u : unit_), _) ->
        if reached u.uname then None else Some u.uname) emitted in
    (* the program: the data register, its blocks' measure qubits, the live ancillas on top *)
    let pname = prog_u.uname in
    let prog_span = match List.find_opt (fun ((u : unit_), _) -> u.uprogram) scheduled with
      | Some (_, (_, sp)) -> sp | None -> Lit 0 in
    let prog_runtime = runtime_of "program" [ bx.Sysc_box.params ] prog_span in
    let block_counts = List.map (fun (c, bn, load, per, blocks) ->
        (c, load, per, match blocks with
          | Some b -> at b
          | None -> Option.map (fun d -> (d + bn - 1) / bn) data)) !maintenance_loads in
    let maintained = List.fold_left (fun acc (_, _, per, blocks) -> match acc, blocks with
      | Some a, Some b -> Some (a + b * per) | _ -> None) (Some 0) block_counts in
    let prog_qubits = match data, maintained, qb.q_program_live with
      | Some d, Some m, Ok l -> d + m + l
      | _, _, Error why -> at_machine := ("program", why) :: !at_machine; machine.Sysc_machine.qubits
      | _ -> at_machine := ("program", "the data register does not evaluate at the point") :: !at_machine;
             machine.Sysc_machine.qubits in
    (* `factory-supply`: the factories' workspace for the whole run, and one latency of warm-up *)
    let _, supply_qubits, supply_warmup = if !Sysc_machine.factory_supply then supply_load machine else [||], 0, 0 in
    let prog_qubits = prog_qubits + supply_qubits and prog_runtime = prog_runtime + supply_warmup in
    (* every gadget contract above the machine, at once (each service of each gadget) *)
    (match List.rev !over_cap with
     | [] -> ()
     | l -> refuse "`derive-contracts`: %s" (String.concat "; " l));
    (* the self-check: no gadget is printed above every gadget that calls it *)
    (match Sysc_qubits.check ~called:qb.q_called ~from_program:qb.q_from_program
             (List.map (fun (name, vs) -> (name, List.assoc "qubits" vs)) c_gadgets) with
     | [] -> ()
     | l -> refuse "`derive-contracts`: a gadget's qubits are above its callers': %s"
              (String.concat "; " (List.map (fun (caller, cq, callee, q) ->
                 Printf.sprintf "`%s` %d, called by `%s` %d" callee q caller cq) l)));
    let c_program = [ "qubits", prog_qubits; "runtime", prog_runtime ] in
    (* the root: the program's services plus the background maintenance of its data blocks,
       against the machine.  Two figures bound the program's part from above: the listing's
       (each call at its callee's printed contract over its whole printed window, read by
       Sysc_qubits.root_peaks) and the scheduler's (its own sweep, plus the load of the most
       patch blocks held).  Neither is what the VM measures: a contract is the largest peak
       over a gadget's instances and is held over the whole window, and the VM adds the bodies'
       real profiles.  So the root figure is an upper bound, reported with what it is made of,
       and the VM decides.

       It is exact in one case: the program's part is 0.  The root is then the background
       maintenance alone, blocks x the declared load per block, which is what the VM charges
       for the whole run; only then is a root above the machine refused here. *)
    let psv = services pname in
    let listed = root_services ~machine ~params:bx.Sysc_box.params ~callee:(fun name ->
        Option.map (fun vs ->
          (Array.map (fun (k, _) -> List.assoc k vs) fields, List.assoc "window_lo" vs, List.assoc "window_hi" vs))
          (List.assoc_opt name c_gadgets)) gadgets prog_body in
    let c_root = Array.to_list (Array.mapi (fun i x ->
        let background = List.fold_left (fun acc (_, (load : int array), _, blocks) -> match acc, blocks with
          | Some a, Some b -> Some (a + b * load.(i)) | _ -> None) (Some 0) block_counts in
        let own, basis = match listed with
          | Ok (peaks, units) when peaks.(i) <= x ->
              (peaks.(i), (match units.(i) with
                 | [] -> "the listing's calls"
                 | l -> String.concat ", " (List.map (fun u -> if u = "program" then "its own operations" else "`" ^ u ^ "`") l)
                        ^ " at the printed contracts, each over its whole window"))
          | _ -> (x, "the scheduler's peak of the program, its callees at their printed peaks") in
        match background with
        | None -> (fst fields.(i), -1, cap.(i), false, "the background maintenance does not evaluate")
        | Some b ->
            if own = 0 && b > cap.(i) then
              refuse "`derive-contracts`: the program holds %s %d at once, above the machine's %d: %d of the background maintenance"
                (fst fields.(i)) b cap.(i) b;
            (fst fields.(i), own + b, cap.(i), own = 0,
             if own = 0 then "the background maintenance alone"
             else Printf.sprintf "%d of %s%s" own basis
                    (if b > 0 then Printf.sprintf ", %d of the background maintenance" b else ""))) psv) in
    (* a budget is a requirement on what was derived; it is not read before this line *)
    List.iter (fun (name, field, limit) ->
      let vs = if name = "program" then c_program else match List.assoc_opt name c_gadgets with
        | Some vs -> vs
        | None -> refuse "budget: `%s` has no derived contract (no gadget of that name is reached)" name in
      match List.assoc_opt field vs with
      | Some v when v > limit ->
          refuse "budget: the derived %s %d of `%s` is above the budget %d" field v name limit
      | Some _ -> ()
      | None -> refuse "budget: `%s` has no derived field `%s`" name field) budgets;
    (* `--maintenance explicit`: the round call the listing's idle rounds are, by which the VM
       checks that the program holds rounds on its data register; a program compiled explicit
       that calls no round on the data register declares `none` *)
    let explicit_round () =
      if not !Expand_maintenance.explicit_maintenance then "none" else
      match List.find_opt reached (List.concat_map maintenance_rounds (maintained_codes ())) with
      | Some helper ->
          Printf.sprintf "explicit %s(%s)" helper
            (String.concat ", " (List.map (fun _ -> "0")
               (Option.value ~default:[] (Hashtbl.find_opt ctx.Service_demand.formals helper))))
      | None -> "none" in
    (* the fields of the printed maintenance contracts that no body verifies: the VM requires
       each restated in `spec inputs.<contract>` of the machine file *)
    let required_inputs =
      if not maintain then [] else begin
        let parsed = List.filter_map (fun text ->
          match String.split_on_char '\n' text with
          | head :: body :: _ when String.length head > 6 && String.sub head 0 5 = "spec " ->
              let name = String.sub head 5 (String.length head - 6) in
              let body = String.trim body in
              let inner = String.sub body 11 (String.length body - 13) in
              let fields = List.filter_map (fun f -> match String.index_opt f ':' with
                | Some i -> Some (String.trim (String.sub f 0 i), String.trim f) | None -> None)
                (String.split_on_char ',' inner) in
              Some (name, fields)
          | _ -> None) maintenance in
        let per_code = List.length (List.filter (fun (name, _) ->
            String.length name > 12 && String.sub name 0 12 = "maintenance@" && not (String.contains name '.')) parsed) in
        List.filter_map (fun (name, fields) ->
          let input k = k = "logical_ancilla" || k = "period" || k = "idle_period"
                        || (k = "decoders" && not (List.mem_assoc "decode_batch_rounds" fields))
                        || (k = "blocks" && per_code > 1) in
          match List.filter (fun (k, _) -> input k) fields with
          | [] -> None
          | l -> Some (Printf.sprintf "spec inputs.%s:\n  resource { %s }" name (String.concat ", " (List.map snd l)))) parsed
      end in
    let text (name, vs) =
      let v k = List.assoc k vs in
      Printf.sprintf "spec %s:\n  resource { qubits: %d total, runtime: %d ns, %s%s }" name (v "qubits") (v "runtime")
        (Printf.sprintf "service_window: %d .. %d ns, " (v "window_lo") (v "window_hi"))
        (String.concat ", " (Array.to_list (Array.map (fun (k, unit_name) ->
           Printf.sprintf "%s: %d %s" k (v k) unit_name) fields))) in
    let layout =
      { Sys_ast.machine_input = machine_block machine @ machine_specs machine @ machine_inputs
      (* the maintenance mode, declared: `background` comes with the maintenance contracts;
         with `explicit` or `none` the VM demands no contract and verifies that it charges none *)
      ; before = [ "maintenance " ^ (if maintain then "background" else explicit_round ()) ]
                 @ (if maintain then maintenance else [])
      ; gadget_spec = List.map (fun (name, vs) -> (name, text (name, vs))) c_gadgets
      ; program_spec = [ Printf.sprintf "spec program:\n  resource { qubits: %d total, runtime: %d ns }"
                           prog_qubits prog_runtime ] } in
    (layout,
     { c_gadgets; c_program; c_unreached
     ; c_fallback = List.sort_uniq compare !fallback
     ; c_at_machine = List.sort_uniq compare !at_machine
     ; c_qubits_rule = (if region_qubits then "per summarised region (`region-qubits`)" else "per called instance")
     ; c_per_instance = qb.q_per_instance
     ; c_round_room = derived_room
     ; c_required_inputs = required_inputs
     ; c_budgets = List.length budgets
     ; c_root }))) in
  let sblock = match derived with
    | Some (l, _) ->
        maintenance @ List.map snd l.Sys_ast.gadget_spec @ l.Sys_ast.program_spec @ machine_specs machine
        @ machine_inputs
    | None ->
        List.map (fun (g : Sys_ast.gadget) -> contract g.Sys_ast.gname) gadgets
        @ [ contract "program" ] @ maintenance @ machine_specs machine in
  let file =
    { Sys_ast.mhdr = []; mblock = machine_block machine; sblock
    ; params = f.Qec_ast.params; witness = f.Qec_ast.witness
    ; gadgets; body = prog_body; ftotals = totals prog_u } in
  timed "P7 scope" (fun () -> try Sys_scope.validate file with Sys_scope.Invalid m -> refuse "scope: %s" m);
  let checked = { lmachine = machine; lcode = code; lqec = f; lfamily = adm.Sysc_admit.data_family
                ; lextent = (qec_syn, qec_rec); lasc = List.rev !asc_kept
                ; lrecursive = Hashtbl.fold (fun n _ acc -> n :: acc) Sysc_alloc.recursions []
                ; llocal_rounds = !Expand_checks.local_rounds } in
  (* `local-rounds`: L2b's judgement of this listing, made once (the listing report below
     reads it): the early one above when this listing reads the same as the one it judged (they
     differ in the machine and contract blocks, which L2b does not read), else a new one.  A round
     helper with a call that is not proved keeps its routes: the compile is run again with it
     routed, and judged again.  A helper that is already routed has no exempt gate, so L2b does
     not read its calls; were one reported, the report refuses. *)
  let blocks = if not !Expand_checks.local_rounds then None else begin
    let b, how = timed "L2b round blocks" (fun () ->
      try Round_blocks.round_blocks_or_kept ?kept:!l2b_kept ~machine ~code f file
      with Listing_walk.Refusal m -> refuse "L2 (round blocks) refused: %s" m) in
    (match List.filter (fun (h, _) -> not (List.mem_assoc h routed)) b.Round_blocks.rb_unproved with
     | [] -> ()
     | more -> raise (Reroute more));
    Some (b, how = `Kept)
  end in
  (* SYSC_DUMP_LISTING=path: the listing and what its checkers read, for
     `tools/sysc_listing_replay` (a paper listing takes minutes to compile and seconds to check) *)
  (match Sys.getenv_opt "SYSC_DUMP_LISTING" with
   | Some path ->
       let oc = open_out_bin path in
       let tables = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Sys_ast.listing_tables [] in
       Marshal.to_channel oc (checked, file, tables, !Expand_maintenance.explicit_maintenance) [];
       close_out oc
   | None -> ());
  (* SYSC_LISTING_CHECKS=off (development): the checks of the finished listing are not run; the
     listing is final before them, so the text written is the same (Pinnacle's report-only span
     checks run for hours on one gadget while the VM waits for the file) *)
  let listing = if not listing_checks then [ "listing checks: not run" ]
    else if Sys.getenv_opt "SYSC_LISTING_CHECKS" = Some "off" then [ "listing checks: not run (SYSC_LISTING_CHECKS=off)" ]
    (* a dump keeps the allocated units for the replay tools; this run checks what a plain
       compile checks (K6 and C6 ran per unit after P6) *)
    else timed "L1, L2 listing" (fun () ->
      Sysc_prove.in_checks @@ fun () -> listing_report ?blocks:(Option.map fst blocks)
        ~blocks_kept:(match blocks with Some (_, k) -> k | None -> false) (if keep_ir || Sys.getenv_opt "SYSC_DUMP_LISTING" = None then checked
                              else { checked with lasc = [] }) file) in
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then prerr_endline ("[sysc] " ^ Farkas_certificates.simplex_stats ());
  let report =
    [ (match families with
       | None ->
           Printf.sprintf "C2 templates: %d helper checks and %d merges (%d aliasing cases) match the declared code `%s`"
             c2.Merge_checks.helper_checks c2.Merge_checks.merges c2.Merge_checks.merge_cases code.Code.name
       | Some _ ->
           (* multi-code: each helper against its own code, each merge factor against its family's *)
           Printf.sprintf "C2 templates: %d helper checks and %d merges (%d aliasing cases) match the declared codes %s"
             c2.Merge_checks.helper_checks c2.Merge_checks.merges c2.Merge_checks.merge_cases
             (String.concat ", " (List.map (fun (c : Code.block) -> "`" ^ c.Code.name ^ "`") f.Qec_ast.codes)))
    ; Printf.sprintf "C2 surgery windows: %d emitted rows of %d round units measure their signed merged rows"
        !Window_templates.window_rows (List.length !Expand_windows.window_certs)
      ^ (if !Expand_extractor.extractor_certs = [] then ""
         else Printf.sprintf "\nC2 extractors: %d emitted rows of %d round units measure their rows at every valuation of their guards read; %d merges measured through an extractor run as emitted at four patterns of their source cells%s: the outcome is the product, every other logical and every check is kept"
             !Extractor_templates.extractor_rows (List.length !Expand_extractor.extractor_certs) !Extractor_templates.extractor_merges
             (if !Extractor_templates.extractor_first_slots = 0 then ""
              else Printf.sprintf " (%d of them, of more than four blocks, at their first three)" !Extractor_templates.extractor_first_slots))
    ; Printf.sprintf "C2 families: %d instances of the emitted family merges (sizes 1-3 at every mask pattern; a family of literal size above 3 at its own size, at the all-zero, the all-ones and two sampled masks) measure the declared product%s%s"
        c2.Merge_checks.family_cases
        ((if !Family_templates.shared_instances = 0 then ""
          else Printf.sprintf ", %d of them with members sharing a block" !Family_templates.shared_instances)
         ^ (if !Family_templates.truncated_families = 0 then ""
            else Printf.sprintf "; %d families of more than %d cat qubits simulated at their first members, the %d contacts of their whole emissions read against the declared rows"
                !Family_templates.truncated_families (Expand_checks.labelled_sim_cells ()) !Family_templates.contacts_read))
        (if !Expand_checks.families_proved = 0 then ""
         else Printf.sprintf "; members proved distinct blocks %d times (the others run one after another)" !Expand_checks.families_proved)
    ; Printf.sprintf "C2 representatives: %d helper alternatives match the declared rows; %d merges with a \
                      symbolic index checked at one representative (%d of them for every block \
                      identification, by the template lemma)"
        c2.Merge_checks.dispatch_alternatives c2.Merge_checks.dispatched_merges
        c2.Merge_checks.parametric_merges
    ; Printf.sprintf "C4 system calls: %d units satisfy the route/request/release judgement" n_vsc
    ] @ (match c4c with None -> [] | Some r ->
    [ Printf.sprintf "C4 record frames (`frame-order`): %d `.qec` bands, %d `.qec` frames handed to gadgets and %d bands of the units the compiler added lie inside their unit's `.qec` extents; %d more lie inside an invented group; %d invented frames handed on lie at or above their caller's, %d of them above a `.qec` frame the caller hosts: a `.qec` record and an invented record of one run share no cell"
        r.Sysc_check.rf_bands r.Sysc_check.rf_frames r.Sysc_check.rf_through r.Sysc_check.rf_hosted c4c_cursors c4c_hosted ]) @ [
      Printf.sprintf "C6 capacity: %d scheduled segments within every machine service and the live-ancilla budget"
        !Derived_contract.c6_checked
    (* the program's data register against the machine's qubits: checked (as the live-ancilla
       budget's base) only where the width is a number; a width that reads parameters is not
       compared (F31): the listing is valid on this machine only where it fits, which a VM run
       at the point checks *)
    ; (match eval data_width with
       | Some dw ->
           (match eval background_measure with
            | Some 0 -> Printf.sprintf "C6 qubits: data register %d plus the live ancillas within the machine's %d qubits"
                          dw machine.Sysc_machine.qubits
            | Some bm -> Printf.sprintf "C6 qubits: data register %d, the measure qubits of its maintained blocks %d and the program's own requests and packed calls within the machine's %d qubits (ancillas held inside an unpacked call are not compared here: the VM's peak decides)"
                           dw bm machine.Sysc_machine.qubits
            | None -> Printf.sprintf "C6 qubits: NOT DECIDED: the measure qubits %s of the maintained blocks do not evaluate; data register %d, machine %d qubits"
                        (pp background_measure) dw machine.Sysc_machine.qubits)
       | None ->
           let q = machine.Sysc_machine.qubits in
           match !point with
           | None -> Printf.sprintf "C6 qubits: NOT DECIDED (needs a parameter point, --point): the data register %s against the machine's %d qubits"
                       (pp (fold data_width)) q
           | Some pt ->
               match (try Some (Gexpr.idx_eval (fun x -> match List.assoc_opt x pt with
                                  | Some v -> v | None -> raise Not_found) (fold data_width))
                      with _ -> None) with
               | Some dw ->
                   let bm = (try Gexpr.idx_eval (fun x -> match List.assoc_opt x pt with
                                   | Some v -> v | None -> raise Not_found) background_measure
                             with _ -> refuse "C6 (machine qubits): the measure qubits %s of the maintained blocks do not evaluate at the given point"
                                         (pp background_measure)) in
                   if dw + bm > q then
                     refuse "C6 (machine qubits) refused: at the parameter point the data register %s is %d qubits and the measure qubits of its maintained blocks %d, together above the machine's %d"
                       (pp (fold data_width)) dw bm q;
                   Printf.sprintf "C6 qubits: at the parameter point the data register %s is %d and the measure qubits of its maintained blocks %d of the machine's %d qubits (the live ancillas on top are the VM's peak)"
                     (pp (fold data_width)) dw bm q
               | None -> Printf.sprintf "C6 qubits: NOT DECIDED: the data register %s does not evaluate at the given point (a name without a value)"
                           (pp (fold data_width)))
    ; Printf.sprintf "K4, K5, K6: the system-call pass (P4), the allocator (P5) and the scheduler (P6) keep the operations of every unit (%d unit comparisons)" !kept ]
    (* with --point: the program's end at the given values, for comparison with a VM's runtime
       bound in measured mode; said so when the span does not evaluate there (a source table
       read, a name without a value) *)
    @ (match !point with
       | None -> []
       | Some pt ->
           (match List.find_opt (fun ((u : unit_), _) -> u.uprogram) scheduled with
            | None -> []
            | Some (_, (_, sp)) ->
                let env x = match List.assoc_opt x pt with
                  | Some v -> v
                  | None -> (match List.assoc_opt x witness with Some v -> v | None -> raise Not_found) in
                (match (try Some (Gexpr.idx_eval env (fold sp)) with _ -> None) with
                 | Some v -> [ Printf.sprintf "program end at the parameter point: %d ns" v ]
                 | None -> [ "program end at the parameter point: NOT EVALUATED (the program's span reads a table or a name the point does not give)" ])))
    @ [ Printf.sprintf "C5 allocation: %d separations of ancilla allocations proved%s, %d not proved"
        c5.Allocation_overlap.separations
        (if !Allocation_overlap.c5_point_proved = 0 then ""
         else Printf.sprintf " (%d of them at the parameter point only, `point-checks`)" !Allocation_overlap.c5_point_proved)
        (List.length c5.Allocation_overlap.c5_open) ]
    @ (let full = Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" in
       let cut = if full then 4000 else 400 in
       List.filteri (fun k _ -> k < (if full then 400 else 12)) (List.rev_map (fun m ->
        "C5 not proved: " ^ (if String.length m > cut then String.sub m 0 cut ^ " ..." else m)) c5.Allocation_overlap.c5_open))
    @ (if !cadence_checked = 0 then [] else
         [ Printf.sprintf "C6 idle cadence: %d multi-code extractions are scheduled within the wall time their \
                           idle maintenance covers (the slots' round helpers one after another)" !cadence_checked ])
    @ (if !maintenance_checks = 0 then [] else
         [ Printf.sprintf "C2 maintenance: %d checks of maintenance-only round helpers (compiled for the \
                           maintenance contracts, not emitted) match the declared code" !maintenance_checks ])
    @ listing
    @ List.map (fun (h, m) -> Printf.sprintf "L2 round blocks, routed: `%s` keeps every route in every call (local-rounds does not apply to it): %s" h m) routed
    @ List.map (fun m -> "unverified: " ^ m) c2.Merge_checks.unverified
    @ List.map (fun m -> "side condition: " ^ m) c2.Merge_checks.side_conditions
    @ List.map (fun m -> "side condition: " ^ m) (List.sort_uniq compare !Expand_checks.family_conditions)
    @ List.map (fun m -> "side condition: " ^ m) (List.sort_uniq compare !Loop_windows.trip_conditions)
    (* multi-code: the layout obligations the family admission left to the program's `requires` *)
    @ List.map (fun m -> "side condition: layout: " ^ m) adm.Sysc_admit.layout_obligations
    @ [ Printf.sprintf "C4 group bounds: %s" (if bounds = [] then "every group element is provably in bounds"
                                              else string_of_int (List.length bounds) ^ " element(s) not proved") ]
    @ List.map (fun m -> "unproved: " ^ m) bounds in
  (* `derive-contracts`: what was derived and every value that is a fallback, not a bound *)
  let report = report @ (match derived with
    | None -> []
    | Some (_, c) ->
        let names l = if l = [] then "none" else String.concat ", " l in
        [ Printf.sprintf "C1 contracts: %d gadgets with a derived spec; unreached (no spec): %s"
            (List.length c.c_gadgets) (names c.c_unreached)
        ; Printf.sprintf "C1 capacity_fallback: %s"
            (names (List.map (fun (u, sv, what) -> Printf.sprintf "%s %s (%s)" u sv what) c.c_fallback))
        ; Printf.sprintf "C1 qubits_at_machine: %s"
            (names (List.map (fun (u, why) -> Printf.sprintf "%s (%s)" u why) c.c_at_machine))
        ; Printf.sprintf "C1 qubits rule: %s%s" c.c_qubits_rule
            (match c.c_per_instance with
             | [] -> ""
             | l -> "; above the per-instance value: "
                    ^ String.concat ", " (List.map (fun (u, v, w) -> Printf.sprintf "%s %d (per instance %d)" u v w) l))
        ; Printf.sprintf "C1 round room: %s"
            (match c.c_round_room with
             | Some r -> Printf.sprintf "a round holds at most %d check ancillas at once (the machine's qubits beside the data register%s at the point)"
                           r (if maintain then " and its blocks' measure qubits" else "")
             | None -> "not bounded (the data register does not evaluate at the point)")
        ; Printf.sprintf "C1 machine-file inputs the VM requires (fields of the maintenance contracts that no body verifies): %s"
            (names (List.map (fun b -> String.concat " " (List.map String.trim (String.split_on_char '\n' b))) c.c_required_inputs))
        ; Printf.sprintf "C1 budgets: %d checked against the derived contracts (after scheduling)" c.c_budgets
        ; Printf.sprintf "C1 root (the program's services with the background maintenance, against the machine; an upper bound unless exact, the VM decides): %s"
            (names (List.map (fun (sv, x, cp, exact, basis) ->
               if x < 0 then sv ^ " not evaluated"
               else Printf.sprintf "%s %d/%d%s (%s%s)" sv x cp (if x > cp then " ABOVE" else "")
                      (if exact then "exact: " else "upper bound: ") basis) c.c_root)) ]) in
  { file; dumps = d2 @ d4 @ d5; report; vsc; checked
  ; layout = Option.map fst derived; contracts = Option.map snd derived }

(* The `qubits` of the derived contracts of a dumped listing, without the compile: the same
   derivation (`qubits_contracts`) on the dump's listing and kept units, each gadget with the
   value the dump's listing printed, the parts of the new one, and the self-check on both. *)
let qubits_replay ?(region = false) ~(params : (string * int) list) (i : listing_inputs) (file : Sys_ast.sys_file) : string list =
  let units = i.lasc in
  let formals = Hashtbl.create 64 in
  List.iter (fun (u : unit_) -> Hashtbl.replace formals u.uname u.uformals) units;
  let table = Hashtbl.create 64 in
  List.iter (fun (u : unit_) ->
    let fr = if Expand_env.is_round_helper u.uname then Footprints.round_frame else Footprints.no_frame in
    Hashtbl.replace table u.uname
      (Option.bind (Footprints.summarize ~fr ~table formals u.ubody) Footprints.compress)) units;
  (* a field of a printed spec *)
  let field text key =
    let k = key ^ ": " in
    let n = String.length k in
    let rec find j =
      if j + n > String.length text then None
      else if String.sub text j n = k && (j = 0 || text.[j - 1] = ' ') then
        let e = ref (j + n) in
        while !e < String.length text && text.[!e] >= '0' && text.[!e] <= '9' do incr e done;
        int_of_string_opt (String.sub text (j + n) (!e - j - n))
      else find (j + 1) in
    find 0 in
  let spec name = List.find_opt (fun t ->
      let h = "spec " ^ name ^ ":" in String.length t >= String.length h && String.sub t 0 (String.length h) = h)
      file.Sys_ast.sblock in
  let patch = match spec "maintenance" with
    | Some t -> (match field t "block_qubits", field t "measure_qubits" with Some b, Some m -> Some (b, m) | _ -> None)
    | None -> None in
  let env = List.map (fun (k, v) -> (k, Sysc_box.point v)) params in
  let helper name =
    if Expand_env.is_walk name then None
    else if Expand_env.is_round_helper name || Expand_env.is_derived_helper name || Expand_windows.is_window_unit name then
      Option.bind (spec name) (fun t -> field t "qubits")
    else None in
  let qb = qubits_contracts ~region ~machine:i.lmachine ~patch ~params:env ~roots:[]
      ~footprint:(fun name -> Option.join (Hashtbl.find_opt table name))
      ~data_register:(Sysc_box.upper env (fold file.Sys_ast.ftotals.Sys_ast.t_data)) ~helper
      file.Sys_ast.gadgets file.Sys_ast.body in
  let show = function Some v -> string_of_int v | None -> "?" in
  let old name = Option.bind (spec name) (fun t -> field t "qubits") in
  let violations label printed =
    match Sysc_qubits.check ~called:qb.q_called ~from_program:qb.q_from_program printed with
    | [] -> [ Printf.sprintf "self-check on the %s values: no gadget above its callers" label ]
    | l -> List.map (fun (caller, cq, callee, q) ->
        Printf.sprintf "self-check on the %s values: VIOLATED: `%s` %d, called by `%s` %d" label callee q caller cq) l in
  List.map (fun (name, (q, why, (b : Sysc_qubits.bound))) ->
    Printf.sprintf "%-28s printed %s new %d instances %d live %s data %s ancilla %s lendable %s%s" name
      (show (old name)) q b.Sysc_qubits.instances (show b.Sysc_qubits.live) (show b.Sysc_qubits.data)
      (show b.Sysc_qubits.ancilla) (show b.Sysc_qubits.lendable)
      ((match List.find_opt (fun (u, _, _) -> u = name) qb.q_per_instance with
          | Some (_, _, w) -> Printf.sprintf "  PER INSTANCE %d" w | None -> "")
       ^ (match why with Some m -> "  AT MACHINE: " ^ m | None -> ""))) qb.q_gadgets
  @ [ "rule: " ^ (if region then "per summarised region" else "per called instance") ]
  @ [ Printf.sprintf "program live %s" (match qb.q_program_live with Ok v -> string_of_int v | Error m -> "? " ^ m) ]
  @ violations "printed" (List.filter_map (fun (name, _) -> Option.map (fun v -> (name, v)) (old name)) qb.q_gadgets)
  @ violations "new" (List.map (fun (name, (q, _, _)) -> (name, q)) qb.q_gadgets)
  @ begin
    let services = [| "gates"; "factories"; "decoders"; "classical_data_bandwidth"; "qubit_routing_bandwidth"
                    ; "ancilla_bandwidth" |] in
    let value t k = Option.value ~default:0 (field t k) in
    (* `service_window: lo .. hi ns` *)
    let window t = match field t "service_window" with
      | None -> None
      | Some lo ->
          let k = "service_window: " ^ string_of_int lo ^ " .. " in
          let n = String.length k in
          let rec find j = if j + n > String.length t then None
            else if String.sub t j n = k then begin
              let e = ref (j + n) in
              while !e < String.length t && t.[!e] >= '0' && t.[!e] <= '9' do incr e done;
              Option.map (fun hi -> (lo, hi)) (int_of_string_opt (String.sub t (j + n) (!e - j - n)))
            end else find (j + 1) in
          find 0 in
    let callee name = Option.bind (spec name) (fun t ->
        Option.map (fun (lo, hi) -> (Array.map (value t) services, lo, hi)) (window t)) in
    let blocks = match patch, Sysc_box.upper env (fold file.Sys_ast.ftotals.Sys_ast.t_data) with
      | Some (b, _), Some d when b > 0 -> (d + b - 1) / b | _ -> 0 in
    let cap = Sysc_machine.capacity i.lmachine in
    match root_services ~machine:i.lmachine ~params:env ~callee file.Sys_ast.gadgets file.Sys_ast.body with
    | Error why -> [ "root: no bound of " ^ why ]
    | Ok (peaks, units) ->
        Array.to_list (Array.mapi (fun j sv ->
          let background = blocks * (match spec "maintenance" with Some t -> value t sv | None -> 0) in
          Printf.sprintf "root %-26s program %d (%s) + background %d = %d / machine %d%s" sv peaks.(j)
            (String.concat ", " units.(j)) background (peaks.(j) + background) cap.(j)
            (if peaks.(j) + background > cap.(j) then "  ABOVE" else "")) services)
  end
