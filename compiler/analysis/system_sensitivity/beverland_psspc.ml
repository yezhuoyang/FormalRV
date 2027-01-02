(* The public PSSPC circuit transformation is separate from its aggregate
   footprint equations. Run the exact existing-syntax frame pass on the actual
   P6 program and retain a concrete inventory of the uneliminated operations. *)

open Formalrv_compile
open Qppm_ast
open Psspc_magic_states
open Psspc_synthesis

type result = {
  source : qppm_file;
  transformed : qppm_file;
  frame_report : Frame_quarters.report;
  cumulative_frame_report : Frame_quarters.report;
  frame_passes : (string * int) list;
  remaining : (string * int) list;
  delegated_sites : int;
  precondition_separations : (string * int) list;
  synthesis_sites : int;
  scoped_synthesis : bool;
  data_axis_synthesis : bool;
  ccz_synthesis : bool;
  ccz_sites : int;
  jones_sites : int;
  boundaries_by_body : (string * (string * int) list) list;
  source_expansion : (Map_inline.entry_plan * Map_inline.report) option;
  frame_exports : (string * int) list;
      (* `frame-contracts`: gadgets exporting their exit frame, its quarters *)
  frame_copies : (string * string) list; (* `frame-entries`: each copy and the gadget it conjugates *)
}

let transform ?(preconditions = []) ?(scoped_synthesis = false) ?(data_axis_synthesis = false)
    ?(ccz_synthesis = false) ?(jones_synthesis = false) ?(frame_unroll = 0) ?(frame_contracts = false)
    ?(frame_entries = false) ?(frame_loops = false) ?(frame_families = false) source =
  let diagonal, ccz_sites =
    Compile_profile.stage "PSSPC.delegate_ccz" (fun () ->
        if ccz_synthesis then delegate_ccz source else (source, 0))
  in
  let delegation = Compile_profile.stage "PSSPC.delegate_t" (fun () -> delegate_t diagonal) in
  let call_transport, ccz_helpers, normalize_jones = transport_ccz ~jones_synthesis delegation.delegated in
  let jones_sites = ref 0 in
  let report = ref Frame_quarters.empty_report and remaining = ref [] and boundaries = ref [] in
  let cumulative = ref Frame_quarters.empty_report and passes = ref [] in
  (* One body's frame pass; `frame-contracts` and `frame-entries` are Frame_contracts.across.  A copy ([copy]) is one
     pass from its entry frame, counted in no report. *)
  let body ~name ~copy ~crossing ~export ~initial p =
    Compile_profile.stage ("PSSPC.frame." ^ name) (fun () ->
        let clauses = Option.value ~default:[] (List.assoc_opt name preconditions) in
        let distinct = Frame_quarters.distinct_from_requires clauses in
        let bounds = Code_layout.facts_of_requires clauses in
        let p, n = normalize_jones ~distinct ~bounds p in
        if not copy then jones_sites := !jones_sites + n;
        let apply p =
          let piece = ref [] in
          let p, r =
            match (crossing, export) with
            | None, _ ->
                Pbc_frame.apply_generated ~distinct ~bounds ~rotation_calls:delegation.calls ~call_transport
                  ~unroll:frame_unroll ~frame_loops ~families:frame_families p
            | Some (c : Frame_contracts.crossing), Some _ ->
                Pbc_frame.apply_generated ~distinct ~bounds ~rotation_calls:delegation.calls ~call_transport
                  ~unroll:frame_unroll ~import:c.import ~export:piece ~entry:c.entry ~initial ~frame_loops
                  ~families:frame_families p
            | Some c, None ->
                (* with contracts the program keeps no final frame (it changes no record), as in the QPPM pass *)
                Pbc_frame.apply_generated ~distinct ~bounds ~rotation_calls:delegation.calls ~call_transport
                  ~unroll:frame_unroll ~discard_final_quantum:(name = "program") ~import:c.import
                  ~entry:c.entry ~initial ~frame_loops ~families:frame_families p
          in
          ((p, !piece), r)
        in
        let (p, piece), r = apply p in
        if copy then (
          Option.iter (fun e -> e := piece) export;
          p)
        else begin
          let exported = ref piece in
          (* Materialization can expose a new quarter/Pauli combination that the
       same traversal can simplify. Reuse its transport registry, including
       generated CCZ variants. Accept each further pass only on strict descent
       in the existing finite quarter inventory; an equal-count AST change is
       discarded, so this is not a claim of reaching an AST fixed point. *)
          let rec reduce p r count accepted events =
            if count = 0 then (p, r, accepted, events)
            else
              let (next, piece), next_report = apply p in
              let next_count = Pbc_frame.data_quarters next in
              if next_count < count then (
                (* a later pass's exit frame is earlier in time than the frame already exported *)
                exported := !exported @ piece;
                reduce next next_report next_count (accepted + 1) (Frame_quarters.combine events next_report))
              else (p, r, accepted, events)
          in
          let p, r, accepted, events = reduce p r (Pbc_frame.data_quarters p) 1 r in
          cumulative := Frame_quarters.combine !cumulative events;
          passes := (name, accepted) :: !passes;
          report := Frame_quarters.combine !report r;
          if r.boundaries <> [] then boundaries := (name, r.boundaries) :: !boundaries;
          let count = Pbc_frame.data_quarters p in
          if count > 0 then remaining := (name, count) :: !remaining;
          Option.iter (fun e -> e := !exported) export;
          p
        end)
  in
  let pass ~name ~copy ~crossing ~export ~initial p =
    (* each pass of the settle loop starts every count again *)
    if (not copy) && name = match delegation.delegated.gadgets with g :: _ -> g.gname | [] -> "program" then begin
      report := Frame_quarters.empty_report;
      remaining := [];
      boundaries := [];
      cumulative := Frame_quarters.empty_report;
      passes := [];
      jones_sites := 0
    end;
    body ~name ~copy ~crossing ~export ~initial p
  in
  let crossed =
    Frame_contracts.across ~contracts:frame_contracts ~entries:frame_entries
      ~gadgets:delegation.delegated.gadgets ~pass
      (List.map (fun g -> (g.gname, g.gbody)) delegation.delegated.gadgets
      @ Option.fold ~none:[] ~some:(fun b -> [ ("program", b) ]) delegation.delegated.prog_body)
  in
  let ngadgets = List.length delegation.delegated.gadgets in
  let gadgets =
    List.mapi (fun i g -> { g with gbody = List.nth crossed.bodies i }) delegation.delegated.gadgets
    @ crossed.copies
  in
  let prog_body = Option.map (fun _ -> List.nth crossed.bodies ngadgets) delegation.delegated.prog_body in
  let frame_exports = crossed.exports in
  let frame_copies = crossed.copy_of in
  let calls =
    List.fold_left
      (fun acc g -> Qppm_call_scope.Names.union acc (Qppm_call_scope.callees g.gbody))
      (Option.fold ~none:Qppm_call_scope.Names.empty ~some:Qppm_call_scope.callees prog_body)
      gadgets
  in
  let helpers =
    List.filter (fun g -> Qppm_call_scope.Names.mem g.gname calls) (delegation.helpers () @ ccz_helpers ())
  in
  (* `data_axis_synthesis`: a symbolic rotation request stays on its source data axis, for the
     compiler's own word walk (`--opt synth-rotations`), with no private kickback ancilla *)
  let transformed, synthesis_sites =
    Compile_profile.stage "PSSPC.delegate_synthesis" (fun () ->
        let kept = { source with gadgets = gadgets @ helpers; prog_body } in
        if data_axis_synthesis then (kept, 0) else delegate_synthesis ~scoped_synthesis kept)
  in
  {
    source;
    transformed;
    frame_report = !report;
    cumulative_frame_report = !cumulative;
    frame_passes = List.rev !passes;
    synthesis_sites;
    scoped_synthesis;
    data_axis_synthesis;
    ccz_synthesis;
    ccz_sites;
    jones_sites = !jones_sites;
    frame_exports;
    frame_copies;
    boundaries_by_body = List.rev !boundaries;
    remaining = List.rev !remaining;
    delegated_sites = delegation.delegated_sites;
    source_expansion = None;
    precondition_separations =
      List.filter_map
        (fun (name, clauses) ->
          let n = List.length (Frame_quarters.distinct_from_requires clauses) in
          if n = 0 then None else Some (name, n))
        preconditions;
  }

let remaining_quarters result = List.fold_left (fun n (_, k) -> n + k) 0 result.remaining

let require_eliminated result =
  let n = remaining_quarters result in
  if n > 0 then
    Error
      (Printf.sprintf
         "PSSPC Clifford elimination is incomplete: %d static data-quarter sites remain across %d bodies" n
         (List.length result.remaining))
  else Ok ()

(* Source outlining changes the implementation, not the inherited interface.
   A missing/ambiguous contract must not become an unspecified generated row. *)
let outlined_spec_lines source_lines outlines =
  let specs = Prog.spec_blocks source_lines in
  let extra =
    List.concat_map
      (fun (original, helper, formal, rank) ->
        if List.mem_assoc helper specs then failwith ("outlined specification name collision: " ^ helper);
        let inherited =
          match List.filter (fun (name, _) -> name = original) specs with
          | [ (_, lines) ] -> lines
          | _ -> failwith ("outlining requires one original specification: " ^ original)
        in
        let requirement = Progc.clause_text "requires" inherited in
        if requirement = "" then failwith ("outlining requires an explicit source precondition: " ^ original);
        let lines =
          Progc.replace_logical_clause "requires"
            ("(" ^ requirement ^ ") ∧ " ^ formal ^ " = " ^ string_of_int rank)
            inherited
        in
        "" :: ("spec " ^ helper ^ ":") :: lines)
      outlines
  in
  source_lines @ extra

let outlined_preconditions canonical_text source_lines outlines =
  let canonical = Requires.of_qppm_text canonical_text in
  (* Parse the full original define environment, then select only added helper
     rows. In particular the raw named entry must not shadow canonical program. *)
  let source = Requires.of_qppm_text (String.concat "\n" source_lines) in
  canonical
  @ List.map
      (fun (_, helper, _, _) ->
        if List.mem_assoc helper canonical then failwith ("outlined requirement collision: " ^ helper);
        match List.filter (fun (name, _) -> name = helper) source with
        | [ row ] -> row
        | _ -> failwith ("missing or ambiguous outlined requirements: " ^ helper))
      outlines

(* Reuse the ordinary source compiler, specification/resource assembler and
   parser. Only the generated bodies are transformed; authored source is never
   rewritten. Outlined source helpers retain their original full contracts;
   external synthesis helpers retain the separate unspecified-contract boundary. *)
let compile ?(scoped_synthesis = false) ?(data_axis_synthesis = false) ?(ccz_synthesis = false)
    ?(expand_qrom = false) ?(frame_unroll = 0) ?(frame_contracts = false) ?(frame_entries = false)
    ?(frame_loops = false) ?(frame_families = false) source_path =
  let expanded = Progc.load_prog source_path in
  let generated = Progc.compile_unit source_path in
  let file = Progc.elaborate ~keep_placements:true (Prog.parse_file expanded) in
  let file =
    {
      file with
      Prog.fpreamble = Prog.header_preamble (String.split_on_char '\n' (Artifact_io.read_file source_path));
    }
  in
  let program =
    match file.Prog.fprograms with
    | [ program ] -> program
    | _ -> failwith "PSSPC preparation requires exactly one program"
  in
  let source_lines = String.split_on_char '\n' expanded in
  let canonical = Qppm_parse.parse_file generated in
  let file, source_lines, source, preconditions, source_expansion =
    if not expand_qrom then (file, source_lines, canonical, Requires.of_qppm_text generated, None)
    else begin
      let plan =
        Map_inline.
          {
            entry = program.pname;
            bindings = [ ("wExp", 5); ("wMul", 5) ];
            inline =
              [
                "bvRecycled";
                "gMultiplicationRwLoaded";
                "gMultiplyAddRwLoaded";
                "gLaRwAtLoaded";
                "gLaRunwayAt";
              ];
            ranked = [ ("unaryQROMSegCoh", "d", 10) ];
          }
      in
      let normalized, report =
        Map_inline.apply ~node_limit:200000 ~entry_plan:plan ~outline_ranked:true
          ~preconditions:(Requires.of_qppm_text expanded) file
      in
      let helpers =
        List.filter
          (fun g -> not (List.exists (fun old -> old.Prog.dname = g.Prog.dname) file.fgadgets))
          normalized.fgadgets
      in
      if normalized.fgadgets <> file.fgadgets @ helpers then
        failwith "entry expansion changed a generic declaration";
      let source_lines = outlined_spec_lines source_lines report.outlined in
      (match
         Prog_check.errors (Prog_check.check_elaborated ~source:(String.concat "\n" source_lines) normalized)
       with
      | [] -> ()
      | ds -> failwith (String.concat "; " (List.map Prog_check.diag_string ds)));
      let p = List.hd normalized.fprograms in
      (* Reuse canonical generic bodies. New helpers and the changed entry each
       use ordinary P3..P6, with separate private allocation scopes. *)
      Printf.eprintf "Outlined entry: %d expanded calls, %d nodes, %d closed guards; %d helpers.\n%!"
        report.inlined_calls report.visited_nodes report.pruned_guards (List.length helpers);
      let helpers =
        List.map
          (fun (g : Prog.gadget_decl) ->
            Printf.eprintf "Compiling outlined helper %s.\n%!" g.dname;
            let body = Passes.to_ppm g.dbody in
            Printf.eprintf "Outlined helper %s P6 complete.\n%!" g.dname;
            { gname = g.dname; gparams = g.dparams; gbody = body })
          helpers
      in
      let body = Passes.to_ppm p.pbody in
      Printf.eprintf "Expanded entry P6 complete; applying PSSPC directly to compiled bodies.\n%!";
      let source =
        {
          canonical with
          gadgets = canonical.gadgets @ helpers;
          prog_body = Some body;
          prog_qubits = Some p.pqubits;
          prog_bits = Some p.precords;
        }
      in
      let preconditions = outlined_preconditions generated source_lines report.outlined in
      (normalized, source_lines, source, preconditions, Some (plan, report))
    end
  in
  (* assemble carries the named source entry's full specification under
     "program". Reuse that emitted carrier; never borrow an inlined callee's
     preconditions as new entry assumptions. *)
  let result =
    transform ~scoped_synthesis ~data_axis_synthesis ~ccz_synthesis ~frame_unroll ~frame_contracts
      ~frame_entries ~frame_loops ~frame_families ~preconditions source
  in
  let result = { result with source_expansion } in
  (* a `frame-entries` copy carries its gadget's specification: the same contract over the same formals *)
  let source_lines =
    if result.frame_copies = [] then source_lines
    else
      let specs = Prog.spec_blocks source_lines in
      source_lines
      @ List.concat_map
          (fun (copy, n) ->
            match List.assoc_opt n specs with
            | Some lines -> "" :: ("spec " ^ copy ^ ":") :: lines
            | None -> failwith ("frame-entries: no specification to carry for " ^ n))
          result.frame_copies
  in
  let gadgets =
    List.map
      (fun g -> Progc.{ qname = g.gname; qparams = g.gparams; qbody = g.gbody })
      result.transformed.gadgets
  in
  let body = Option.value ~default:Nop result.transformed.prog_body in
  if expand_qrom then
    Printf.eprintf "Outlined PSSPC transform complete; assembling final supported artifact.\n%!";
  let contents =
    Progc.assemble file source_lines gadgets body program.pqubits program.precords program.pname
  in
  if expand_qrom then
    Printf.eprintf "Outlined final artifact assembled (%d bytes); parsing readback.\n%!"
      (String.length contents);
  ignore (Qppm_parse.parse_file contents);
  if Progc.load_prog source_path <> expanded then failwith "source include closure changed";
  (result, contents)

let source_synthesis_error source =
  let source_gadgets =
    List.map (fun g -> Progc.{ qname = g.gname; qparams = g.gparams; qbody = g.gbody }) source.gadgets
  in
  let source_counts =
    Ppmc.counts_with (Progc.build_memo source_gadgets) (Option.value ~default:Nop source.prog_body)
    |> Ppmc.fold_counts
  in
  source_counts.synth_eps

(* A distinct reachable-body inventory, not a dynamic operation count. Retained
   generic declarations outside this closure never improve or worsen this row. *)
let reachable_quarters source =
  let module Names = Qppm_call_scope.Names in
  let pending = Option.fold ~none:Names.empty ~some:Qppm_call_scope.callees source.prog_body in
  let rec visit seen pending rows =
    match Names.choose_opt pending with
    | None -> List.rev rows
    | Some name -> (
        let pending = Names.remove name pending in
        if Names.mem name seen then visit seen pending rows
        else
          match List.find_opt (fun g -> g.gname = name) source.gadgets with
          | None -> failwith ("reachable PSSPC inventory has unknown callee: " ^ name)
          | Some g ->
              visit (Names.add name seen)
                (Names.union pending (Qppm_call_scope.callees g.gbody))
                ((name, Pbc_frame.data_quarters g.gbody) :: rows))
  in
  ("program", Option.fold ~none:0 ~some:Pbc_frame.data_quarters source.prog_body)
  :: visit Names.empty pending []

let report_json r =
  let frame = r.frame_report in
  let named xs = `Assoc (List.map (fun (name, n) -> (name, `Int n)) xs) in
  let expansion =
    match r.source_expansion with
    | None -> []
    | Some (plan, report) ->
        [
          ( "bounded_source_expansion",
            `Assoc
              [
                ("entry", `String plan.entry);
                ("entry_equalities", named plan.bindings);
                ( "entry_contract",
                  `String
                    "all original entry clauses and generic gadget specifications retained; bindings \
                     admitted only from unconditional literal equality clauses; callee preconditions are not \
                     new entry assumptions" );
                ("expanded_by_callee", named report.expanded_by_callee);
                ( "outlined_helpers",
                  `List
                    (List.map
                       (fun (original, helper, formal, rank) ->
                         `Assoc
                           [
                             ("original", `String original);
                             ("helper", `String helper);
                             ("rank_formal", `String formal);
                             ("rank", `Int rank);
                             ( "contract",
                               `String
                                 "original formals, widths and specification retained; rank equality added; \
                                  other formals and ambient globals remain symbolic" );
                           ])
                       report.outlined) );
                ("visited_source_nodes", `Int report.visited_nodes);
                ("pruned_closed_guards", `Int report.pruned_guards);
                ("recursive_rank_limits", named (List.map (fun (name, _, limit) -> (name, limit)) plan.ranked));
                ("reachable_static_quarters_before_psspc", named (reachable_quarters r.source));
                ("reachable_static_quarters_after_psspc", named (reachable_quarters r.transformed));
                ( "inventory_scope",
                  `String
                    "distinct main-reachable bodies from the same expanded source before and after PSSPC; \
                     not dynamic execution counts or comparable to the unexpanded 73-site declaration \
                     inventory" );
                ( "proof_boundary",
                  `String
                    "bounded existing-source expansion and finite event/allocation regressions; no Lean \
                     refinement theorem for this optional OCaml traversal, original Rust/QIR equivalence, or \
                     full PSSPC/VM certificate" );
              ] );
        ]
  in
  `Assoc
    (expansion
    @ [
        ("source", `String "https://arxiv.org/html/2211.07629v1#A4");
        ( "scope",
          `String
            "executed compile-time Clifford conjugation on generated program bodies; not full PSSPC, \
             fast-block layout, or VM admission" );
        ("existing_syntax_only", `Bool true);
        ("delegated_static_T_sites", `Int r.delegated_sites);
        ("delegated_static_symbolic_rotation_sites", `Int r.synthesis_sites);
        ("scoped_certified_synthesis", `Bool r.scoped_synthesis);
        ("data_axis_synthesis", `Bool r.data_axis_synthesis);
        ("external_ccz_four_t_synthesis", `Bool r.ccz_synthesis);
        ("delegated_static_CCZ_sites", `Int r.ccz_sites);
        ( "external_ccz_boundary",
          `String
            "three data/synthesis parity measurements and four T states per recognized CCZ, with all \
             non-Pauli synthesis on private ancillas; this is an executed protocol, not the paper's assumed \
             zero additional synthesis time or a fast-block schedule" );
        ("certified_word_source_sha256", `String Clifford_t_words.source_sha256);
        ("source_synthesis_error_expression", `String (Prog.pretty (source_synthesis_error r.source)));
        ( "synthesis_error_boundary",
          `String
            "the original source error expression remains an undischarged obligation; zero synthEps on \
             expanded primitive bodies is not an exact-rotation certificate or a proof that the retained \
             approximation/truncation budget holds" );
        ( "symbolic_synthesis_resource_contract",
          `String
            (if r.scoped_synthesis then
               "each parity branch executes the certified policy in one ordered symbolic word loop on the \
                same private ancilla; primitive resources replace opaque service estimates, and existing \
                counters conservatively add alternative items/branches; depths 0 and >32 truncate exactly as \
                the existing policy, whose source synthesis/truncation error budget remains an obligation"
             else if r.data_axis_synthesis then
               "each symbolic rotation request stays on its source data axis with its exponent, magic demand \
                and local ancilla/record endpoints; the compiler's synth-rotations pass walks the certified \
                word there"
             else
               "each exclusive parity branch retains the original exponent, magic demand and local \
                ancilla/record endpoints; the existing counter conservatively adds both branches; no \
                concrete synthesis word or service is supplied") );
        ("declared_precondition_separations", named r.precondition_separations);
        ( "frame_pass_policy",
          `String
            "one initial pass per body, then accept another existing pass only when its static quarter count \
             strictly decreases; equal-count AST changes are discarded, so this is not an AST fixed-point \
             claim" );
        ("accepted_frame_passes_by_body", named r.frame_passes);
        ( "frame_report_scope",
          `String
            "top-level frame event counts and boundary inventories describe the final accepted pass of each \
             body; cumulative_frame_events separately counts all accepted passes, potentially revisiting the \
             same source quarter" );
        ( "cumulative_frame_events",
          named
            [
              ("absorbed_static_quarters", r.cumulative_frame_report.absorbed);
              ("materialized_static_quarters", r.cumulative_frame_report.materialized);
              ("cancelled_static_quarters", r.cumulative_frame_report.cancelled);
              ("conjugated_measurements", r.cumulative_frame_report.conjugated_measurements);
              ("signed_measurements", r.cumulative_frame_report.signed_measurements);
            ] );
        ("absorbed_static_quarters", `Int frame.absorbed);
        ("materialized_static_quarters", `Int frame.materialized);
        ("cancelled_static_quarters", `Int frame.cancelled);
        ( "quarter_reduction_semantics",
          `String
            "cancelled_static_quarters counts eliminated quarter capsules, including same-axis pairs \
             replaced by a retained Pauli frame; it is not a claim that every eliminated capsule pair is the \
             identity" );
        ("conjugated_measurements", `Int frame.conjugated_measurements);
        ("signed_measurements", `Int frame.signed_measurements);
        ("materialization_boundaries", named frame.boundaries);
        ( "materialization_boundaries_by_body",
          `Assoc (List.map (fun (body, rows) -> (body, named rows)) r.boundaries_by_body) );
        ("remaining_static_data_quarters", `Int (remaining_quarters r));
        ("remaining_by_body", named r.remaining);
        ("frame_contract_exports", named r.frame_exports);
      ]
    (* `--frame-families`: only when a family or a selection formed, so a default report is unchanged *)
    @ (let c = r.cumulative_frame_report in
       if c.families + c.selections + c.splits = 0 then []
       else
         [
           ("frame_families", `Int c.families);
           ("frame_selections", `Int c.selections);
           ("frame_split_reads", `Int c.splits);
         ])
    @ [
        ( "frame_entry_copies",
          `List (List.map (fun (c, n) -> `Assoc [ ("copy", `String c); ("of", `String n) ]) r.frame_copies) );
        ( "strict_elimination",
          match require_eliminated r with Ok () -> `String "complete" | Error message -> `String message );
        ( "proof_boundary",
          `String
            "shared signed Pauli algebra and regression tests; FrameConjugation.lean proves matrix rules, \
             not this OCaml traversal" );
        ( "open_work",
          `List
            (List.map
               (fun s -> `String s)
               [
                 "conditional/noncommuting runtime frames and recursive/parametric boundary transport";
                 (if r.scoped_synthesis && r.ccz_synthesis then
                    "physical synthesis services and explicit two-tile PSSPC layout/surgery realization"
                  else if r.scoped_synthesis then
                    "external CCZ synthesis, physical services and explicit two-tile PSSPC layout/surgery \
                     realization"
                  else
                    "concrete external synthesis words/services, external CCZ synthesis and explicit \
                     two-tile PSSPC layout/surgery realization");
                 "unpublished original Rust/QIR trace and algorithm parameters, not invented by this \
                  transformation";
                 "decoder, reaction, routing and data-transfer service inputs absent from the selected \
                  published hardware point";
               ]) );
      ])
