(* The expected number of attempts of a stored point, layer by layer. *)

open Formalrv_compile
open Walk_costs
open Hierarchy_inputs

(* Expected attempts, and the expected time, at every row of a paper's runtime
   table.

   The shot count is proved at the .qppm layer. The .qppm prints its shots
   line, E[N] <= 1/(exp(-Λ)·b), with Λ over its own locations at the paper's
   published rates (Shot_count): its printed counts N_L and N_T, and its idle
   locations N_I = V, one logical carrier for one round. The layers below are
   assumed to realise these rates; they supply only the time of an attempt. A
   .qppm has no time, so each row supplies V from its own runtime: every logical
   qubit of the program (the blocks the QEC program assigns them to, each at its
   code's rate) for the row's runtime, in rounds of the paper's code cycle (the
   QEC services' syndrome_round). On the PPM row, the .qppm's own schedule, the
   fresh PPM qubits are charged too, for their lifetimes in its certificate;
   below it their realisation changes and they are not charged. A row's
   expected time is its attempts times its runtime. A layer whose report is
   missing or not established gives that row as not established, with the
   report's blocker, as the System row does; the rows above it still stand.

   A paper is named by its runtime stem FormalRV/Audit/<Paper>/Resource/Runtime/<stem>:
   its stage specifications, its installed reports
   (Resource/Reports/HierarchicalRuntime/<stem>.<layer>.json) and its published
   rates (Shot_count, by the specification's paper) are all that is read. *)

let report_path_of stem layer =
  Filename.concat
    (Filename.concat (Filename.dirname (Filename.dirname stem)) "Reports/HierarchicalRuntime")
    (Filename.basename stem ^ "." ^ layer ^ ".json")

(* A stage's specification, its installed report and its program text. The
   report is [Ok] when it is established for this very program, [Error] with
   its blocker when it is missing or not established (that row of the table is
   then not established); a report made for another program is refused. *)
let installed_stage root stem layer =
  let open Yojson.Safe.Util in
  let name = Filename.basename stem ^ "." ^ layer in
  let spec_path = Filename.concat root (stem ^ "." ^ layer ^ ".runtime") in
  let spec = Runtime_spec.parse_spec (Artifact_io.read_file spec_path) in
  let path = Filename.concat root (report_path_of stem layer) in
  let text =
    match spec.layer with
    | Runtime_spec.Prog -> Progc.load_prog (Filename.concat root spec.program)
    | _ -> Artifact_io.read_file (Filename.concat root spec.program)
  in
  (* The report, or why the row has none: a stage whose runtime is not
     established blocks only its own row. *)
  let report =
    if not (Sys.file_exists path) then Error "no installed report"
    else
      let report = Yojson.Safe.from_file path in
      if report |> member "status" |> to_string <> "ESTABLISHED" then
        Error (match report |> member "blocker" with `String b -> b | _ -> "the report is not established")
      else begin
        if report |> member "program_md5" |> to_string <> lf_md5 text then
          refuse (name ^ ": the report was made for another program");
        Ok report
      end
  in
  (spec_path, spec, report, text)

(* An exact quantity of a report's result, if it has one. *)
let result_ns report key =
  let open Yojson.Safe.Util in
  match report |> member "result" |> member key with
  | `Null -> None
  | q -> Some (q |> member "exact_ns" |> to_string |> Q.of_string)

let receipt root path =
  `Assoc [ ("path", text path); ("md5", text (lf_md5 (Artifact_io.read_file (Filename.concat root path)))) ]

(* [system_runtime], when given, is a System runtime from elsewhere than the
   installed strict report, with its source: the System row is computed from it
   by the same rule as every row, and names the source. *)
let expected_attempts ?system_runtime root stem =
  let open Yojson.Safe.Util in
  let _, _, prog_report, _ = installed_stage root stem "prog"
  and _, qppm_spec, qppm_report, qppm_text = installed_stage root stem "qppm"
  and qec_spec_path, qec_spec, qec_report, qec_text = installed_stage root stem "qec" in
  if qppm_spec.inputs <> qec_spec.inputs || qppm_spec.specialize <> qec_spec.specialize then
    refuse (stem ^ ": the PPM and QEC stages read different inputs");
  let paper = paper_of qec_spec in
  let r = Shot_count.of_paper paper in
  let _, (point, arrays, unknown_tables) = spec_inputs ~reserve:false root qppm_spec in
  let services =
    Runtime_spec.parse_services
      (Artifact_io.read_file (Filename.concat (Filename.dirname qec_spec_path) qec_spec.services_path))
  in
  let round_ns =
    match List.find_opt (fun (s : Runtime_spec.service) -> s.sname = "syndrome_round") services.services with
    | Some s -> s.duration_ns
    | None -> refuse (stem ^ ": the QEC services have no syndrome_round")
  in
  let runtime report =
    match result_ns report "runtime" with
    | Some q -> q
    | None -> refuse (stem ^ ": a report without a runtime")
  in
  let ppm_life report =
    match result_ns report "local_wire_lifetime" with
    | Some q -> q
    | None -> refuse (stem ^ ".qppm: the report records no local-wire lifetime; check the stage again")
  in
  let qec = Qec_text_input.parse qec_text in
  let printed, (m, ccz, t, plain_t, requests) =
    Shot_count.printed_counts
      ~free_table_indices:(List.mem "free-table-indices" qppm_spec.walk)
      ~point ~arrays ~unknown_tables (Qppm_parse.parse_file qppm_text)
  in
  let census =
    match prog_report with
    | Error blocker -> refuse (stem ^ ".prog: the Toffoli census needs the program report: " ^ blocker)
    | Ok report -> (
        match report |> member "detail" |> member "coverage" |> member "toffolis_in_source_census" with
        | `String c -> Z.of_string c
        | _ -> refuse (stem ^ ".prog: the report records no source Toffoli census"))
  in
  (try Shot_count.toffoli_states r ~census ~ccz ~plain_t with Invalid_argument e -> refuse (stem ^ ": " ^ e));
  let r = Shot_count.at_point r ~requests in
  (* A row that rests on the source success is established when that success
     is proved, and conditional on the paper's own value when it is not. *)
  let ours fields =
    match r.assumed_source with
    | None -> ("status", text "ESTABLISHED") :: fields
    | Some why -> ("status", text "CONDITIONAL") :: ("conditional_on", text why) :: fields
  in
  let register = Shot_count.register ~point qec and ancilla_code = Shot_count.ancilla_code qec in
  (* Λ at a row: the .qppm's counts, and the program's qubits for the row's runtime. *)
  let timed_row ~fresh runtime_ns =
    match
      Shot_count.json r ~attempt_ns:runtime_ns
        (Shot_count.of_schedule r ~register
           ~round:(fun _ -> round_ns)
           ~attempt_ns:runtime_ns ~ancilla_ns:fresh ~ancilla_code ~measurements:m ~ccz ~t)
    with
    | `Assoc xs -> `Assoc (ours (("runtime", Gap_attribution.quantity runtime_ns) :: xs))
    | j -> j
  in
  let row ?(fresh = fun _ -> Q.zero) report =
    match report with
    | Error why -> `Assoc [ ("status", text "NOT_ESTABLISHED"); ("blocker", text why) ]
    | Ok report -> timed_row ~fresh:(fresh report) (runtime report)
  in
  let system_path = report_path_of stem "system" in
  let system =
    match system_runtime with
    | Some (ns, source) -> (
        match timed_row ~fresh:Q.zero ns with
        | `Assoc xs -> `Assoc (xs @ [ ("runtime_source", text source) ])
        | j -> j)
    | None -> (
        if not (Sys.file_exists (Filename.concat root system_path)) then
          `Assoc [ ("status", text "NOT_ESTABLISHED"); ("blocker", text "no System report") ]
        else
          let report = Yojson.Safe.from_file (Filename.concat root system_path) in
          if report |> member "status" |> to_string <> "ESTABLISHED" then
            `Assoc
              [
                ("status", text "NOT_ESTABLISHED");
                ("report", text system_path);
                ( "blocker",
                  match report |> member "blocker" with `String b -> text b | _ -> text "not established" );
              ]
          else
            match
              timed_row ~fresh:Q.zero
                (Q.of_string (report |> member "result" |> member "runtime_ns" |> to_string))
            with
            | `Assoc xs -> `Assoc (xs @ [ ("report", text system_path) ])
            | j -> j)
  in
  (* The success hierarchy, one change per row: the paper's estimate; its own
     locations, rates and factors in this bound's form; the proved source success
     in place of its factors; less the synthesis error; the .qppm's logical
     measurements and states in place of its counted locations; then idle
     locations over each row's runtime (the rows above). *)
  let model =
    let path = Filename.concat root (stem ^ ".success") in
    if Sys.file_exists path then Some (Runtime_spec.parse_success (Artifact_io.read_file path)) else None
  in
  let budget (l : Runtime_spec.located) = Q.mul l.count (Q.div l.rate (Q.sub Q.one l.rate)) in
  let authors_idle, authors_other, authors_factor, authors_attempt =
    match model with
    | None -> (Q.zero, Q.zero, None, None)
    | Some md ->
        ( (match md.idle with Some l -> budget l | None -> Q.zero),
          List.fold_left (fun a l -> Q.add a (budget l)) Q.zero md.locations,
          (if md.idle = None && md.locations = [] && md.factors = [] then None
           else Some (List.fold_left (fun a (f : Runtime_spec.cited) -> Q.mul a f.value) Q.one md.factors)),
          Option.map (fun (c : Runtime_spec.cited) -> c.value) md.attempt_ns )
  in
  let counted_exposure : Shot_count.exposure =
    { block_rounds = []; measurements = m; ccz_states = ccz; t_states = t }
  in
  let counted = Shot_count.budget r counted_exposure in
  (* Each row's Λ by source, so every gap can be traced to the locations that open it. *)
  let term label value = `Assoc [ ("kind", text label); ("lambda", `Float (Q.to_float value)) ] in
  let idle_terms = if Q.sign authors_idle > 0 then [ term "paper's idle exposure" authors_idle ] else [] in
  let authors_terms =
    idle_terms @ if Q.sign authors_other > 0 then [ term "paper's other locations" authors_other ] else []
  in
  let counted_terms =
    List.map
      (fun (label, n, rate) ->
        term (".qppm " ^ label) (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate))))
      (Shot_count.terms r counted_exposure)
  in
  let with_terms terms fields = ("lambda_terms", `List terms) :: fields in
  let step id change fields = `Assoc (("row", text id) :: ("change", text change) :: fields) in
  let stated fields = ("status", text "ESTABLISHED") :: fields in
  let not_stated = [ ("status", text "NOT_STATED") ] in
  let hierarchy =
    [
      step "paper" "the paper's estimate"
        (match model with
        | Some { reported = Some p; _ } ->
            stated (Shot_count.attempts_fields ?attempt_ns:authors_attempt ~lambda:Q.zero ~bound:p.value ())
        | _ -> not_stated);
      step "paper_formula" "the paper's own formula, recomputed from its stated inputs"
        (match model with
        | Some ({ reported = Some p; _ } as md) ->
            let raw, printed = Runtime_spec.paper_success md in
            if not (Q.equal printed p.value) then
              refuse
                (Printf.sprintf
                   "%s: the paper's formula gives %s (%.9g before its rounding), not its reported %s" stem
                   (Q.to_string printed) raw (Q.to_string p.value));
            ("reproduced_exactly", `Bool true)
            :: ("before_the_paper_rounding", `Float raw)
            :: stated
                 (Shot_count.attempts_fields ?attempt_ns:authors_attempt ~lambda:Q.zero ~bound:printed ())
        | _ -> not_stated);
      step "authors" "the paper's locations, rates and factors, in this bound's form"
        (match authors_factor with
        | Some f ->
            with_terms authors_terms
              (stated
                 (Shot_count.attempts_fields ?attempt_ns:authors_attempt
                    ~lambda:(Q.add authors_idle authors_other) ~bound:f ()))
        | None -> not_stated);
      step "source"
        (match r.assumed_source with
        | None -> "the proved source success, for the paper's factors"
        | Some _ -> "the paper's own source success (not proved), for the paper's factors")
        (with_terms authors_terms
           (ours
              (Shot_count.attempts_fields ?attempt_ns:authors_attempt
                 ~lambda:(Q.add authors_idle authors_other) ~bound:r.source_success ())));
      step "synthesis" "less the synthesis (approximation) error"
        (with_terms authors_terms
           (ours
              (("synthesis_error", `String (Q.to_string r.synthesis_error))
               ::
               (match r.per_request_error with
               | None -> []
               | Some e ->
                   [
                     ( "synthesis_error_rule",
                       text
                         (Printf.sprintf
                            "%s per synthesized rotation request (CliffordTSpec.ctEps_le) times the .qppm's \
                             %s requests at the point"
                            (Q.to_string e) (Z.to_string requests)) );
                   ])
              @ Shot_count.attempts_fields ?attempt_ns:authors_attempt
                  ~lambda:(Q.add authors_idle authors_other) ~bound:r.bound ())));
      step "qppm_counts" "the .qppm's logical measurements and states, for the paper's counted locations"
        (with_terms (idle_terms @ counted_terms)
           (ours
              (Shot_count.attempts_fields ?attempt_ns:authors_attempt ~lambda:(Q.add authors_idle counted)
                 ~bound:r.bound ())));
    ]
  in
  ( paper,
    `Assoc
      [
        ("stem", text stem);
        ("rates", text r.source);
        ("event", text r.event);
        ("round_ns", Gap_attribution.quantity round_ns);
        ("register", `Assoc (List.map (fun (c, n) -> (c, `Int n)) register));
        ("ancilla_code", text ancilla_code);
        ("printed_qppm_counts", printed);
        ("source_toffoli_census", `String (Z.to_string census));
        ("toffoli_construction", text (Shot_count.toffoli_construction r));
        ("success_model", match model with Some _ -> text (stem ^ ".success") | None -> `Null);
        ("success_hierarchy", `List hierarchy);
        ( "rows",
          `Assoc
            [
              ("program", row prog_report);
              ("ppm", row ~fresh:ppm_life qppm_report);
              ("qec", row qec_report);
              ("system", system);
            ] );
        ( "reports",
          `Assoc
            (List.filter_map
               (fun layer ->
                 let path = report_path_of stem layer in
                 if Sys.file_exists (Filename.concat root path) then Some (layer, receipt root path) else None)
               [ "prog"; "qppm"; "qec" ]) );
      ] )
