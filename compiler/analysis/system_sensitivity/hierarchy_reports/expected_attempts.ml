(* Expected attempts, and the expected time, at every row of a paper's runtime table.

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

   A paper's stage specifications, its installed reports (Installed_reports) and
   its published rates (Shot_count, by the specification's paper) are all that
   is read. *)

open Walk_costs
open Report_files
open Yojson.Safe.Util

(* What every row of a paper shares: its rates, the .qppm's counts, and the program's logical qubits. *)
type program = {
  rates : Shot_count.rates;
  measurements : Z.t;
  ccz : Z.t;
  t : Z.t;
  register : (string * int) list;
  ancilla_code : string;
  round_ns : Q.t;
}

let not_established fields = `Assoc (("status", text "NOT_ESTABLISHED") :: fields)
let with_fields more = function `Assoc fields -> `Assoc (fields @ more) | other -> other

(* A row: Λ over the .qppm's counts and the program's qubits for [runtime_ns]; [fresh]: the lifetimes of the
   fresh PPM qubits. *)
let timed_row p ~fresh runtime_ns =
  let exposure =
    Shot_count.of_schedule p.rates ~register:p.register
      ~round:(fun _ -> p.round_ns)
      ~attempt_ns:runtime_ns ~ancilla_ns:fresh ~ancilla_code:p.ancilla_code ~measurements:p.measurements
      ~ccz:p.ccz ~t:p.t
  in
  match Shot_count.json p.rates ~attempt_ns:runtime_ns exposure with
  | `Assoc fields ->
      let runtime = ("runtime", Gap_attribution.quantity runtime_ns) in
      `Assoc (Success_hierarchy.proved_or_conditional p.rates (runtime :: fields))
  | other -> other

(* The row of a stage's installed report. *)
let stage_row p ~stem ?(fresh = fun _ -> Q.zero) = function
  | Error why -> not_established [ ("blocker", text why) ]
  | Ok report -> (
      let fresh = fresh report in
      match Installed_reports.result_ns report "runtime" with
      | Some runtime_ns -> timed_row p ~fresh runtime_ns
      | None -> refuse (stem ^ ": a report without a runtime"))

let ppm_lifetimes ~stem report =
  match Installed_reports.result_ns report "local_wire_lifetime" with
  | Some ns -> ns
  | None -> refuse (stem ^ ".qppm: the report records no local-wire lifetime; check the stage again")

(* The System row, from the installed strict report or, when [given], from a runtime and its source. *)
let system_row p ~root ~stem given =
  match given with
  | Some (runtime_ns, source) ->
      with_fields [ ("runtime_source", text source) ] (timed_row p ~fresh:Q.zero runtime_ns)
  | None -> (
      match Installed_reports.system_runtime root stem with
      | Error why -> not_established why
      | Ok (runtime_ns, path) -> with_fields [ ("report", text path) ] (timed_row p ~fresh:Q.zero runtime_ns))

(* The code cycle of the paper: the QEC stage's service for one syndrome round. *)
let code_cycle ~stem (qec : Installed_reports.stage) =
  let path = Filename.concat (Filename.dirname qec.spec_path) qec.spec.services_path in
  let services = Runtime_spec.parse_services (Artifact_io.read_file path) in
  match List.find_opt (fun (s : Runtime_spec.service) -> s.sname = "syndrome_round") services.services with
  | Some service -> service.duration_ns
  | None -> refuse (stem ^ ": the QEC services have no syndrome_round")

let source_census ~stem (prog : Installed_reports.stage) =
  match prog.report with
  | Error blocker -> refuse (stem ^ ".prog: the Toffoli census needs the program report: " ^ blocker)
  | Ok report -> (
      match report |> member "detail" |> member "coverage" |> member "toffolis_in_source_census" with
      | `String census -> Z.of_string census
      | _ -> refuse (stem ^ ".prog: the report records no source Toffoli census"))

(** A paper's name and its account. [system_runtime], when given, is a System runtime from elsewhere than the
    installed strict report, with its source: the System row is computed from it by the same rule as every
    row, and names the source. *)
let of_stem ?system_runtime root stem =
  let prog = Installed_reports.stage root stem "prog" in
  let qppm = Installed_reports.stage root stem "qppm" in
  let qec = Installed_reports.stage root stem "qec" in
  if qppm.spec.inputs <> qec.spec.inputs || qppm.spec.specialize <> qec.spec.specialize then
    refuse (stem ^ ": the PPM and QEC stages read different inputs");
  let paper = Stage_inputs.paper_of qec.spec in
  let rates = Shot_count.of_paper paper in
  let _, (point, arrays, unknown_tables) = Stage_inputs.spec_inputs ~reserve:false root qppm.spec in
  let round_ns = code_cycle ~stem qec in
  let qec_file = Qec_text_input.parse qec.program in
  let printed, (measurements, ccz, t, plain_t, requests) =
    Shot_count.printed_counts
      ~free_table_indices:(List.mem "free-table-indices" qppm.spec.walk)
      ~point ~arrays ~unknown_tables (Qppm_parse.parse_file qppm.program)
  in
  let census = source_census ~stem prog in
  (try Shot_count.toffoli_states rates ~census ~ccz ~plain_t
   with Invalid_argument why -> refuse (stem ^ ": " ^ why));
  let rates = Shot_count.at_point rates ~requests in
  let register = Shot_count.register ~point qec_file in
  let ancilla_code = Shot_count.ancilla_code qec_file in
  let program = { rates; measurements; ccz; t; register; ancilla_code; round_ns } in
  let system = system_row program ~root ~stem system_runtime in
  let model_path = stem ^ ".success" in
  let model =
    let path = Filename.concat root model_path in
    if Sys.file_exists path then Some (Runtime_spec.parse_success (Artifact_io.read_file path)) else None
  in
  let exposure : Shot_count.exposure = { block_rounds = []; measurements; ccz_states = ccz; t_states = t } in
  let hierarchy = Success_hierarchy.rows ~stem ~rates ~requests ~exposure model in
  let rows =
    [
      ("program", stage_row program ~stem prog.report);
      ("ppm", stage_row program ~stem ~fresh:(ppm_lifetimes ~stem) qppm.report);
      ("qec", stage_row program ~stem qec.report);
      ("system", system);
    ]
  in
  ( paper,
    `Assoc
      [
        ("stem", text stem);
        ("rates", text rates.source);
        ("event", text rates.event);
        ("round_ns", Gap_attribution.quantity round_ns);
        ("register", `Assoc (List.map (fun (code, n) -> (code, `Int n)) register));
        ("ancilla_code", text ancilla_code);
        ("printed_qppm_counts", printed);
        ("source_toffoli_census", text (Z.to_string census));
        ("toffoli_construction", text (Shot_count.toffoli_construction rates));
        ("success_model", if model = None then `Null else text model_path);
        ("success_hierarchy", `List hierarchy);
        ("rows", `Assoc rows);
        ("reports", `Assoc (Installed_reports.receipts root stem));
      ] )

let scope =
  "The shot count is proved at the .qppm layer: its printed shots line E[N] <= 1/(exp(-Λ)·b), with Λ over \
   its own locations at the paper's published rates (its printed counts N_L and N_T, and its idle locations \
   N_I = V, one logical carrier for one round). The layers below are assumed to realise these rates and \
   supply only time: each row's V is every logical qubit of the program for the row's runtime, in rounds of \
   the paper's code cycle, and on the PPM row also every fresh PPM qubit for its lifetime in the row's \
   certificate. A row's expected time is its attempts times its runtime. Conditional on the rates."

(** Writes the accounts of the papers at [stems]. [given]: the System runtimes given by hand, by stem. *)
let save ~root ~output ~given stems =
  Report_files.save output
    (`Assoc
       [
         ("schema", text "expected-attempts-v2");
         ("producing_executable_md5", text (producing_executable_md5 ()));
         ("source_revision", text (git_head root));
         ("scope", text scope);
         ( "papers",
           `Assoc (List.map (fun stem -> of_stem ?system_runtime:(List.assoc_opt stem given) root stem) stems)
         );
       ]);
  Printf.eprintf "Expected attempts saved to %s\n%!" output
