(* export_hierarchy: the runtime of a stage at each program layer, with its certificate, and what follows from
   the installed reports (library hierarchy_reports). *)
open Formalrv_compile
open Hierarchy_reports

let () = Refusal.report_uncaught "export_hierarchy"

let usage =
  "usage: export_hierarchy --hrs (generate|check|both|settle|pin) STAGE.runtime ROOT REPORT.json CERT\n\
  \       export_hierarchy --hrs (busy|count) CERT.plan\n\
  \       export_hierarchy --expected-attempts ROOT OUTPUT.json [--system-runtime STEM NS SOURCE] \
   RUNTIME_STEM...\n\
  \       export_hierarchy --state-counts ARTIFACT INPUTS\n\
  \       export_hierarchy --context-counts ARTIFACT.qec INPUTS"

(* `--system-runtime STEM NS SOURCE` gives STEM's System row a runtime and its source; the other words are stems. *)
let rec stems_and_runtimes stems given = function
  | "--system-runtime" :: stem :: ns :: source :: rest ->
      stems_and_runtimes stems ((stem, (Q.of_string ns, source)) :: given) rest
  | stem :: rest -> stems_and_runtimes (stem :: stems) given rest
  | [] -> (List.rev stems, given)

let () =
  (* SYSC_MEMPROF=FILE[:RATE]: what holds the memory (diagnostics only; Compile_profile.memprof_live) *)
  Compile_profile.memprof_live ();
  match List.tl (Array.to_list Sys.argv) with
  | [ "--hrs"; "busy"; plan ] -> Plan_busy_time.print plan
  | [ "--hrs"; "count"; plan ] -> Plan_applications.print plan
  | [ "--hrs"; "settle"; spec_path; root; report_path; certificate ] ->
      Settled_bound.settle ~spec_path ~root ~report_path ~certificate
  | [ "--hrs"; "pin"; spec_path; root; report_path; certificate ] ->
      Settled_bound.pin ~spec_path ~root ~report_path ~certificate
  | [ "--hrs"; mode; spec_path; root; report_path; certificate ] ->
      if not (Runtime_certificates.report ~mode ~spec_path ~root ~report_path ~certificate) then exit 2
  | [ "--state-counts"; artifact; inputs ] -> Stage_counts.print_states artifact ~inputs
  | [ "--context-counts"; artifact; inputs ] -> Stage_counts.print_contexts artifact ~inputs
  | "--expected-attempts" :: root :: output :: rest ->
      let stems, given = stems_and_runtimes [] [] rest in
      Expected_attempts.save ~root ~output ~given stems
  | _ ->
      prerr_endline usage;
      exit 2
