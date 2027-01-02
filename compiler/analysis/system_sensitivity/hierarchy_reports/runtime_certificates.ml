(* The runtime certificate of one stage.

   A written runtime specification of a program stage (Resource/Runtime/<stage>.runtime) is checked against its
   services by a start-time certificate of the whole stage.  `generate` proposes the certificate and writes it;
   `check` reads it, re-extracts every unit from the stage and checks every schedule, and judges the written
   bound; `both` does one after the other over one plan.  The rules checked are those of the Lean module
   FormalRV.Resource.Runtime. *)

open Walk_costs
open Runtime_run

let finding (result : Layer_runtime.result) ~walk ~coverage ~engine =
  { Runtime_report.ticks = result.ticks; local_ticks = result.local_ticks; walk; coverage; engine }

(* The check of a generated certificate beside its generation: every certificate the check took must be the
   stored one. *)
let checked_beside run (checker : Unit_forms.t) outcome =
  let checked = match outcome with Ok checked -> checked | Error e -> raise e in
  let stored = Runtime_store.load run.certificate in
  Hashtbl.iter
    (fun unit schedule ->
      if Hashtbl.find_opt stored unit <> Some schedule then
        refuse "the check beside the generation took a certificate other than the stored one")
    checker.certificates;
  Longest_path.load checker run.certificate;
  (checker, checked, [ ("check_beside_generation", `Bool true) ])

(* The check of the stored certificate over the generation's plan, with a fresh checker. *)
let checked_after run plan =
  let started = Sys.time () in
  let checker = Frame_checks.checker_of run.walk in
  Longest_path.load checker run.certificate;
  let checked = Longest_path.run checker plan in
  (checker, checked, [ ("walk_cpu_seconds", `Float (Sys.time () -. started)) ])

(* `both`: the certificate is stored, then checked, and the report is the check's. *)
let store_and_check run ~path ~seconds ~coverage (generated : Layer_runtime.result) =
  Longest_path.save run.walk run.certificate;
  let runtime = time run (Z.of_int generated.ticks) in
  Printf.eprintf "%s: %s ns (%.6f h)\n%!"
    (Runtime_report.title ~mode:"generate" run)
    (Q.to_string runtime) (Runtime_report.hours runtime);
  let checker, (ticks, counts), walked =
    match run.walk.beside_check with
    | Some (checker, outcome) -> checked_beside run checker outcome
    | None -> checked_after run generated.plan
  in
  if ticks <> generated.ticks then
    refuse (Printf.sprintf "the checked certificate takes %d ticks, the generated %d" ticks generated.ticks);
  let _, local_ticks = Unit_forms.split_local counts in
  if not (Z.equal local_ticks generated.local_ticks) then
    refuse "the checked certificate gives other local-wire lifetimes";
  let generation =
    [
      ("cpu_seconds", `Float seconds);
      ("certificate_md5", Report_files.text (Report_files.file_md5 run.certificate));
      ("runtime", Gap_attribution.quantity runtime);
      ("engine", generated.json);
    ]
  in
  let engine = Layer_runtime.summary checker walked in
  Runtime_report.write run ~path ~mode:"check" ~seconds:(Runtime_run.seconds run)
    ~extra:[ ("generation", `Assoc generation) ]
    (finding generated ~walk:checker ~coverage ~engine)

(** Runs [mode] on a specification and writes its report; whether the stage could be walked. *)
let report ~mode ~spec_path ~root ~report_path:path ~certificate =
  let run = Runtime_run.read ~mode ~root ~spec_path ~certificate in
  match Covered_walk.of_run run with
  | exception (Walk_costs.Refused reason | Invalid_argument reason | Failure reason) ->
      Runtime_report.not_established run ~path reason;
      false
  | result, coverage ->
      let seconds = Runtime_run.seconds run in
      if mode = "both" then store_and_check run ~path ~seconds ~coverage result
      else begin
        if mode = "generate" then Longest_path.save run.walk certificate;
        Runtime_report.write run ~path ~mode ~seconds
          (finding result ~walk:run.walk ~coverage ~engine:result.json)
      end;
      true
