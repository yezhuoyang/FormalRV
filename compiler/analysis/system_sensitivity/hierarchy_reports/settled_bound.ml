(* A bound written after a check: the walk, which takes hours, is not repeated. *)

open Walk_costs
open Report_files
open Yojson.Safe.Util

let quantity = Gap_attribution.quantity

(* the check report at [path]; [what] needs one *)
let check_report path ~what =
  let report = Yojson.Safe.from_string (Artifact_io.read_file path) in
  if report |> member "mode" |> to_string <> "check" then refuse (what ^ " needs a check report");
  report

let runtime_text report = report |> member "result" |> member "runtime" |> member "exact_ns" |> to_string

(* The program, inputs, services and certificate must be the ones the check read. *)
let require_unchanged report ~spec_path ~root ~certificate =
  List.iter
    (fun artifact ->
      let path = artifact |> member "path" |> to_string in
      if path <> spec_path then begin
        let recorded = artifact |> member "joined_bytes_md5" |> to_string in
        if recorded <> file_md5 (Filename.concat root path) then
          refuse ("settle: " ^ path ^ " changed since the check")
      end)
    (report |> member "artifacts" |> to_list);
  let recorded = report |> member "certificate" |> member "md5" |> to_string in
  if file_md5 certificate <> recorded then refuse "settle: the certificate changed since the check"

let meaning =
  "the written bound was compared with the checked runtime after the check; the program, inputs, services \
   and certificate are the ones the check read"

(** Compares the written bound with the runtime of a check report, and rewrites the report with the verdict.
*)
let settle ~spec_path ~root ~report_path ~certificate =
  let report = check_report report_path ~what:"settle" in
  let spec_text = Artifact_io.read_file spec_path in
  let spec = Runtime_spec.parse_spec spec_text in
  require_unchanged report ~spec_path ~root ~certificate;
  let runtime = Q.of_string (runtime_text report) in
  let within = Q.leq runtime spec.bound_ns in
  let status = if within then "ESTABLISHED" else "NOT_ESTABLISHED" in
  let result =
    [
      ("runtime", quantity runtime);
      ("within_written_bound", `Bool within);
      ("slack", quantity (Q.sub spec.bound_ns runtime));
    ]
    @
    match report |> member "result" |> member "local_wire_lifetime" with
    | `Null -> []
    | lifetime -> [ ("local_wire_lifetime", lifetime) ]
  in
  let replace name value fields = (name, value) :: List.remove_assoc name fields in
  let specification =
    replace "bound" (quantity spec.bound_ns) (to_assoc (report |> member "written_specification"))
  in
  let settled =
    [
      ("check_report_md5", text (file_md5 report_path));
      ("spec_md5", text (md5 spec_text));
      ("source_revision", text (git_head root));
      ("meaning", text meaning);
    ]
  in
  to_assoc report
  |> replace "status" (text status)
  |> replace "result" (`Assoc result)
  |> replace "written_specification" (`Assoc specification)
  |> replace "failures" (strings (if within then [] else [ "the longest path exceeds the written bound" ]))
  |> replace "settled" (`Assoc settled)
  |> List.rev
  |> fun fields ->
  save report_path (`Assoc fields);
  Printf.eprintf "settle %s: %s ns against %s ns: %s\n%!" spec.rlabel (Q.to_string runtime)
    (Q.to_string spec.bound_ns) status

(** Writes a check report's runtime as the stage's bound, then settles the report against it: the tightest
    bound the check supports. *)
let pin ~spec_path ~root ~report_path ~certificate =
  let runtime = runtime_text (check_report report_path ~what:"pin") in
  if not (String.for_all (fun c -> c >= '0' && c <= '9') runtime) then
    refuse ("pin: a runtime that is not whole ns: " ^ runtime);
  let without_returns content = String.concat "" (String.split_on_char '\r' content) in
  let lines = String.split_on_char '\n' (without_returns (Artifact_io.read_file spec_path)) in
  let states_bound line =
    match String.split_on_char ' ' (String.trim line) with "bound" :: _ -> true | _ -> false
  in
  if List.length (List.filter states_bound lines) <> 1 then
    refuse "pin: the spec needs exactly one bound line";
  let pinned line = if states_bound line then "bound " ^ runtime ^ " ns" else line in
  Out_channel.with_open_bin spec_path (fun out ->
      output_string out (String.concat "\n" (List.map pinned lines)));
  settle ~spec_path ~root ~report_path ~certificate
