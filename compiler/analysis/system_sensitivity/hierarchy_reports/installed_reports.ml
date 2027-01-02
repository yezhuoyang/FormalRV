(* The installed runtime reports of a paper's stages.

   A paper is named by its runtime stem FormalRV/Audit/<Paper>/Resource/Runtime/<stem>: its stage specifications
   <stem>.<layer>.runtime and its installed reports Resource/Reports/HierarchicalRuntime/<stem>.<layer>.json. *)

open Walk_costs
open Report_files
open Yojson.Safe.Util

(* With `/` on every system: the path stands in the reports. *)
let path_of stem layer =
  let resource = Filename.dirname (Filename.dirname stem) in
  Printf.sprintf "%s/Reports/HierarchicalRuntime/%s.%s.json" resource (Filename.basename stem) layer

type stage = {
  spec_path : string;
  spec : Runtime_spec.spec;
  report : (Yojson.Safe.t, string) Result.t;  (** the established report, or why the row has none *)
  program : string;  (** the program's text *)
}

let blocker report ~default = match report |> member "blocker" with `String why -> why | _ -> default

(* A stage's specification, its installed report and its program text. The
   report is [Ok] when it is established for this very program, [Error] with
   its blocker when it is missing or not established (that row of the table is
   then not established); a report made for another program is refused. *)
let stage root stem layer =
  let spec_path = Filename.concat root (stem ^ "." ^ layer ^ ".runtime") in
  let spec = Runtime_spec.parse_spec (Artifact_io.read_file spec_path) in
  let path = Filename.concat root (path_of stem layer) in
  let program = Runtime_run.program_text root spec in
  let report =
    if not (Sys.file_exists path) then Error "no installed report"
    else
      let report = Yojson.Safe.from_file path in
      if report |> member "status" |> to_string <> "ESTABLISHED" then
        Error (blocker report ~default:"the report is not established")
      else if
        report |> member "program_md5" |> to_string
        <> Program_digest.of_stage spec.layer (Filename.concat root spec.program)
      then refuse (Filename.basename stem ^ "." ^ layer ^ ": the report was made for another program")
      else Ok report
  in
  { spec_path; spec; report; program }

(* An exact quantity of a report's result, if it has one. *)
let result_ns report key =
  match report |> member "result" |> member key with
  | `Null -> None
  | quantity -> Some (quantity |> member "exact_ns" |> to_string |> Q.of_string)

(** The installed reports of the three program layers, each with its md5. *)
let receipts root stem =
  List.filter_map
    (fun layer ->
      let path = path_of stem layer in
      let file = Filename.concat root path in
      if Sys.file_exists file then
        Some (layer, `Assoc [ ("path", text path); ("md5", text (lf_md5 (Artifact_io.read_file file))) ])
      else None)
    [ "prog"; "qppm"; "qec" ]

(** The System report of a paper: its runtime, or the fields that say why there is none. *)
let system_runtime root stem =
  let path = path_of stem "system" in
  let file = Filename.concat root path in
  if not (Sys.file_exists file) then Error [ ("blocker", text "no System report") ]
  else
    let report = Yojson.Safe.from_file file in
    if report |> member "status" |> to_string <> "ESTABLISHED" then
      Error [ ("report", text path); ("blocker", text (blocker report ~default:"not established")) ]
    else Ok (Q.of_string (report |> member "result" |> member "runtime_ns" |> to_string), path)
