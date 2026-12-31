open Formalrv_compile

(* Generated proofs run from the Lean project root. Keep their file references
   portable within that project; outside artifacts retain an absolute path. *)
let proof_path path =
  let slashes = String.map (function '\\' -> '/' | c -> c) in
  let absolute = slashes (Filename.concat (Unix.realpath (Filename.dirname path)) (Filename.basename path)) in
  let rec root directory =
    if
      Sys.file_exists (Filename.concat directory "lakefile.lean")
      || Sys.file_exists (Filename.concat directory "lakefile.toml")
    then directory
    else
      let parent = Filename.dirname directory in
      if parent = directory then failwith "export_plan must run inside the Lean project" else root parent
  in
  let prefix = slashes (Unix.realpath (root (Sys.getcwd ()))) ^ "/" in
  let n = String.length prefix in
  if
    String.length absolute >= n
    && String.lowercase_ascii (String.sub absolute 0 n) = String.lowercase_ascii prefix
  then String.sub absolute n (String.length absolute - n)
  else absolute

let () = Refusal.report_uncaught "export_plan"

let () =
  try
    let input, output, namespace, compact =
      match Array.to_list Sys.argv with
      | [ _; input; output; namespace ] -> (input, output, namespace, false)
      | [ _; input; output; namespace; "--compact" ] -> (input, output, namespace, true)
      | _ -> failwith "usage: export_plan <input.qppm> <output.lean> <Lean.Namespace> [--compact]"
    in
    if not (Filename.check_suffix output ".lean") then failwith "output must end in .lean";
    let source_text = Artifact_io.read_file input in
    let source = Qppm_parse.parse_file source_text in
    let name, d = Option.value source.Qppm_ast.code_decl ~default:("surface", 3) in
    let code = Code.resolve ~declared:source.codes_decl name d in
    let roots = ref [] in
    let result = Rules1.compile ~plans:(fun owner p -> roots := (owner, p) :: !roots) code source in
    if
      result.refusals <> [] || result.unresolved <> [] || result.drops.anc_unprepared <> 0
      || Qec_ast.drops_lost result.drops <> 0
    then failwith "lowering has refusals, unresolved producers, unprepared ports or lost operations";
    let qec_text =
      Qec_print.render result.file ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file result.file) ^ "\n"
    in
    let qec_path = Filename.remove_extension output ^ ".qec" in
    if input = output || input = qec_path then failwith "output must not overwrite source";
    let artifact =
      Lowering_plan_export.artifact
        ~files:(proof_path input, proof_path qec_path)
        ~compact ~namespace ~source_text ~source ~target:result.file ~roots:(List.rev !roots) ~qec_text ()
    in
    Artifact_io.write_file output artifact;
    Artifact_io.write_file qec_path qec_text;
    Printf.printf "Exported %d finite native body plans: %s\nAssociated QEC: %s\n" (List.length !roots) output
      qec_path;
    print_endline
      "Run Lean on the exported proof from the project root: source parsing, selected code, complete QEC \
       text, final extraction bands, recursive admission, global capacities, typed data width, current-file \
       freshness and native-plan checks are mandatory. Export alone is not certification; general resource \
       composition remains separate."
  with
  | Qppm_parse.Parse_error why
  | Lowering_context.Refuse1 why
  | Gexpr.Refused why
  | Lean_export.Refused why
  | Failure why
  ->
    prerr_endline ("Plan export refused: " ^ why);
    exit 1
