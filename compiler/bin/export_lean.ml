(* Export actual Rules1 input/output trees. This command emits data and makes
   no assertion that the source parser, exporter, or compiler has been proved. *)
open Formalrv_compile

let write path data =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch data)

let () = Refusal.report_uncaught "export_lean"

let () =
  let arguments = List.tl (Array.to_list Sys.argv) in
  let certificate = List.mem "--certificate" arguments in
  let source_only = List.mem "--source-only" arguments in
  let arguments = List.filter (fun arg -> arg <> "--certificate" && arg <> "--source-only") arguments in
  let input, output, fallback, namespace =
    match arguments with
    | [ input; output ] -> (input, output, "surface", "FormalRV.Compile.Exported")
    | [ input; output; fallback ] -> (input, output, fallback, "FormalRV.Compile.Exported")
    | [ input; output; fallback; namespace ] -> (input, output, fallback, namespace)
    | _ ->
        prerr_endline
          "usage: export_lean <input.qppm> <output.lean> [fallback-code] [Lean.Namespace] [--certificate] \
           [--source-only]";
        exit 2
  in
  try
    if certificate && source_only then
      failwith "--source-only cannot emit a target translation-validation certificate";
    if not (Filename.check_suffix output ".lean") then failwith "output must have a .lean extension";
    let source_text = Artifact_io.read_file input in
    let source = Qppm_parse.parse_file source_text in
    let name, d = match source.Qppm_ast.code_decl with Some x -> x | None -> (fallback, 3) in
    let code = Code.resolve ~declared:source.Qppm_ast.codes_decl name d in
    let result = Rules1.compile code source in
    if result.Rules1.refusals <> [] then
      failwith (String.concat "; " (List.map (fun (name, why) -> name ^ ": " ^ why) result.refusals));
    let target = result.Rules1.file in
    if certificate then begin
      let witness = Option.value source.Qppm_ast.witness_decl ~default:[] in
      List.iter
        (fun name ->
          if not (List.mem_assoc name witness) then
            failwith ("certificate requires an explicit source witness for parameter " ^ name))
        source.Qppm_ast.params
    end;
    let qec_text =
      Qec_print.render target ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n"
    in
    let imports = if certificate then [ "FormalRV.Compile.Validation.ValidationTraversal" ] else [] in
    let artifact =
      Lean_export.artifact_with_text ~imports ~include_target:(not source_only) ~source_text ~namespace
        ~source ~target ~qec_text ()
    in
    let artifact =
      if not certificate then artifact
      else
        artifact ^ "\nnamespace " ^ namespace ^ "\n\n"
        ^ "/-- Translation validation at the source's explicitly declared witness.\n"
        ^ "This obligation is a certificate only after Lean accepts this file. -/\n"
        ^ "theorem translation_validated :\n"
        ^ "    FormalRV.Compile.ValidationTraversal.checkFile source target\n"
        ^ "      { vars := source.witnessDecl.getD [] } = true := by decide\n\n"
        ^ "#verify_clean translation_validated\n\nend " ^ namespace ^ "\n"
    in
    let qec_path = Filename.remove_extension output ^ ".qec" in
    if output = input || qec_path = input then failwith "output path would overwrite the source";
    write output artifact;
    write qec_path qec_text;
    Printf.printf "Exported actual %s: %s\nExact associated QEC text: %s\n%s\n"
      (if source_only then "source AST" else "source/target ASTs")
      output qec_path
      (if certificate then
         "A translation-validation proof obligation was added. Run Lean; a generated obligation is not yet a \
          checked certificate."
       else "This is data for independent Lean validation, not a compiler-correctness certificate.")
  with
  | Qppm_parse.Parse_error why
  | Lowering_context.Refuse1 why
  | Gexpr.Refused why
  | Lean_export.Refused why
  | Failure why
  ->
    prerr_endline ("Lean export refused: " ^ why);
    exit 1
