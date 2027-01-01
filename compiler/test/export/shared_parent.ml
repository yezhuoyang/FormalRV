open Formalrv_compile

let () =
  let input, output =
    match Array.to_list Sys.argv with
    | [ _; input; output ] -> (input, output)
    | _ -> failwith "usage: shared_parent <source.qppm> <output.lean>"
  in
  let source_text = Artifact_io.read_file input in
  let source = Qppm_parse.parse_file source_text in
  let name, d = Option.get source.Qppm_ast.code_decl in
  let code = Code.resolve ~declared:source.codes_decl name d in
  let compiled = Rules1.compile code source in
  if compiled.refusals <> [] then failwith "shared-parent source contains a refused gadget";
  let target = compiled.file in
  let qec_text = Qec_print.render target in
  Artifact_io.write_file output
    (Lean_export.artifact_with_text ~source_text ~namespace:"FormalRV.CompilerExportTests.SharedParentFixture"
       ~source ~target ~qec_text ());
  print_endline "actual [[4,2,2]] shared-parent measurement exported"
