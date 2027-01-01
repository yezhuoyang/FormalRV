open Formalrv_compile

let rec trace = function
  | Qec_ast.Seq (a, b) -> trace a @ trace b
  | Stmt (MergeOp (factors, _)) ->
      [ ("measure", List.map (fun (f : Qec_ast.lfactor) -> Gexpr.fold f.patch) factors) ]
  | Stmt (CondFrame ([ SelBits (CRec, band, _) ], _)) ->
      [ ("selector", [ Gexpr.fold band.lo; Gexpr.fold band.hi ]) ]
  | _ -> []

let () =
  let input, output =
    match Array.to_list Sys.argv with
    | [ _; input; output ] -> (input, output)
    | _ -> failwith "usage: local_sequence <source.qppm> <output.lean>"
  in
  let source_text = Artifact_io.read_file input in
  let source = Qppm_parse.parse_file source_text in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "local sequence unexpectedly refused";
  let open Gexpr in
  if
    trace result.file.body
    <> [
         ("measure", [ Lit 0; Lit 3; Lit 2 ]);
         ("selector", [ Lit 0; Lit 2 ]);
         ("measure", [ Lit 3 ]);
         ("measure", [ Lit 0; Lit 3; Lit 2 ]);
         ("selector", [ Lit 4; Lit 6 ]);
       ]
  then failwith "local sequence lost partial overwrite, register separation or latest record";
  Artifact_io.write_file output
    (Lean_export.artifact_with_text ~source_text
       ~namespace:"FormalRV.CompilerExportTests.LocalSequenceFixture" ~source ~target:result.file
       ~qec_text:(Qec_print.render result.file) ());
  print_endline "local sequence: partial preparation overwrite and latest record selectors passed"
