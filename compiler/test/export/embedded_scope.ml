open Formalrv_compile

let rec trace = function
  | Qec_ast.Seq (a, b) -> trace a @ trace b
  | Stmt (MergeOp (factors, _)) ->
      List.map (fun (f : Qec_ast.lfactor) -> (f.lfam, Gexpr.fold f.patch)) factors
  | Guard (_, body) | ForRange (_, _, _, body) -> trace body
  | _ -> []

let rec frames = function
  | Qec_ast.Seq (a, b) -> frames a @ frames b
  | Stmt (CondFrame (_, factors)) ->
      List.map (fun (f : Qec_ast.lfactor) -> (f.lkind, f.lfam, Gexpr.fold f.patch)) factors
  | Guard (_, body) | ForRange (_, _, _, body) -> frames body
  | _ -> []

let () =
  let source = Qppm_parse.parse_file (Artifact_io.read_file "../fixtures/translation/EmbeddedScope.qppm") in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "embedding unexpectedly refused";
  let open Gexpr in
  if
    trace result.file.body
    <> [ ("LogicData", Add (Var "off", Lit 1)); ("LogicData", Lit 0); ("LogicalAncilla", Lit 0) ]
  then failwith "embedding lost nested placement, caller restoration or ancilla export";
  let source =
    Qppm_parse.parse_file (Artifact_io.read_file "../../examples/checked_embedded_record_context.qppm")
  in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "recursive embedding unexpectedly refused";
  if
    trace result.file.body
    <> [
         ("LogicData", Lit 0);
         ("LogicData", Add (Var "off", Lit 1));
         ("LogicalAncilla", Lit 0);
         ("LogicalAncilla", Lit 0);
       ]
  then failwith "embedded loop shifted an ancilla or lost its data placement";
  if
    frames result.file.body
    <> [
         (Qppm_ast.X, "LogicData", Add (Var "off", Lit 1));
         (Qppm_ast.Z, "LogicData", Var "off");
         (Qppm_ast.Z, "LogicData", Lit 0);
       ]
  then failwith "recursive record consumers lost nested or caller placement";
  print_endline "embedding: nested offsets, retained loops, record consumers and ancilla exports passed"
