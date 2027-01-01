open Formalrv_compile

let rec statements = function Qec_ast.Stmt s -> [ s ] | Seq (a, b) -> statements a @ statements b | _ -> []

let check (target : Qec_ast.qec_file) =
  let selectors =
    List.filter_map
      (function
        | Qec_ast.CondFrame ([ SelBits (CRec, b, 0) ], _) -> Some (Gexpr.fold b.lo, Gexpr.fold b.hi)
        | _ -> None)
      (statements target.body)
  in
  if selectors <> [ (Gexpr.Lit 0, Lit 2); (Lit 2, Lit 4) ] then
    failwith "callee return shifted the old record or failed to rebase the new record";
  let merges =
    List.filter_map (function Qec_ast.MergeOp (fs, _) -> Some fs | _ -> None) (statements target.body)
  in
  (match merges with
  | [ _; fs ]
    when List.map (fun (f : Qec_ast.lfactor) -> (f.lfam, Gexpr.fold f.patch, Gexpr.fold f.logical)) fs
         = [
             ("LogicalAncilla", Gexpr.Lit 0, Lit 0);
             ("LogicalAncilla", Lit 3, Lit 0);
             ("LogicalAncilla", Lit 2, Lit 0);
           ] ->
      ()
  | _ -> failwith "callee return lost a CCZ port or applied a logical offset twice");
  match target.gadgets with
  | [ _; wrapper ] -> (
      match wrapper.gbody with Qec_ast.Call ("refresh", _) -> () | _ -> failwith "nested call was erased")
  | _ -> failwith "nested gadget declarations changed"

let () =
  let input, output =
    match Array.to_list Sys.argv with
    | [ _; input; output ] -> (input, output)
    | _ -> failwith "usage: call_return <source.qppm> <output.lean>"
  in
  let source_text = Artifact_io.read_file input in
  let source = Qppm_parse.parse_file source_text in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "call-return fixture contains a refused gadget";
  let target = result.file in
  check target;
  Artifact_io.write_file output
    (Lean_export.artifact_with_text ~source_text ~namespace:"FormalRV.CompilerExportTests.CallReturnFixture"
       ~source ~target ~qec_text:(Qec_print.render target) ());
  print_endline "call return: nested preparation and record exports compiled"
