open Formalrv_compile

let source =
  Qppm_parse.parse_file
    {|code surface d=1
program[q: 1, c: 1]:
  prepare |T> -> ancilla[0]
  measure Z data[0] -> c[0]
|}

let () =
  let code = Code.of_name "surface" 1 in
  (match Rules1.compile ~fam:"LogicalAncilla" code source with
  | _ -> failwith "data and magic-state families silently alias"
  | exception Lowering_context.Refuse1 _ -> ());
  List.iter
    (fun family ->
      let result = Rules1.compile ~fam:family code source in
      if result.refusals <> [] || result.unresolved <> [] then failwith "distinct data family refused";
      let families =
        List.filter_map
          (function Qec_ast.FFam (_, _, name) -> Some name | FIdx _ -> None)
          result.file.prog_formals
      in
      if families <> [ family; "LogicalAncilla" ] then failwith "distinct declared families not preserved";
      let rec measurements = function
        | Qec_ast.Stmt (MergeOp (factors, _)) -> factors
        | Seq (a, b) -> measurements a @ measurements b
        | _ -> []
      in
      match measurements result.file.body with
      | [ factor ] when factor.Qec_ast.lfam = family -> ()
      | _ -> failwith "data measurement redirected to the magic-state family")
    [ "LogicData"; "CustomData" ];
  print_endline "data family separation: alias refused, default/custom data operands retained"
