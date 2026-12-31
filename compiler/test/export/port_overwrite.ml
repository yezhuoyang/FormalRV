open Formalrv_compile

let compile text =
  let source = Qppm_parse.parse_file text in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "port fixture contains a refused gadget";
  (source, result.file)

let rec measurements = function
  | Qec_ast.Stmt (MergeOp (target, _)) -> [ target ]
  | Seq (a, b) -> measurements a @ measurements b
  | ForRange (_, _, _, body) | Guard (_, body) -> measurements body
  | _ -> []

let check_ports target =
  let patches =
    List.map
      (fun (f : Qec_ast.lfactor) ->
        if f.lfam <> "LogicalAncilla" || Gexpr.fold f.logical <> Lit 0 then
          failwith "wrong prepared-port family or logical index";
        Gexpr.fold f.patch)
      target
  in
  if patches <> [ Gexpr.Lit 0; Lit 3; Lit 2 ] then failwith "partial overwrite lost an untouched CCZ port"

let reject name text expected =
  match compile text with
  | _ -> failwith ("unsafe prepared-port lookup accepted: " ^ name)
  | exception Lowering_context.Refuse1 reason ->
      if not (String.starts_with ~prefix:expected reason) then
        failwith ("unexpected refusal for " ^ name ^ ": " ^ reason)

let () =
  let input, output =
    match Array.to_list Sys.argv with
    | [ _; input; output ] -> (input, output)
    | _ -> failwith "usage: port_overwrite <source.qppm> <output.lean>"
  in
  let source_text = Artifact_io.read_file input in
  let source, target = compile source_text in
  (match measurements target.body with
  | [ a; b ] ->
      check_ports a;
      check_ports b
  | _ -> failwith "port fixture lost or duplicated a measurement");
  reject "possibly aliasing newer preparation"
    "params i, j\n\
     code surface d=1\n\
     program[q: 1, c: 1]:\n\
    \  prepare |T> -> ancilla[i]\n\
    \  prepare |Y+> -> ancilla[j]\n\
    \  measure Z ancilla[i] -> c[0]\n"
    "program body: source ancilla anc[i] may alias a newer preparation";
  (* the pass chain's lookup (Lower_resolve.port_lookup): `37·i` and `i·37 + 2` are two ports of one
     preparation, while two unrelated indices may still alias *)
  let chain text =
    let r =
      Qec_lowering.compile_with Qec_lowering.Chain (Code.of_name "surface" 1) (Qppm_parse.parse_file text)
    in
    if r.Rules1.refusals <> [] then
      failwith ("pass chain refused: " ^ String.concat "; " (List.map snd r.Rules1.refusals))
  in
  chain
    "code surface d=1\n\
     gadget g(n):\n\
    \  for 0 <= i < n:\n\
    \    prepare |CCZ> -> anc[37·i]\n\
    \    measure Z q[i] Z anc[37·i] -> m[3·i]\n\
    \    measure X anc[37·i+1] -> m[3·i+1]\n\
    \    measure X anc[i·37+2] -> m[3·i+2]\n\
     program[q: 2, c: 8]:\n\
    \  g(2)\n";
  (match
     chain
       "params i, j\n\
        code surface d=1\n\
        program[q: 1, c: 1]:\n\
       \  prepare |T> -> ancilla[i]\n\
       \  prepare |Y+> -> ancilla[j]\n\
       \  measure Z ancilla[i] -> c[0]\n"
   with
  | () -> failwith "unsafe prepared-port lookup accepted by the pass chain"
  | exception Lowering_context.Refuse1 reason
    when String.starts_with ~prefix:"program body: source ancilla anc[i] may alias" reason ->
      ());
  reject "guarded overwrite needs outcome-dependent selection"
    "params i\n\
     code surface d=1\n\
     program[q: 1, c: 2]:\n\
    \  prepare |T> -> ancilla[i]\n\
    \  measure Z data[0] -> c[0]\n\
    \  when c[0]:\n\
    \    prepare |Y+> -> ancilla[i]\n\
    \  measure Z ancilla[i] -> c[1]\n"
    "program body: source ancilla anc[i]: runtime-guarded preparation";
  Artifact_io.write_file output
    (Lean_export.artifact_with_text ~source_text
       ~namespace:"FormalRV.CompilerExportTests.PortOverwriteFixture" ~source ~target
       ~qec_text:(Qec_print.render target) ());
  print_endline "prepared ports: actual CCZ partial overwrite, skipped guard and alias controls passed"
