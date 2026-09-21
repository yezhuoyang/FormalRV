open Formalrv_compile

let rec allocations depth = function
  | Qec_ast.Seq (a, b) -> allocations depth a @ allocations depth b
  | Guard (_, body) -> allocations (depth + 1) body
  | Stmt (Alloc (ALogical, band)) -> [depth, Gexpr.fold band.lo, Gexpr.fold band.hi]
  | _ -> []

let rejected source_text suffix =
  let source = Qppm_parse.parse_file (source_text ^ "\n" ^ suffix ^ "\n") in
  match Rules1.compile (Code.of_name "surface" 1) source with
  | _ -> failwith "conditionally available output unexpectedly accepted"
  | exception Rules1.Refuse1 _ -> ()

let () =
  let input = match Array.to_list Sys.argv with
    | [_; input] -> input
    | _ -> failwith "usage: scoped_runtime_guards <source.qppm>" in
  let source_text = Artifact_io.read_file input in
  let source = Qppm_parse.parse_file source_text in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "nested runtime guards unexpectedly refused";
  let open Gexpr in
  if allocations 0 result.file.body <>
      [0, Lit 0, Lit 3; 1, Lit 3, Lit 4; 2, Lit 4, Lit 5; 0, Lit 5, Lit 6]
  then failwith "nested guard reservations or retained nesting changed";
  rejected source_text "  frame X ancilla[i+1]";
  rejected source_text "  when c[2]:\n    frame X data[0]";
  print_endline "nested runtime guards: retained allocation depths and both uncertain-read refusals passed"
