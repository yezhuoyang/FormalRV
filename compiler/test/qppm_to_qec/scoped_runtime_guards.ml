open Formalrv_compile

let rec allocations depth = function
  | Qec_ast.Seq (a, b) -> allocations depth a @ allocations depth b
  | Guard (_, body) -> allocations (depth + 1) body
  | Stmt (Alloc (ALogical, band)) -> [ (depth, Gexpr.fold band.lo, Gexpr.fold band.hi) ]
  | _ -> []

let rejected source_text suffix =
  let source = Qppm_parse.parse_file (source_text ^ "\n" ^ suffix ^ "\n") in
  match Rules1.compile (Code.of_name "surface" 1) source with
  | _ -> failwith "conditionally available output unexpectedly accepted"
  | exception Lowering_context.Refuse1 _ -> ()

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let reads_register source_text suffix index =
  let source = Qppm_parse.parse_file (source_text ^ "\n" ^ suffix ^ "\n") in
  if not (reads_cell index (Rules1.compile (Code.of_name "surface" 1) source).file) then
    failwith "conditionally available output is not read from the source record register"

let () =
  let input =
    match Array.to_list Sys.argv with
    | [ _; input ] -> input
    | _ -> failwith "usage: scoped_runtime_guards <source.qppm>"
  in
  let source_text = Artifact_io.read_file input in
  let source = Qppm_parse.parse_file source_text in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "nested runtime guards unexpectedly refused";
  let open Gexpr in
  if
    allocations 0 result.file.body
    <> [ (0, Lit 0, Lit 3); (1, Lit 3, Lit 4); (2, Lit 4, Lit 5); (0, Lit 5, Lit 6) ]
  then failwith "nested guard reservations or retained nesting changed";
  rejected source_text "  frame X ancilla[i+1]";
  reads_register source_text "  when c[2]:\n    frame X data[0]" "2";
  print_endline
    "nested runtime guards: retained allocation depths, the port refusal and the register read passed"
