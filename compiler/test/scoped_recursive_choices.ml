open Formalrv_compile

let rec loops = function
  | Qec_ast.Seq (a, b) -> loops a + loops b
  | ForRange (_, _, _, body) -> 1 + loops body
  | Guard (_, body) -> loops body
  | _ -> 0

let rec allocations = function
  | Qec_ast.Seq (a, b) -> allocations a @ allocations b
  | ForRange (_, _, _, body) | Guard (_, body) -> allocations body
  | Stmt (Alloc (ALogical, band)) -> [Gexpr.fold band.lo, Gexpr.fold band.hi]
  | _ -> []

let rejected source_text suffix =
  let source = Qppm_parse.parse_file (source_text ^ "\n" ^ suffix ^ "\n") in
  match Rules1.compile (Code.of_name "surface" 1) source with
  | _ -> failwith "nested conditional output unexpectedly readable"
  | exception Rules1.Refuse1 _ -> ()

let check directory name =
  let source_text = Artifact_io.read_file (Filename.concat directory (name ^ ".qppm")) in
  let source = Qppm_parse.parse_file source_text in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith (name ^ ": unexpected compilation refusal");
  if loops result.file.body <> 4 then failwith (name ^ ": nested choice loops changed");
  let open Gexpr in
  if allocations result.file.body <>
      [Lit 0, Lit 3; Lit 3, Lit 4; Lit 4, Lit 5; Lit 5, Lit 6; Lit 6, Lit 7]
  then failwith (name ^ ": choice allocation bands changed");
  rejected source_text "  frame X ancilla[1]";
  rejected source_text "  when c[1]:\n    frame X data[0]";
  Printf.printf "%s: four retained loops, five disjoint bands and uncertain-read refusals passed\n"
    name

let () =
  let directory = match Array.to_list Sys.argv with
    | [_; directory] -> directory
    | _ -> failwith "usage: scoped_recursive_choices <fixture-directory>" in
  List.iter (check directory) ["NestedChoice"; "GuardNestedChoice"; "NestedEmbedding"]
