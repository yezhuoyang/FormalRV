open Formalrv_compile

let compile path =
  let text = Artifact_io.read_file path in
  let source = Qppm_parse.parse_file text in
  let name, d = Option.get source.Qppm_ast.code_decl in
  let result = Rules1.compile (Code.resolve ~declared:source.codes_decl name d) source in
  if result.refusals <> [] then failwith "guard fixture contains a refused gadget";
  (text, source, result.file)

let rec nested = function
  | Qec_ast.Guard ([ _ ], Guard ([ _ ], _)) -> true
  | Seq (a, b) -> nested a || nested b
  | ForRange (_, _, _, body) -> nested body
  | _ -> false

let rec empty_guard = function
  | Qec_ast.Guard ([ _ ], Skip) -> true
  | Seq (a, b) -> empty_guard a || empty_guard b
  | ForRange (_, _, _, body) -> empty_guard body
  | _ -> false

let loop_return_controls (source : Qppm_ast.qppm_file) =
  let open Qppm_ast in
  let loop =
    match source.prog_body with
    | Some (ForRange (binder, lo, _, body)) -> ForRange (binder, lo, Gexpr.Lit 3, body)
    | _ -> failwith "guarded-loop return control lost its source loop"
  in
  let frame =
    Cond
      ({ cidx = Gexpr.Lit 0; creg = C }, FrameP [ { qubit = Gexpr.Lit 0; kind = X; reg = Anc; sel = None } ])
  in
  let file body = { source with params = []; prog_bits = Some (Gexpr.Lit 3); prog_body = Some body } in
  let compile body = Rules1.compile (Code.of_name "surface" 1) (file body) in
  (match compile (App (loop, frame)) with
  | _ -> failwith "guarded-loop return exposed an uncertain ancilla port"
  | exception Lowering_context.Refuse1 reason ->
      let needle = "escaping loop/branch preparation" in
      let rec contains i =
        i + String.length needle <= String.length reason
        && (String.sub reason i (String.length needle) = needle || contains (i + 1))
      in
      if not (contains 0) then failwith ("unexpected loop-return refusal: " ^ reason));
  let restored = compile (seq_all [ loop; PrepMagic (TState, Gexpr.Lit 0); frame ]) in
  if restored.refusals <> [] then failwith "definite post-loop preparation was refused";
  let rec correct_frame = function
    | Qec_ast.Stmt (Qec_ast.CondFrame (_, [ factor ])) ->
        factor.lfam = "LogicalAncilla" && Gexpr.fold factor.patch = Gexpr.Lit 6 && factor.bound_depth = 0
    | Qec_ast.Seq (a, b) -> correct_frame a || correct_frame b
    | _ -> false
  in
  if not (correct_frame restored.file.body) then
    failwith "post-loop frame did not use the fresh port after all six reserved slots"

let choice_return_controls (source : Qppm_ast.qppm_file) =
  let open Qppm_ast in
  let body = Option.get source.prog_body in
  let compile slot =
    let tail = FrameP [ { qubit = Gexpr.Lit slot; kind = X; reg = Anc; sel = None } ] in
    Rules1.compile (Code.of_name "surface" 1) { source with prog_body = Some (App (body, tail)) }
  in
  (match compile 2 with
  | _ -> failwith "nested choice return exposed an uncertain ancilla port"
  | exception Lowering_context.Refuse1 reason ->
      let needle = "runtime-guarded preparation requires guarded lifetime/state selection" in
      let rec contains i =
        i + String.length needle <= String.length reason
        && (String.sub reason i (String.length needle) = needle || contains (i + 1))
      in
      if not (contains 0) then failwith ("unexpected choice-return refusal: " ^ reason));
  if (compile 1).refusals <> [] then failwith "nested choice return refused the definitely restored port"

let () =
  let root, output, continuation, choice =
    match Array.to_list Sys.argv with
    | [ _; root; output ] -> (root, output, None, None)
    | [ _; root; output; "--continuation"; file ] -> (root, output, Some file, None)
    | [ _; root; output; "--choice-continuation"; file ] -> (root, output, None, Some file)
    | [ _; root; output; "--continuation"; file; "--choice-continuation"; choice ] ->
        (root, output, Some file, Some choice)
    | _ ->
        failwith
          "usage: guard_composition <examples-directory> <output.lean> [--continuation output.lean] \
           [--choice-continuation output.lean]"
  in
  let products =
    List.map
      (fun (name, filename) ->
        let path = Filename.concat root filename in
        let source_text, source, target = compile path in
        if name = "Loop" then loop_return_controls source;
        if name = "Nested" && not (nested target.Qec_ast.body) then
          failwith "R1 erased the nested guard structure expected by quantum certification";
        if name = "Empty" && not (empty_guard target.Qec_ast.body) then
          failwith "R1 erased the empty guard expected by source-aligned replay";
        let qec_text =
          Qec_print.render target ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n"
        in
        Lean_export.artifact_with_text ~source_text
          ~namespace:("FormalRV.CompilerExportTests.GuardComposition." ^ name)
          ~source ~target ~qec_text ())
      [
        ("Nested", "checked_nested_guard.qppm");
        ("Loop", "checked_guarded_loop.qppm");
        ("Empty", "checked_empty_guard.qppm");
      ]
  in
  Artifact_io.write_file output
    ("import FormalRV.QParamQEC.Syntax\n\n"
    ^ String.concat "\n"
        (List.map
           (fun text ->
             String.split_on_char '\n' text
             |> List.filter (fun line -> not (String.starts_with ~prefix:"import " line))
             |> String.concat "\n")
           products));
  Printf.printf "actual nested, empty and loop guard artifacts exported\n";
  let export_continuation filename namespace output =
    let source_text, source, target = compile (Filename.concat root filename) in
    if filename = "checked_loop_choice_continuation.qppm" then choice_return_controls source;
    let qec_text = Qec_print.render target in
    Artifact_io.write_file (Filename.remove_extension output ^ ".qec") qec_text;
    Artifact_io.write_file output
      (Lean_export.artifact_with_text ~source_text ~namespace ~source ~target ~qec_text ());
    Printf.printf "actual continuation artifact exported: %s\n" filename
  in
  Option.iter
    (export_continuation "checked_loop_continuation.qppm"
       "FormalRV.CompilerExportTests.LoopContinuationFixture")
    continuation;
  Option.iter
    (export_continuation "checked_loop_choice_continuation.qppm"
       "FormalRV.CompilerExportTests.LoopChoiceContinuationFixture")
    choice
