open Formalrv_compile

let compile name =
  let source = Qppm_parse.parse_file (Artifact_io.read_file ("../../examples/" ^ name)) in
  let name, d = Option.get source.Qppm_ast.code_decl in
  let result = Rules1.compile (Code.resolve ~declared:source.codes_decl name d) source in
  if result.refusals <> [] then failwith "guard fixture contains a refused gadget";
  (source, result.file)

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
  let _, target = compile "checked_nested_guard.qppm" in
  if not (nested target.Qec_ast.body) then failwith "R1 erased the nested guard";
  let _, target = compile "checked_empty_guard.qppm" in
  if not (empty_guard target.Qec_ast.body) then failwith "R1 erased the empty guard";
  loop_return_controls (fst (compile "checked_guarded_loop.qppm"));
  choice_return_controls (fst (compile "checked_loop_choice_continuation.qppm"));
  print_endline "guards: nested and empty ones are kept, and no uncertain port leaves a loop or a choice"
