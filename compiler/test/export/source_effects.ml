open Formalrv_compile

let require label p = if not p then failwith ("source effects: " ^ label)

let read name =
  let root = if Sys.file_exists "test/fixtures/translation" then "test/" else "" in
  Artifact_io.read_file (root ^ "../fixtures/translation/" ^ name ^ ".qppm")

let source name = Qppm_parse.parse_file (read name)

let compile (f : Qppm_ast.qppm_file) =
  let name, distance = Option.value f.code_decl ~default:("surface", 1) in
  Rules1.compile (Code.resolve ~declared:f.codes_decl name distance) f

let return_controls () =
  List.iter
    (fun (reg, other) ->
      let text continuation =
        Printf.sprintf
          "code surface d=1\n\
           gadget recurse(d):\n\
          \  measure Z data[0] -> %s[999]\n\
          \  measure Z data[0] -> %s[0]\n\
          \  if d != 0:\n\
          \    recurse(d-1)\n\
           %s\n\
           program[q: 1, c: 1000]:\n\
          \  recurse(2)\n"
          reg other continuation
      in
      (* A return whose latest write is static reads its band; otherwise the read names the
       cell of the source record register, which every write of the register stores. *)
      List.iter
        (fun (label, continuation, static) ->
          let result = compile (Qppm_parse.parse_file (text continuation)) in
          let register =
            List.exists
              (fun (r, i) -> Qppm_ast.creg_pretty r = reg && i = Gexpr.Lit 999)
              (Qec_ast.file_source_reads result.file)
          in
          require (reg ^ " recursive return: " ^ label) (result.refusals = [] && register = not static))
        [
          ("stale distant slot", Printf.sprintf "  when %s[999]:\n    frame X data[0]" reg, false);
          ( "definite same-slot rewrite",
            Printf.sprintf "  measure Z data[0] -> %s[999]\n  when %s[999]:\n    frame X data[0]" reg reg,
            true );
          ( "different-slot rewrite",
            Printf.sprintf "  measure Z data[0] -> %s[998]\n  when %s[999]:\n    frame X data[0]" reg reg,
            false );
          ( "guarded same-slot rewrite",
            Printf.sprintf
              "  measure Z data[0] -> %s[0]\n\
              \  when %s[0]:\n\
              \    measure Z data[0] -> %s[999]\n\
              \  when %s[999]:\n\
              \    frame X data[0]"
              other other reg reg,
            false );
          ( "unconditional rewrite after guard",
            Printf.sprintf
              "  measure Z data[0] -> %s[0]\n\
              \  when %s[0]:\n\
              \    measure Z data[0] -> %s[999]\n\
              \  measure Z data[0] -> %s[999]\n\
              \  when %s[999]:\n\
              \    frame X data[0]"
              other other reg reg reg,
            true );
        ])
    [ ("c", "m"); ("m", "c") ];
  print_endline "recursive return barriers: ten parsed namespace/rewrite controls passed"

let port_return_controls () =
  List.iter
    (fun (species, width) ->
      let last = 7 + width - 1 in
      let text continuation =
        Printf.sprintf
          "code surface d=1\n\
           gadget walk(d):\n\
          \  prepare |%s> -> ancilla[7]\n\
          \  if d != 0:\n\
          \    walk(d-1)\n\
           %s\n\
           program[q: 1, c: 1]:\n\
          \  walk(2)\n"
          species continuation
      in
      List.iter
        (fun (label, continuation, expected) ->
          let accepted =
            try
              let result = compile (Qppm_parse.parse_file (text continuation)) in
              let printed = Qec_print.render result.file in
              let parsed = Qec_text_input.parse printed in
              require (species ^ ": printed recursive QEC round trip") (Qec_print.render parsed = printed);
              result.refusals = []
            with Lowering_context.Refuse1 _ -> false
          in
          require (species ^ " recursive port return: " ^ label) (accepted = expected))
        [
          ("stale last port", Printf.sprintf "  frame X ancilla[%d]" last, false);
          ( "definite delivery restores all ports",
            Printf.sprintf "  prepare |%s> -> ancilla[7]\n  frame X ancilla[%d]" species last,
            true );
          ( "guarded delivery cannot restore",
            Printf.sprintf
              "  measure Z data[0] -> c[0]\n\
              \  when c[0]:\n\
              \    prepare |%s> -> ancilla[7]\n\
              \  frame X ancilla[%d]"
              species last,
            false );
          ( "one-port overwrite has exact width",
            Printf.sprintf "  prepare |T> -> ancilla[7]\n  frame X ancilla[%d]" last,
            width = 1 );
          ( "one-port overwrite restores its own slot",
            "  prepare |T> -> ancilla[7]\n  frame X ancilla[7]",
            true );
        ])
    [ ("T", 1); ("Y+", 1); ("CCZ", 3) ];
  print_endline "recursive port returns: 15 parsed delivery/guard/partial-overwrite controls passed"

let literal_port_controls () =
  let open Gexpr in
  let open Qppm_ast in
  let calls =
    Qppm_effects.lookup
      [ ("readOnly", Qppm_effects.empty); ("writesPorts", { Qppm_effects.empty with ports = true }) ]
  in
  let may target body = (Qppm_effects.body ~port:target calls body).ports in
  List.iter
    (fun (species, width) ->
      let preparation = PrepMagic (species, Lit 7) in
      for target = 0 to 17 do
        require "literal preparation footprints match actual species widths"
          (may (Lit target) preparation = (target >= 7 && target < 7 + width))
      done)
    [ (TState, 1); (YPlus, 1); (CczState, 3); (AutoCczState, 9) ];
  let temporary = PrepMagic (TState, Lit 2) in
  List.iter
    (fun body -> require "structural union preserves an untouched literal port" (not (may (Lit 0) body)))
    [
      temporary;
      App (temporary, PrepMagic (YPlus, Lit 4));
      Ite (PNonzero (Var "n"), temporary, PrepMagic (CczState, Lit 3));
      Cond ({ creg = M; cidx = Lit 0 }, temporary);
      CondNot ({ creg = M; cidx = Lit 0 }, temporary);
      ForRange ("i", Lit 0, Var "n", temporary);
      ForRangeH ("i", Lit 0, Var "n", temporary);
      ForRangeDown ("i", Var "n", temporary);
      Embed (Var "n", temporary);
    ];
  List.iter
    (fun body -> require "possible alias remains a write barrier" (may (Lit 0) body))
    [
      PrepMagic (TState, Var "x");
      Ite (PNonzero (Var "n"), temporary, PrepMagic (YPlus, Lit 0));
      Call ("unknown", [], MapId);
      Call ("writesPorts", [], MapShift (Lit 100));
    ];
  require "symbolic imported ports remain conservative" (may (Var "x") temporary);
  require "unsupported table-maximum image remains a conservative write"
    (may (Lit 0) (PrepMagic (TState, TableMax ("slots", Var "n"))));
  require "checked port-free calls preserve the port without argument substitution"
    (not (may (Lit 0) (Call ("readOnly", [ Var "x" ], MapShift (Lit 100)))));
  let sample target upper preparation =
    Qppm_parse.parse_file
      (Printf.sprintf
         "params n, x\n\
          code surface d=1\n\
          program[q: 1, c: 1]:\n\
         \  prepare |T> -> anc[%s]\n\
         \  for 0 <= j < %s:\n\
         \    frame Z anc[%s]\n\
         \    %s\n"
         target upper target preparation)
  in
  List.iter
    (fun lower ->
      List.iter
        (fun (target, upper, preparation, expected) ->
          let accepted =
            try (lower (Code.of_name "surface" 1) (sample target upper preparation)).Rules1.refusals = []
            with Lowering_context.Refuse1 _ -> false
          in
          require "literal loop admission preserves only provably untouched imports" (accepted = expected))
        [
          ("0", "n", "prepare |T> -> anc[2]", true);
          ("0", "n", "prepare |T> -> anc[0]", false);
          ("2", "n", "prepare |CCZ> -> anc[0]", false);
          ("8", "n", "prepare |AutoCCZ> -> anc[0]", false);
          ("0", "n", "prepare |T> -> anc[x]", false);
          ("x", "n", "prepare |T> -> anc[2]", false);
          ("0", "0", "prepare |T> -> anc[0]", true);
          ("0", "1", "prepare |T> -> anc[0]", true);
          ("0", "2", "prepare |T> -> anc[0]", false);
          ("0", "2", "prepare |T> -> anc[2]", true);
        ])
    [ (fun code source -> Rules1.compile code source); (fun code source -> Lower_passes.compile code source) ];
  (* Keeping the original allocation depth is essential: the inherited target
     cannot become a destructive readout just because a temporary is local. *)
  let before = !(Optional_passes.dead_port_read.cell) in
  Fun.protect
    ~finally:(fun () -> Optional_passes.dead_port_read.cell := before)
    (fun () ->
      Optional_passes.dead_port_read.cell := true;
      let source =
        Qppm_parse.parse_file
          "params n\n\
           code surface d=1\n\
           program[q: 1, c: 1]:\n\
          \  prepare |T> -> anc[0]\n\
          \  for 0 <= j < n:\n\
          \    measure X anc[0] -> m[0]\n\
          \    frame Z anc[0]\n\
          \    prepare |Y+> -> anc[2]\n\
          \    measure X anc[2] -> m[1]\n"
      in
      List.iter
        (fun lower ->
          let result = lower (Code.of_name "surface" 1) source in
          require "untouched imported port remains reusable with dead-port-read enabled"
            (result.Rules1.refusals = []);
          let reads = ref [] in
          let rec walk = function
            | Qec_ast.Stmt (Qec_ast.MeasLogical (f, _)) -> reads := f :: !reads
            | Qec_ast.Seq (a, b) ->
                walk a;
                walk b
            | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> walk b
            | _ -> ()
          in
          walk result.file.body;
          require "only the current-trip temporary receives destructive readout"
            (List.length !reads = 1 && List.for_all (fun f -> f.Qec_ast.bound_depth > 0) !reads))
        [
          (fun code source -> Rules1.compile code source);
          (fun code source -> Lower_passes.compile code source);
        ]);
  print_endline
    "literal port effects: preparation widths, unknown/call barriers, loop admission and inherited lifetime \
     passed"

let controls () =
  return_controls ();
  port_return_controls ();
  literal_port_controls ();
  let positive = source "EffectLoop" in
  let table = Qppm_effects.infer positive.gadgets in
  require "callee preserves ports and c"
    (Qppm_effects.lookup table "touch" = { Qppm_effects.ports = false; c = false; m = true });
  let result = compile positive in
  require "independent register loop compiles" (result.refusals = []);
  let recursive = source "RecursiveEffect" in
  let table = Qppm_effects.infer recursive.gadgets in
  require "recursive records are writes even before lowering exports exist"
    (Qppm_effects.lookup table "recurse" = { Qppm_effects.ports = false; c = true; m = false });
  (* A later trip may read what the recursive call wrote, so the loop's read names the cell of
     the source record register, which every write of the register stores. *)
  let reads_c0 result =
    result.Rules1.refusals = [] && List.mem (Qppm_ast.C, Gexpr.Lit 0) (Qec_ast.file_source_reads result.file)
  in
  require "recursive loop reads its record from the source record register" (reads_c0 (compile recursive));
  let short = Qppm_effects.infer_with recursive.gadgets 0 in
  require "insufficient search falls back safely"
    (Qppm_effects.lookup short "recurse" = Qppm_effects.top && Qppm_effects.check recursive.gadgets short);
  require "forged missing write rejected"
    (not (Qppm_effects.check recursive.gadgets [ ("recurse", Qppm_effects.empty) ]));
  require "recursive return reads its record from the source record register"
    (reads_c0 (compile (source "RecursiveReturnEffect")));
  let restored =
    Qppm_parse.parse_file
      "code surface d=1\n\
       gadget recurse(d):\n\
      \  if d != 0:\n\
      \    recurse(d-1)\n\
      \  measure Z data[0] -> c[0]\n\
      \  when c[0]:\n\
      \    frame X data[0]\n\
       program[q: 1, c: 1]:\n\
      \  recurse(1)\n"
  in
  require "a definite write restores a recursive return binding" ((compile restored).refusals = []);
  let preserved = source "RecursivePortPreservation" in
  require "recursive data measurements preserve caller preparation" ((compile preserved).refusals = []);
  let writes_port =
    {
      preserved with
      Qppm_ast.gadgets =
        List.map
          (fun (g : Qppm_ast.gadget) ->
            { g with gbody = Qppm_ast.App (Qppm_ast.PrepMagic (Qppm_ast.YPlus, Gexpr.Lit 7), g.gbody) })
          preserved.gadgets;
    }
  in
  (match compile writes_port with
  | _ -> failwith "recursive preparation exposed a stale caller port"
  | exception Lowering_context.Refuse1 reason ->
      require
        ("specific recursive preparation refusal: " ^ reason)
        (String.starts_with ~prefix:"program body: source ancilla anc[7]:" reason));
  let opaque : Lowering_context.cexport =
    {
      esrc = Gexpr.Lit 0;
      esrc_reg = Qppm_ast.C;
      emaybe_written = true;
      eopaque = true;
      eunsupported_escape = Some "recursive record barrier";
      ebnd = None;
      eband = { lo = Gexpr.Lit 0; hi = Gexpr.Lit 0 };
      edepth = 0;
    }
  in
  let context = Lowering_context.ctx_of_code (Code.of_name "surface" 1) in
  require "an opaque export aliases even a distant constant"
    (Record_exports.export_may_alias context (Gexpr.Lit 999) opaque);
  require "a barrier is scoped to its source namespace"
    (Record_exports.match_export context Qppm_ast.M (Gexpr.Lit 999) opaque = None);
  let mutual =
    Qppm_parse.parse_file
      "gadget a():\n  b()\ngadget b():\n  a()\n  prepare |T> -> ancilla[0]\nprogram[q: 1, c: 0]:\n  a()\n"
  in
  let effects = Qppm_effects.infer mutual.gadgets in
  require "mutual recursion propagates preparation" (Qppm_effects.lookup effects "a").ports;
  require "mutual recursion closure" (Qppm_effects.check mutual.gadgets effects);
  print_endline "source effects: recursion, namespace preservation, closure and fallback passed"

let export output =
  let source_text = read "EffectLoop" in
  let source = Qppm_parse.parse_file source_text in
  let target = (compile source).file in
  Artifact_io.write_file output
    (Lean_export.artifact_with_text ~source_text ~namespace:"FormalRV.CompilerExportTests.EffectLoopFixture"
       ~source ~target ~qec_text:(Qec_print.render target) ())

let () =
  match Array.to_list Sys.argv with
  | [ _ ] -> controls ()
  | [ _; "--export"; output ] ->
      controls ();
      export output
  | _ -> failwith "usage: source_effects [--export output.lean]"
