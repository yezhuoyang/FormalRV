open Formalrv_compile

let require label p = if not p then failwith ("source effects: " ^ label)
let read name =
  let root = if Sys.file_exists "test/fixtures/translation" then "test/" else "" in
  Artifact_io.read_file (root ^ "fixtures/translation/" ^ name ^ ".qppm")
let source name = Qppm_parse.parse_file (read name)
let compile (f : Qppm_ast.qppm_file) =
  let name,distance=Option.value f.code_decl ~default:("surface",1) in
  Rules1.compile (Code.resolve ~declared:f.codes_decl name distance) f

let return_controls () =
  List.iter (fun (reg, other) ->
    let text continuation = Printf.sprintf
      "code surface d=1\ngadget recurse(d):\n  measure Z data[0] -> %s[999]\n  measure Z data[0] -> %s[0]\n  if d != 0:\n    recurse(d-1)\n%s\nprogram[q: 1, c: 1000]:\n  recurse(2)\n"
      reg other continuation in
    List.iter (fun (label, continuation, accepted) ->
      let actual = try
        (compile (Qppm_parse.parse_file (text continuation))).refusals = []
        with Rules1.Refuse1 _ -> false in
      require (reg ^ " recursive return: " ^ label) (actual = accepted))
      ["stale distant slot", Printf.sprintf
         "  when %s[999]:\n    frame X data[0]" reg, false;
       "definite same-slot rewrite", Printf.sprintf
         "  measure Z data[0] -> %s[999]\n  when %s[999]:\n    frame X data[0]" reg reg, true;
       "different-slot rewrite", Printf.sprintf
         "  measure Z data[0] -> %s[998]\n  when %s[999]:\n    frame X data[0]" reg reg, false;
       "guarded same-slot rewrite", Printf.sprintf
         "  measure Z data[0] -> %s[0]\n  when %s[0]:\n    measure Z data[0] -> %s[999]\n  when %s[999]:\n    frame X data[0]"
         other other reg reg, false;
       "unconditional rewrite after guard", Printf.sprintf
         "  measure Z data[0] -> %s[0]\n  when %s[0]:\n    measure Z data[0] -> %s[999]\n  measure Z data[0] -> %s[999]\n  when %s[999]:\n    frame X data[0]"
         other other reg reg reg, true]) ["c", "m"; "m", "c"];
  print_endline "recursive return barriers: ten parsed namespace/rewrite controls passed"

let port_return_controls () =
  List.iter (fun (species,width) ->
    let last = 7 + width - 1 in
    let text continuation = Printf.sprintf
      "code surface d=1\ngadget walk(d):\n  prepare |%s> -> ancilla[7]\n  if d != 0:\n    walk(d-1)\n%s\nprogram[q: 1, c: 1]:\n  walk(2)\n" species continuation in
    List.iter (fun (label,continuation,expected) ->
      let accepted = try
        let result = compile (Qppm_parse.parse_file (text continuation)) in
        let printed = Qec_print.render result.file in
        let parsed = Qec_text_input.parse printed in
        require (species ^ ": printed recursive QEC round trip")
          (Qec_print.render parsed = printed);
        result.refusals=[]
        with Rules1.Refuse1 _ -> false in
      require (species ^ " recursive port return: " ^ label) (accepted=expected))
      ["stale last port", Printf.sprintf "  frame X ancilla[%d]" last, false;
       "definite delivery restores all ports", Printf.sprintf
         "  prepare |%s> -> ancilla[7]\n  frame X ancilla[%d]" species last, true;
       "guarded delivery cannot restore", Printf.sprintf
         "  measure Z data[0] -> c[0]\n  when c[0]:\n    prepare |%s> -> ancilla[7]\n  frame X ancilla[%d]"
         species last, false;
       "one-port overwrite has exact width",
         Printf.sprintf "  prepare |T> -> ancilla[7]\n  frame X ancilla[%d]" last, width=1;
       "one-port overwrite restores its own slot",
         "  prepare |T> -> ancilla[7]\n  frame X ancilla[7]", true])
    ["T",1; "Y+",1; "CCZ",3];
  print_endline "recursive port returns: 15 parsed delivery/guard/partial-overwrite controls passed"

let controls () =
  return_controls ();
  port_return_controls ();
  let positive = source "EffectLoop" in
  let table = Qppm_effects.infer positive.gadgets in
  require "callee preserves ports and c" (Qppm_effects.lookup table "touch" =
    { Qppm_effects.ports = false; c = false; m = true });
  let result = compile positive in
  require "independent register loop compiles" (result.refusals = []);
  let recursive = source "RecursiveEffect" in
  let table = Qppm_effects.infer recursive.gadgets in
  require "recursive records are writes even before lowering exports exist"
    (Qppm_effects.lookup table "recurse" = { Qppm_effects.ports = false; c = true; m = false });
  (match compile recursive with
   | _ -> failwith "recursive loop reused its pre-loop measurement"
   | exception Rules1.Refuse1 reason ->
       let needle = "loop-carried overwrite" in
       let rec contains i = i + String.length needle <= String.length reason &&
         (String.sub reason i (String.length needle) = needle || contains (i+1)) in
       require ("specific recursive loop refusal: " ^ reason) (contains 0));
  let short = Qppm_effects.infer_with recursive.gadgets 0 in
  require "insufficient search falls back safely" (Qppm_effects.lookup short "recurse" =
    Qppm_effects.top && Qppm_effects.check recursive.gadgets short);
  require "forged missing write rejected" (not (Qppm_effects.check recursive.gadgets
    ["recurse", Qppm_effects.empty]));
  (match compile (source "RecursiveReturnEffect") with
   | _ -> failwith "recursive return reused its ancestor's measurement"
   | exception Rules1.Refuse1 reason ->
       let needle = "recursive call source record writes" in
       let rec contains i = i + String.length needle <= String.length reason &&
         (String.sub reason i (String.length needle) = needle || contains (i+1)) in
       require ("specific recursive return refusal: " ^ reason) (contains 0));
  let restored = Qppm_parse.parse_file
    "code surface d=1\ngadget recurse(d):\n  if d != 0:\n    recurse(d-1)\n  measure Z data[0] -> c[0]\n  when c[0]:\n    frame X data[0]\nprogram[q: 1, c: 1]:\n  recurse(1)\n" in
  require "a definite write restores a recursive return binding"
    ((compile restored).refusals = []);
  let preserved = source "RecursivePortPreservation" in
  require "recursive data measurements preserve caller preparation"
    ((compile preserved).refusals = []);
  let writes_port = {preserved with Qppm_ast.gadgets = List.map (fun (g:Qppm_ast.gadget) ->
    {g with gbody=Qppm_ast.App(Qppm_ast.PrepMagic(Qppm_ast.YPlus,Gexpr.GLit 7),g.gbody)})
    preserved.gadgets} in
  (match compile writes_port with
   | _ -> failwith "recursive preparation exposed a stale caller port"
   | exception Rules1.Refuse1 reason ->
       require ("specific recursive preparation refusal: " ^ reason)
         (String.starts_with ~prefix:"program body: source ancilla anc[7]:" reason));
  let opaque : Rules1.cexport =
    { esrc = Gexpr.Lit 0; esrc_reg = Qppm_ast.C; emaybe_written = true; eopaque = true; ezero_guard=None; eproducer=None; eparameter_guard=Gexpr.Lit 1
    ; eunsupported_escape = Some "recursive record barrier"; ebnd = None; eouter_binders=[]
    ; eband = { lo = Gexpr.Lit 0; hi = Gexpr.Lit 0 }; edepth = 0 } in
  let context = Rules1.ctx_of_code (Code.of_name "surface" 1) in
  require "an opaque export aliases even a distant constant"
    (Rules1.export_may_alias context (Gexpr.Lit 999) opaque);
  require "a barrier is scoped to its source namespace"
    (Rules1.match_export context Qppm_ast.M (Gexpr.Lit 999) opaque = None);
  let mutual = Qppm_parse.parse_file
    "gadget a():\n  b()\ngadget b():\n  a()\n  prepare |T> -> ancilla[0]\nprogram[q: 1, c: 0]:\n  a()\n" in
  let effects = Qppm_effects.infer mutual.gadgets in
  require "mutual recursion propagates preparation" ((Qppm_effects.lookup effects "a").ports);
  require "mutual recursion closure" (Qppm_effects.check mutual.gadgets effects);
  print_endline "source effects: recursion, namespace preservation, closure and fallback passed"

let export output =
  let source_text = read "EffectLoop" in
  let source = Qppm_parse.parse_file source_text in
  let target = (compile source).file in
  Artifact_io.write_file output (Lean_export.artifact_with_text ~source_text
    ~namespace:"FormalRV.CompilerExportTests.EffectLoopFixture" ~source ~target
    ~qec_text:(Qec_print.render target) ())

let () = match Array.to_list Sys.argv with
  | [_] -> controls ()
  | [_; "--export"; output] -> controls (); export output
  | _ -> failwith "usage: source_effects [--export output.lean]"
