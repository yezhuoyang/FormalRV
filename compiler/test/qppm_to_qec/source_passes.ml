open Formalrv_compile
open Qppm_ast

let require label ok = if not ok then failwith ("source passes: " ^ label)
let duplicate = "code steane\ngadget choose(x, x):\n  frame Z q[x]\nprogram[q: 2, c: 0]:\n  choose(0, 1)\n"

let refused source =
  let callbacks = ref 0 in
  match Rules1.compile ~plans:(fun _ _ -> incr callbacks) Code.steane source with
  | _ -> failwith "source passes: invalid interface accepted"
  | exception Lowering_context.Refuse1 _ -> require "refused before any lowering plan" (!callbacks = 0)

let check source code =
  let admitted = Qppm_admission.check_names source in
  let scoped = Qppm_admission.normalize admitted in
  let analyzed = Qppm_admission.analyze scoped in
  let normalized = Qppm_admission.source analyzed in
  require "normalized scope" (Qppm_scope.check normalized = None);
  require "effects belong to normalized source"
    (Qppm_effects.check normalized.gadgets (Qppm_admission.effects analyzed));
  require "declaration order"
    (Qppm_admission.declared analyzed = List.map (fun g -> g.gname) normalized.gadgets);
  let output = Rules1.compile_analyzed code analyzed in
  let direct = Rules1.compile code source in
  require "public pipeline and staged pipeline agree" (output = direct);
  require "analysis reusable without lowering mutation" (Rules1.compile_analyzed code analyzed = output);
  output

let () =
  List.iter
    (fun header ->
      match Qppm_parse.parse_file (header ^ "\nprogram[q: 1, c: 0]:\n  frame Z data[0]\n") with
      | _ -> failwith ("source passes: malformed code header admitted: " ^ header)
      | exception Qppm_parse.Parse_error _ -> ())
    [
      "code surface distance=9";
      "code surface d=9 trailing";
      "code surface d=";
      "code surface d=0";
      "code surface d=-1";
      "code surface d=n";
    ];
  List.iter
    (fun (header, d) ->
      let source = Qppm_parse.parse_file (header ^ "\nprogram[q: 1, c: 0]:\n  frame Z data[0]\n") in
      require "default and explicit code distances" (source.code_decl = Some ("surface", d)))
    [ ("code surface", 3); ("code surface d=9", 9) ];
  refused (Qppm_parse.parse_file duplicate);
  let g = { gname = "unused"; gparams = [ "n"; "n" ]; gbody = Nop } in
  refused { empty_file with gadgets = [ g ]; prog_body = Some Nop };
  (match Gadget_lowering.lower_env_of (Lowering_context.ctx_of_code Code.steane) [ g ] with
  | _ -> failwith "source passes: low-level gadget entry bypassed interface admission"
  | exception Lowering_context.Refuse1 _ -> ());
  refused { empty_file with params = [ "n"; "n" ]; prog_body = Some Nop };
  refused { empty_file with gadgets = [ { g with gparams = [ "rv_hidden" ] } ]; prog_body = Some Nop };
  List.iter
    (fun body -> refused (Qppm_parse.parse_file ("params n\n" ^ body)))
    [
      "program[q: 2, c: 1]:\n  measure Z q[5] -> c[0]\n";
      "program[q: 2, c: 0]:\n  for 0 <= i < 3:\n    frame Z q[i]\n";
      "program[q: n, c: 0]:\n  for 0 <= i < n:\n    frame X q[i] Z q[i + 1]\n";
    ];
  let shadowed =
    Qppm_parse.parse_file "params n\nprogram[q: n, c: 0]:\n  for 0 <= n < 2:\n    frame Z q[n]\n"
  in
  let renamed = Qppm_admission.prepare shadowed |> Qppm_admission.source in
  require "normalization actually renames a shadowed binder" (renamed <> shadowed);
  ignore (check shadowed Code.steane);
  let first =
    Qppm_parse.parse_file "gadget touch():\n  measure Z q[0] -> c[0]\nprogram[q: 1, c: 1]:\n  touch()\n"
  in
  let second = { first with gadgets = [ { gname = "touch"; gparams = []; gbody = Nop } ] } in
  let a = Qppm_admission.prepare first and b = Qppm_admission.prepare second in
  require "analysis changes with the source"
    ((Qppm_effects.lookup (Qppm_admission.effects a) "touch").c
    && not (Qppm_effects.lookup (Qppm_admission.effects b) "touch").c);
  ignore (check first Code.steane);
  ignore (check second Code.steane);
  (match Array.to_list Sys.argv with
  | [ _ ] -> ()
  | [ _; "--examples"; root; output ] ->
      let effect_exports =
        List.map
          (fun (name, label) ->
            let path = Filename.concat root ("QParamPPM/" ^ name ^ ".qppm") in
            let text = Artifact_io.read_file path in
            let source = Qppm_parse.parse_file text in
            let code =
              match source.code_decl with
              | Some (name, d) -> Code.resolve ~declared:source.codes_decl name d
              | None -> Code.rotated_surface 3
            in
            let result = check source code in
            let analysis = Qppm_admission.prepare source in
            require
              (name ^ " exported source is unchanged by normalization")
              (Qppm_admission.source analysis = source);
            require (name ^ " complete lowering") (result.refusals = []);
            Artifact_io.write_file (Filename.concat output (name ^ ".qppm")) text;
            Artifact_io.write_file (Filename.concat output (name ^ ".qec")) (Qec_print.render result.file);
            let entries =
              Qppm_admission.effects analysis
              |> List.map (fun (name, f) ->
                     Printf.sprintf "(%S, { ports := %b, c := %b, m := %b })" name f.Qppm_effects.ports f.c
                       f.m)
            in
            "def " ^ label ^ " : FormalRV.Compile.EffectInference.Table :=\n  ["
            ^ String.concat ",\n   " entries ^ "]\n")
          [ ("LoopMerge", "loopMerge"); ("GadgetLoop", "gadgetLoop") ]
      in
      Artifact_io.write_file
        (Filename.concat output "Effects.lean")
        ("import FormalRV.Compile.Lowering.Walk.Effect.EffectInference\n\n"
       ^ "/-!\n# Effect tables of the source passes\n\n"
       ^ "Actual OCaml pass outputs; independently checked in SourcePasses/Audit.lean.\n" ^ "-/\n\n"
       ^ "namespace FormalRV.Examples.SourcePasses.Current.Effects\n\n" ^ String.concat "\n" effect_exports
       ^ "\nend FormalRV.Examples.SourcePasses.Current.Effects\n")
  | _ -> invalid_arg "source_passes [--examples EXAMPLES OUTPUT]");
  print_endline "source passes: admission, normalization, source-bound analysis and staged lowering passed"
