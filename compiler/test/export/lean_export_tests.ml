(* Translation-validation fixtures are serialized from the actual Rules1 result.
   Mutations change that result after compilation; no duplicate lowering is used
   to manufacture a supposedly correct target. The Lean checker decides which
   exported programs its currently formalized acceptance predicate supports. *)

open Formalrv_compile
open Gexpr
open Lean_export_sources
open Lean_export_mutations
open Lean_export_refusals
open Lean_export_checks
open Lean_export_audits

let () =
  let audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--injection-audit" in
  let rotation_audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--rotation-audit" in
  let parametric_audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--parametric-audit" in
  let corpus_audit = Array.length Sys.argv > 1 && Sys.argv.(1) = "--corpus-parametric-audit" in
  let separate = audit || rotation_audit || parametric_audit || corpus_audit in
  let output, include_checks, individual =
    match Array.to_list Sys.argv with
    | [ _; "--check-exporter" ] -> (None, true, false)
    | [ _; "--syntax-only"; dir ] when Sys.file_exists dir && Sys.is_directory dir -> (Some dir, false, true)
    | [ _; "--corpus-parametric-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--parametric-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--rotation-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--injection-audit"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, false, false)
    | [ _; "--aggregate-only"; dir ] when Sys.file_exists dir && Sys.is_directory dir ->
        (Some dir, true, false)
    | [ _; dir ] when Sys.file_exists dir && Sys.is_directory dir -> (Some dir, true, true)
    | _ ->
        fail
          "usage: lean_export_tests [--syntax-only | --aggregate-only] <existing-output-directory> | \
           --check-exporter"
  in
  check_refusals ();
  check_source_only ();
  if audit then
    List.iter
      (fun negative ->
        let source = injection_axis_source negative [ factor (Lit 0) Qppm_ast.X; z (Lit 0) ] in
        match Rules1.compile surface source with
        | _ -> fail "R1 accepted aliased X/Z injection factors"
        | exception Lowering_context.Refuse1 _ -> ())
      [ false; true ];
  let manifest = Buffer.create 1024 in
  let aggregate = Buffer.create 65536 in
  Buffer.add_string aggregate "import FormalRV.QParamQEC.Syntax\n";
  if include_checks then
    Buffer.add_string aggregate
      "import FormalRV.Compile.Validation.TranslationValidation\n\
       import FormalRV.Compile.Validation.ValidationTraversal\n\
       import FormalRV.Compile.Validation.ValidatedAdaptive\n\
       import FormalRV.Compile.Validation.ValidatedSequence\n";
  let emit ?source_text valid name source target =
    let namespace = "FormalRV.CompilerExportTests." ^ name in
    let artifact =
      Lean_export.artifact_with_text
        ~imports:
          (if include_checks then
             [
               "FormalRV.Compile.Validation.TranslationValidation";
               "FormalRV.Compile.Validation.ValidationTraversal";
               "FormalRV.Compile.Validation.ValidatedAdaptive";
               "FormalRV.Compile.Validation.ValidatedSequence";
             ]
           else [])
        ~namespace ?source_text ~source ~target ~qec_text:(qec_text target) ()
    in
    let artifact =
      if parametric_audit || corpus_audit then
        let chars =
          qec_text target |> String.to_seq |> List.of_seq
          |> List.map (Printf.sprintf "%C")
          |> String.concat ", "
        in
        artifact ^ "\nnamespace " ^ namespace ^ "\ndef qecChars : String :=\n  String.ofList [" ^ chars
        ^ "]\nend " ^ namespace ^ "\n"
      else artifact
    in
    let artifact =
      if include_checks then
        artifact ^ "\nnamespace " ^ namespace ^ "\n" ^ local_helpers ^ "\n" ^ validation name ^ "\n"
        ^ whole_validation name ^ "\n" ^ adaptive_validation name ^ "\n" ^ sequence_validation name ^ "\nend "
        ^ namespace ^ "\n"
      else artifact
    in
    if individual then Option.iter (fun dir -> write (Filename.concat dir (name ^ ".lean")) artifact) output;
    String.split_on_char '\n' artifact
    |> List.iter (fun line ->
           if not (String.length line >= 7 && String.sub line 0 7 = "import ") then (
             Buffer.add_string aggregate line;
             Buffer.add_char aggregate '\n'));
    Buffer.add_string manifest (Printf.sprintf "%s\t%s\n" name (if valid then "original" else "mutated"))
  in
  let originals =
    if corpus_audit then []
    else if audit then injection_audit_sources
    else if rotation_audit then rotation_audit_sources
    else if parametric_audit then parametric_audit_sources
    else positive_sources
  in
  let mutations =
    if corpus_audit then []
    else if audit then injection_audit_mutations
    else if rotation_audit then rotation_audit_mutations
    else if parametric_audit then parametric_audit_mutations
    else negative_sources
  in
  List.iter (fun (name, source) -> emit true name source (compile source)) originals;
  if corpus_audit then
    List.iter
      (fun (name, relative) ->
        let path =
          match
            List.find_opt Sys.file_exists
              [ "../../FormalRV/Examples/" ^ relative; "FormalRV/Examples/" ^ relative ]
          with
          | Some path -> path
          | None -> fail "corpus fixture %s is unavailable" relative
        in
        let source_text = Artifact_io.read_file path in
        let source = Qppm_parse.parse_file source_text in
        emit ~source_text true name source (compile source))
      [ ("CorpusLoopMerge", "QParamPPM/LoopMerge.qppm"); ("CorpusGadgetLoop", "QParamPPM/GadgetLoop.qppm") ];

  List.iter
    (fun (name, path) ->
      let source_text, source = parsed_example path in
      emit ~source_text true name source (compile source))
    (if separate then []
     else
       [
         ("ParsedMemory", "memory.qppm");
         ("ParsedMeasurement", "checked_measurement.qppm");
         ("ParsedLoop", "checked_loop.qppm");
       ]);
  List.iter
    (fun (name, source, mutate) ->
      let original = compile source in
      let target = mutate original in
      if target = original then fail "mutation %s did not change actual compiled output" name;
      emit false name source target)
    mutations;
  Option.iter
    (fun dir ->
      write
        (Filename.concat dir
           (if corpus_audit then "CorpusParametricManifest.tsv"
            else if parametric_audit then "ParametricManifest.tsv"
            else "manifest.tsv"))
        (Buffer.contents manifest))
    output;
  Option.iter
    (fun dir ->
      write
        (Filename.concat dir
           (if corpus_audit then "CorpusParametricFixtures.lean"
            else if audit then "InjectionAxisFixtures.lean"
            else if rotation_audit then "RotationFixtures.lean"
            else if parametric_audit then "ParametricFixtures.lean"
            else "AllFixtures.lean"))
        (Buffer.contents aggregate))
    output;
  Printf.printf
    "serialized %d original compiler ASTs and %d target mutations; 10 parser/R1/export refusal controls \
     passed; Lean acceptance is checked separately\n"
    (List.length originals + if corpus_audit then 2 else if separate then 0 else 3)
    (List.length mutations);
  if audit then Printf.printf "2 aliased mixed-axis injection refusals passed\n"
