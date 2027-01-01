(* Compiled programs as Lean definitions, for the checks in FormalRV/Examples/CompilerExport.

     lean_export_tests FOLDER          writes the files of `outputs`, `plans` and `qec_files`, and the relocated programs
     lean_export_tests --check FOLDER  compares them with the files there

   Every target is what Rules1 makes of its source. An altered copy changes this result after the compile, so no second
   lowering is used to make a target that looks correct. Lean decides which pairs it accepts. *)

open Formalrv_compile
open Gexpr
open Lean_export_sources
open Lean_export_mutations
open Lean_export_refusals
open Lean_export_checks
open Lean_export_audits

type source = { name : string; text : string option; program : Qppm_ast.qppm_file }

let in_memory = List.map (fun (name, program) -> { name; text = None; program })

let in_file (name, path) =
  let text = Artifact_io.read_file (Test_support.repo path) in
  { name; text = Some text; program = Qppm_parse.parse_file text }

type output = {
  file : string;
  namespace : string;  (** of all the programs, each of which has its name inside *)
  verified : bool;  (** the pairs come with the `#verify_clean` checks of `Lean_export_checks` *)
  characters : bool;  (** the compiled text also comes as a list of characters, which the kernel reads *)
  sources : source list;
  altered : (string * Qppm_ast.qppm_file * (Qec_ast.qec_file -> Qec_ast.qec_file)) list;
}

let plain ?(namespace = "FormalRV.CompilerExportTests") file sources altered =
  { file; namespace; verified = false; characters = false; sources; altered }

(* `NAMEFixture.lean` holds the program of one file. *)
let single (name, path) =
  let name = name ^ "Fixture" in
  plain (name ^ ".lean") [ in_file (name, path) ] []

let translation name = (name, "compiler/test/fixtures/translation/" ^ name ^ ".qppm")

let singles =
  List.map translation
    [
      "AffineLoopRecords";
      "CallBinderCapture";
      "CallLoop";
      "CallReturn";
      "ChoiceRecords";
      "ConditionalIndices";
      "ControlNames";
      "DescendingCall";
      "DescendingRecordRead";
      "EffectLoop";
      "EmbeddedScope";
      "GuardNestedChoice";
      "LocalSequence";
      "LoopGap";
      "LoopRecordOrder";
      "MixedLoopRecords";
      "MultipleWriterRecords";
      "NestedChoice";
      "NestedEmbedding";
      "NestedRuntimeGuards";
      "ParameterGap";
      "PortOverwrite";
      "PowerAssociativity";
      "RecursivePortPreservation";
      "RecursivePortRewrite";
      "RotationContext";
      "ScopedLoopParents";
      "SharedParent";
    ]
  @ List.map
      (fun (name, file) -> (name, "compiler/examples/checked_" ^ file ^ ".qppm"))
      [
        ("DescendingNested", "descending_nested");
        ("DescendingResources", "descending_resources");
        ("DescendingReturn", "descending_return");
        ("LoopChoiceContinuation", "loop_choice_continuation");
        ("LoopContinuation", "loop_continuation");
      ]

(* Programs whose `.qppm` and `.qec` texts Lean reads. *)
let read_by_lean =
  List.map
    (fun (name, file) -> (name, "compiler/examples/checked_" ^ file ^ ".qppm"))
    [
      ("Measurement", "measurement");
      ("Loop", "loop");
      ("Encoded", "encoded_artifact");
      ("RepeatPreparation", "repeated_preparation");
      ("GuardedPreparation", "guarded_preparation");
      ("GuardedOverwrite", "guarded_overwrite");
      ("GeneralCode", "general_code");
    ]

(* The `.qec` texts that Lean reads, with their sources. *)
let qec_files =
  List.map
    (fun (name, path) -> ("../../../compiler/test/fixtures/translation/Artifact" ^ name ^ ".qec", path))
    read_by_lean
  @ List.map
      (fun name -> (name ^ "Fixture.qec", snd (translation name)))
      [
        "CallBinderCapture";
        "ConditionalIndices";
        "DescendingRecordRead";
        "ParameterGap";
        "PowerAssociativity";
        "RecursivePortRewrite";
      ]

let outputs =
  List.map single singles
  @ [
      plain ~namespace:"FormalRV.CompilerArtifactTests" "ArtifactFixtures.lean"
        (List.map in_file read_by_lean) [];
      plain "GuardCompositionFixtures.lean"
        (List.map in_file
           [
             ("GuardComposition.Nested", "compiler/examples/checked_nested_guard.qppm");
             ("GuardComposition.Loop", "compiler/examples/checked_guarded_loop.qppm");
             ("GuardComposition.Empty", "compiler/examples/checked_empty_guard.qppm");
           ])
        [];
      {
        (plain "AllFixtures.lean"
           (in_memory positive_sources
           @ List.map in_file
               [
                 ("ParsedMemory", "compiler/examples/memory.qppm");
                 ("ParsedMeasurement", "compiler/examples/checked_measurement.qppm");
                 ("ParsedLoop", "compiler/examples/checked_loop.qppm");
               ])
           negative_sources)
        with
        verified = true;
      };
      plain "InjectionAxisFixtures.lean" (in_memory injection_audit_sources) injection_audit_mutations;
      plain "RotationFixtures.lean" (in_memory rotation_audit_sources) rotation_audit_mutations;
      {
        (plain "ParametricFixtures.lean" (in_memory parametric_audit_sources) parametric_audit_mutations) with
        characters = true;
      };
      {
        (plain "CorpusParametricFixtures.lean"
           (List.map in_file
              [
                ("CorpusLoopMerge", "FormalRV/Examples/QParamPPM/LoopMerge.qppm");
                ("CorpusGadgetLoop", "FormalRV/Examples/QParamPPM/GadgetLoop.qppm");
              ])
           [])
        with
        characters = true;
      };
    ]

(* The certificates of a compiled program: the Lean file, its `.qec` beside it, and the source. *)
let plans =
  List.concat_map
    (fun (folder, name, source, compact) ->
      let file extension = Printf.sprintf "%s/%s.%s" folder name extension in
      let source = "compiler/test/fixtures/translation/" ^ source ^ ".qppm" in
      let lean, qec =
        Lowering_plan_export.compiled ~compact
          ~files:(source, "FormalRV/Examples/" ^ file "qec")
          ~namespace:(Printf.sprintf "FormalRV.Examples.%s.%s" folder name)
          (Artifact_io.read_file (Test_support.repo source))
      in
      [ ("../" ^ file "lean", lean); ("../" ^ file "qec", qec) ])
    [
      ("EmittedExtraction", "Nested", "NestedPortBounds", false);
      ("EmittedExtraction", "RelocatedAlias", "RelocatedParentAlias", true);
      ("LocalProtocols", "Collision", "MergedTypeCollision", false);
      ("LocalProtocols", "LP2", "LocalProtocolsLP2", false);
      ("ResourceComposition", "RepeatedSummary", "RepeatedSummaryBounds", true);
    ]

let checker_modules =
  [ "TranslationValidation"; "ValidationTraversal"; "ValidatedAdaptive"; "ValidatedSequence" ]
  |> List.map (( ^ ) "FormalRV.Compile.Validation.")

let character_list text =
  String.to_seq text |> List.of_seq |> List.map (Printf.sprintf "%C") |> String.concat ", "

(* One pair of a source and a target, without the `import` lines. *)
let artifact output name ?source_text source target =
  let namespace = output.namespace ^ "." ^ name and qec_text = qec_text target in
  let inside body = Printf.sprintf "\nnamespace %s\n%s\nend %s\n" namespace body namespace in
  let text =
    Lean_export.artifact_with_text
      ~imports:(if output.verified then checker_modules else [])
      ~namespace ?source_text ~source ~target ~qec_text ()
    ^ (if output.characters then
         inside ("def qecChars : String :=\n  String.ofList [" ^ character_list qec_text ^ "]")
       else "")
    ^
    if output.verified then
      inside
        (String.concat "\n"
           [
             local_helpers;
             validation name;
             whole_validation name;
             adaptive_validation name;
             sequence_validation name;
           ])
    else ""
  in
  String.split_on_char '\n' text
  |> List.filter (fun line -> not (String.starts_with ~prefix:"import " line))
  |> List.map (fun line -> line ^ "\n")
  |> String.concat ""

let text output =
  let imports = "FormalRV.QParamQEC.Syntax" :: (if output.verified then checker_modules else []) in
  let original { name; text; program } = artifact output name ?source_text:text program (compile program) in
  let altered (name, program, alter) =
    let original = compile program in
    let target = alter original in
    if target = original then fail "the change %s did not change the compiled program" name;
    artifact output name program target
  in
  let parts = List.map original output.sources @ List.map altered output.altered in
  String.trim (String.concat "" (List.map (Printf.sprintf "import %s\n") imports @ parts)) ^ "\n"

let check_aliased_injections () =
  List.iter
    (fun negative ->
      let source = injection_axis_source negative [ factor (Lit 0) Qppm_ast.X; z (Lit 0) ] in
      match Rules1.compile surface source with
      | _ -> fail "R1 accepted aliased X/Z injection factors"
      | exception Lowering_context.Refuse1 _ -> ())
    [ false; true ]

let () =
  let check, folder =
    match Array.to_list Sys.argv with
    | [ _; folder ] when folder <> "--check" -> (false, folder)
    | [ _; "--check"; folder ] -> (true, folder)
    | _ -> fail "usage: lean_export_tests [--check] FOLDER"
  in
  check_refusals ();
  check_source_only ();
  check_aliased_injections ();
  let files =
    ("ProgramRelocationFixture.lean", Lean_export_relocation.text ())
    :: (List.map (fun output -> (output.file, text output)) outputs @ plans)
    @ List.map (fun (file, path) -> (file, qec_text (compile (in_file (file, path)).program))) qec_files
  in
  let old =
    List.filter
      (fun (file, text) ->
        let path = Filename.concat folder file in
        if not check then Artifact_io.write_file path text;
        check && Artifact_io.read_file path <> text)
      files
  in
  List.iter (fun (file, _) -> Printf.printf "%s is not what the compiler writes today\n" file) old;
  if old <> [] then fail "run lean_export_tests without --check";
  Printf.printf "%d files with compiled programs for Lean\n" (List.length files)
