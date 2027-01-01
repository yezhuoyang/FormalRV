(* Compiled programs as Lean definitions, for the checks in FormalRV/Examples/CompilerExport.

     lean_export_tests FOLDER          writes the files of `outputs` into the folder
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
  verified : bool;  (** the pairs come with the `#verify_clean` checks of `Lean_export_checks` *)
  characters : bool;  (** the compiled text also comes as a list of characters, which the kernel reads *)
  sources : source list;
  altered : (string * Qppm_ast.qppm_file * (Qec_ast.qec_file -> Qec_ast.qec_file)) list;
}

let plain file sources altered = { file; verified = false; characters = false; sources; altered }

let outputs =
  [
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

let checker_modules =
  [ "TranslationValidation"; "ValidationTraversal"; "ValidatedAdaptive"; "ValidatedSequence" ]
  |> List.map (( ^ ) "FormalRV.Compile.Validation.")

let character_list text =
  String.to_seq text |> List.of_seq |> List.map (Printf.sprintf "%C") |> String.concat ", "

(* One pair of a source and a target, without the `import` lines. *)
let artifact output name ?source_text source target =
  let namespace = "FormalRV.CompilerExportTests." ^ name and qec_text = qec_text target in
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
  String.concat ""
    (List.map (Printf.sprintf "import %s\n") imports
    @ List.map original output.sources @ List.map altered output.altered)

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
  let old =
    List.filter
      (fun output ->
        let path = Filename.concat folder output.file and text = text output in
        if not check then Artifact_io.write_file path text;
        check && Artifact_io.read_file path <> text)
      outputs
  in
  List.iter (fun output -> Printf.printf "%s is not what the compiler writes today\n" output.file) old;
  if old <> [] then fail "run lean_export_tests without --check";
  Printf.printf "%d files with compiled programs for Lean\n" (List.length outputs)
