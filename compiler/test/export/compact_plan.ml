open Formalrv_compile

let require label value = if not value then failwith ("compact plan: " ^ label)

let fixture name =
  let root = if Sys.file_exists "test/fixtures/translation" then "test/" else "" in
  Artifact_io.read_file (root ^ "../fixtures/translation/" ^ name ^ ".qppm")

(* The fixtures whose source, target and plans another exported module already elaborates; the
   checks here cite that module's definitions instead of printing a second copy. *)
let exported_module = function
  | "ReservationLoop" -> Some "FormalRV.Examples.ResourceComposition.Loop"
  | "NestedPortBounds" -> Some "FormalRV.Examples.EmittedExtraction.Nested"
  | _ -> None

let () =
  let output = Buffer.create 4096 in
  Buffer.add_string output
    "import FormalRV.Compile.NativePlan.NativeLoweringPlan\n\
     import FormalRV.Compile.Artifact.ArtifactText\n\
     import FormalRV.Compile.Artifact.ArtifactSourceText\n\
     import FormalRV.Examples.ResourceComposition.Loop\n\
     import FormalRV.Examples.EmittedExtraction.Nested\n\n\
     /-!\n\
     # Compact native-plan exports and chunked artifact text\n\n\
     This module checks the compact export format of native lowering plans, as exported by\n\
     `compiler/test/export/compact_plan.ml`. For text lengths around the chunk boundaries (0, 255, 256, 257, \
     511,\n\
     512, 513 and 768 characters) it proves that a chunked string literal, its reflected form and the proof\n\
     text agree (`same_text`, `same_reflection`, `same_proof_text`). For the plans of `ReservationLoop`,\n\
     `RecursiveLoop` and `NestedPortBounds` it proves that the shared and metadata-shared encodings equal the\n\
     ordinary one (`same_data`), that the recorded input text is the current fixture (`input_fresh`,\n\
     `proof_input_fresh`, `input_lines_checked`, `input_source_checked`), and that the compact source and\n\
     target bodies equal the full files (`source_same`, `target_same`). The ordinary plans, source and target\n\
     of `ReservationLoop` and `NestedPortBounds` are the ones `ResourceComposition/Loop.lean` and\n\
     `EmittedExtraction/Nested.lean` elaborate.\n\
     -/\n\n\
     set_option maxRecDepth 100000\n\
     set_option maxHeartbeats 8000000\n\
     open FormalRV.Compile.NativeLoweringPlan\n\n";
  List.iter
    (fun count ->
      let sample =
        String.concat ""
          (List.init count (fun i -> if i mod 3 = 0 then "α" else if i mod 3 = 1 then "🧪" else "\n"))
      in
      Buffer.add_string output
        ("namespace FormalRV.Examples.CallSummaries.Compact.Text" ^ string_of_int count
       ^ "\n\ndef chunked : String := "
        ^ Lean_export.render (Lean_export.string_as_chunked_chars sample)
        ^ "\n\ntheorem same_text : chunked = "
        ^ Lean_export.render (Lean_export.string sample)
        ^ " := by decide +kernel\n\n#verify_clean same_text\n\n"
        ^ "artifact_chunked_literal_def reflected := "
        ^ Lean_export.render (Lean_export.string sample)
        ^ "\n\ntheorem same_reflection : reflected = chunked := by rfl\n\n"
        ^ "#verify_clean same_reflection\n\n" ^ "artifact_proof_literal_def proofText := "
        ^ Lean_export.render (Lean_export.string sample)
        ^ "\n\ntheorem same_proof_text : proofText = reflected := by\n"
        ^ "  simp only [proofText, reflected, List.append_eq, String.ofList_append]\n" ^ "  all_goals rfl\n\n"
        ^ "#verify_clean same_proof_text\n\nend FormalRV.Examples.CallSummaries.Compact.Text"
        ^ string_of_int count ^ "\n\n"))
    [ 0; 255; 256; 257; 511; 512; 513; 768 ];
  List.iter
    (fun name ->
      let source = Qppm_parse.parse_file (fixture name) in
      let code_name, d = Option.value source.code_decl ~default:("surface", 3) in
      let code = Code.resolve ~declared:source.codes_decl code_name d in
      let roots = ref [] in
      let result = Rules1.compile ~plans:(fun owner p -> roots := (owner, p) :: !roots) code source in
      require "source accepted" (result.refusals = []);
      let roots = List.rev !roots in
      let plain_defs, plain = Lowering_plan_export.plans_document ~compact:false roots in
      let definitions, shared = Lowering_plan_export.plans_document ~compact:true roots in
      let metadata_defs, metadata =
        Lowering_plan_export.plans_document ~share_metadata:true ~compact:true roots
      in
      let source_defs, source_data = Lean_export.shared_source_document ~prefix:"sourceBody" source in
      let target_defs, target_data = Lean_export.shared_target_document ~prefix:"targetBody" result.file in
      require "ordinary format unchanged"
        (plain_defs = ""
        && plain
           = Lean_export.render
               (Lean_export.list
                  (fun (owner, p) ->
                    Lean_export.tuple
                      [ Lean_export.option Lean_export.string owner; Lowering_plan_export.plan p ])
                  roots));
      require "sharing is deterministic and local to the export"
        ((definitions, shared) = Lowering_plan_export.plans_document ~compact:true roots);
      require "metadata sharing is deterministic and local to the export"
        ((metadata_defs, metadata)
        = Lowering_plan_export.plans_document ~share_metadata:true ~compact:true roots);
      require "actual plan shrinks" (String.length definitions + String.length shared < String.length plain);
      let ordinary_text, source_text, target_text =
        match exported_module name with
        | Some m -> (m ^ ".plans", m ^ ".source", m ^ ".target")
        | None -> (plain, Lean_export.serialize_source source, Lean_export.serialize_target result.file)
      in
      Buffer.add_string output
        ("namespace FormalRV.Examples.CallSummaries.Compact." ^ name ^ "\n\n" ^ definitions
       ^ "def ordinary : List (Option String × Plan) := " ^ ordinary_text ^ "\n\n"
       ^ "noncomputable def shared : List (Option String × Plan) := " ^ shared ^ "\n\n"
       ^ "theorem same_data : shared = ordinary := by rfl\n\n#verify_clean same_data\n\n"
       ^ "namespace MetadataShared\n\n" ^ metadata_defs
       ^ "noncomputable def shared : List (Option String × Plan) := " ^ metadata
       ^ "\n\ntheorem same_data : shared = ordinary := by rfl\n\n#verify_clean same_data\n\n"
       ^ "end MetadataShared\n\n"
       ^ "artifact_chunked_text_def actualInput from \"compiler/test/fixtures/translation/" ^ name
       ^ ".qppm\"\n\ndef inputText : String := "
        ^ Lean_export.render (Lean_export.string_as_chunked_chars (fixture name))
        ^ "\n\ntheorem input_fresh : actualInput = inputText := by rfl\n\n#verify_clean input_fresh\n\n"
        ^ "artifact_proof_text_def proofInput from \"compiler/test/fixtures/translation/" ^ name
        ^ ".qppm\"\n\ntheorem proof_input_fresh : proofInput = actualInput := by\n"
        ^ "  simp only [proofInput, actualInput, List.append_eq, String.ofList_append]\n"
        ^ "  all_goals rfl\n\n" ^ "#verify_clean proof_input_fresh\n\n"
        ^ "artifact_source_lines_def inputLines := "
        ^ Lean_export.render (Lean_export.string (fixture name))
        ^ "\n\ntheorem input_lines_checked : FormalRV.Compile.ArtifactRead.executableLines false\n"
        ^ "    (FormalRV.Compile.ArtifactRead.lines inputText) = inputLines := by\n"
        ^ "  unfold inputText FormalRV.Compile.ArtifactRead.lines\n"
        ^ "    FormalRV.Compile.ArtifactSurface.significantChars\n"
        ^ "  simp only [String.toList_ofList, String.toList_append,\n"
        ^ "    FormalRV.Compile.ArtifactSurface.splitLines_eq_splitOn]\n"
        ^ "  apply (beq_iff_eq).mp\n  decide +kernel\n\n#verify_clean input_lines_checked\n\n"
        ^ "noncomputable def inputSource : FormalRV.QParamQEC.Syntax.SourceFile := " ^ source_text ^ "\n\n"
        ^ "theorem input_source_checked : FormalRV.Compile.ArtifactRead.source inputText =\n"
        ^ "    some inputSource := by\n" ^ "  unfold FormalRV.Compile.ArtifactRead.source\n"
        ^ "  rw [input_lines_checked]\n" ^ "  apply FormalRV.Compile.SourceFileEquality.source_eq_of_beq\n"
        ^ "  decide +kernel\n\n#verify_clean input_source_checked\n\n" ^ "namespace FileData\n\n"
        ^ source_defs ^ target_defs ^ "theorem source_same : (" ^ source_data
        ^ " : FormalRV.QParamQEC.Syntax.SourceFile) = inputSource := by rfl\n\n"
        ^ "#verify_clean source_same\n\n" ^ "theorem target_same : (" ^ target_data
        ^ " : FormalRV.QParamQEC.Syntax.File) = " ^ target_text ^ " := by rfl\n\n"
        ^ "#verify_clean target_same\n\nend FileData\n\n" ^ "end FormalRV.Examples.CallSummaries.Compact."
        ^ name ^ "\n\n");
      Printf.printf "compact plan %s: %d -> %d bytes; independent kernel equality exported\n" name
        (String.length plain)
        (String.length definitions + String.length shared))
    [ "ReservationLoop"; "RecursiveLoop"; "NestedPortBounds" ];
  match Array.to_list Sys.argv with
  | [ _ ] -> ()
  | [ _; "--export"; path ] -> Artifact_io.write_file path (Buffer.contents output)
  | [ _; "--export-lookup-source"; path ] ->
      let source_path = "FormalRV/Examples/GlobalCapacity/LookupInputs.qppm" in
      let source_text = Artifact_io.read_file ("../../" ^ source_path) in
      let source = Qppm_parse.parse_file source_text in
      Artifact_io.write_file path
        (Lowering_plan_export.source_certificate ~namespace:"FormalRV.Examples.GlobalCapacity.LookupSource"
           ~source_text ~source ~path:source_path)
  | [ _; "--export-lookup-native-data"; path ] ->
      let source =
        Qppm_parse.parse_file
          (Artifact_io.read_file "../../FormalRV/Examples/GlobalCapacity/LookupInputs.qppm")
      in
      let name, d = Option.value source.code_decl ~default:("surface", 3) in
      let code = Code.resolve ~declared:source.codes_decl name d in
      let roots = ref [] in
      let result = Rules1.compile ~plans:(fun owner p -> roots := (owner, p) :: !roots) code source in
      require "Lookup native data accepted" (result.refusals = []);
      Artifact_io.write_file path
        (Lowering_plan_export.native_plan_data ~namespace:"FormalRV.Examples.GlobalCapacity.LookupNativeData"
           ~source ~target:result.file ~roots:(List.rev !roots))
  | [ _; "--export-native-data"; input; path; namespace ] ->
      let source = Qppm_parse.parse_file (Artifact_io.read_file input) in
      let name, d = Option.value source.code_decl ~default:("surface", 3) in
      let code = Code.resolve ~declared:source.codes_decl name d in
      let roots = ref [] in
      let result = Rules1.compile ~plans:(fun owner p -> roots := (owner, p) :: !roots) code source in
      require "native data has complete lossless lowering"
        (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
      Artifact_io.write_file path
        (Lowering_plan_export.native_plan_data ~namespace ~source:(Qppm_hygiene.normalize source)
           ~target:result.file ~roots:(List.rev !roots))
  | _ ->
      invalid_arg
        "compact_plan [--export FILE.lean | --export-lookup-source FILE.lean | --export-lookup-native-data \
         FILE.lean]"
