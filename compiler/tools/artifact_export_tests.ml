(* Fresh source bytes -> the real OCaml parser -> Rules1 -> the real QEC printer.
   Lean checks the AST/text association independently in ArtifactControls.lean. *)
open Formalrv_compile

let read_file path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic (in_channel_length ic))

let write_file path text =
  let oc = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc text)

let artifact root name source_name =
  let source_text = read_file (Filename.concat root ("compiler/examples/" ^ source_name)) in
  let source = Qppm_parse.parse_file source_text in
  let code_name, distance = Option.get source.Qppm_ast.code_decl in
  let result = Rules1.compile (Code.resolve ~declared:source.Qppm_ast.codes_decl code_name distance) source in
  if result.Rules1.refusals <> [] then failwith (name ^ ": compilation refused a gadget");
  let target = result.Rules1.file in
  let qec_text =
    Qec_print.render target ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n"
  in
  let exported =
    Lean_export.artifact_with_text ~source_text
      ~namespace:("FormalRV.CompilerArtifactTests." ^ name)
      ~source ~target ~qec_text ()
  in
  (source_text, qec_text, exported)

let () =
  if Array.length Sys.argv <> 3 || not (List.mem Sys.argv.(1) [ "--write"; "--check" ]) then
    failwith "usage: artifact_export_tests (--write|--check) <repository-root>";
  let root = Sys.argv.(2) in
  let out = Filename.concat root "FormalRV/Examples/CompilerExport" in
  let raw_out = Filename.concat root "compiler/test/fixtures/translation" in
  let products =
    List.map
      (fun (name, path) -> (name, artifact root name path))
      [
        ("Measurement", "checked_measurement.qppm");
        ("Loop", "checked_loop.qppm");
        ("Encoded", "checked_encoded_artifact.qppm");
        ("RepeatPreparation", "checked_repeated_preparation.qppm");
        ("GuardedPreparation", "checked_guarded_preparation.qppm");
        ("GuardedOverwrite", "checked_guarded_overwrite.qppm");
        ("GeneralCode", "checked_general_code.qppm");
      ]
  in
  let lean =
    "import FormalRV.QParamQEC.Syntax\n\n"
    ^ String.concat "\n"
        (List.map
           (fun (_, (_, _, lean)) ->
             String.split_on_char '\n' lean
             |> List.filter (fun line -> not (String.starts_with ~prefix:"import " line))
             |> String.concat "\n")
           products)
  in
  let outputs =
    ("ArtifactFixtures.lean", lean)
    :: List.concat_map
         (fun (name, (source, target, _)) ->
           [ ("Artifact" ^ name ^ ".qppm", source); ("Artifact" ^ name ^ ".qec", target) ])
         products
  in
  List.iter
    (fun (name, text) ->
      let directory = if Filename.check_suffix name ".lean" then out else raw_out in
      let path = Filename.concat directory name in
      if Sys.argv.(1) = "--write" then write_file path text
      else if read_file path <> text then failwith ("artifact fixture drift: " ^ path))
    outputs;
  Printf.printf "%s: %d source/target artifact pairs and the associated actual AST export\n" Sys.argv.(1)
    (List.length products)
