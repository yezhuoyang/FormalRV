(* `prepare_qec --codes-from`: public QPPM compilation with exact external code declarations.

     external_codes_cli PREPARE_QEC

   The command is run as a user runs it.  A code declared in a catalog `.qec` is the code of a source
   that names it; the same declaration given twice, or beside an identical one in the source, is one
   declaration; a conflicting one, a missing catalog or a repeated option is refused, and a refusal
   leaves the output file as it was. *)
open Formalrv_compile
open Test_support

let check label condition =
  if not condition then (
    Printf.printf "FAIL external codes: %s\n" label;
    exit 1)

let declaration = "codes:\n  Custom [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n"
let program = "program[q: 1, c: 1]:\n  measure X data[0] -> c[0]\n"

let () =
  let prepare =
    match Sys.argv with
    | [| _; p |] -> p
    | _ ->
        prerr_endline "usage: external_codes_cli PREPARE_QEC";
        exit 2
  in
  with_directory (fun directory ->
      let file name = Filename.concat directory name in
      let invoke source output options =
        run_program ~log:(file "command.log") prepare
          ([ source; "--code"; "Custom"; "--distance"; "1" ] @ options @ [ "-o"; output ])
      in
      let ok (code, text) =
        if code <> 0 then (
          Printf.printf "FAIL external codes: the command failed:\n%s\n" text;
          exit 1)
      in
      let source = file "input.qppm" and catalog_source = file "catalog.qppm" in
      let catalog = file "catalog.qec" and output = file "output.qec" in
      Artifact_io.write_file source program;
      Artifact_io.write_file catalog_source (declaration ^ program);
      ok (invoke catalog_source catalog []);
      let catalog_text = Artifact_io.read_file catalog in
      (* a source without the declaration, the declaration from the catalog *)
      ok (invoke source output [ "--codes-from"; catalog ]);
      check "the external declaration gives the listing the embedded one gives"
        (Artifact_io.read_file output = catalog_text);
      check "the source is not edited" (Artifact_io.read_file source = program);
      check "no comment is written into the .qec" (not (String.contains (Artifact_io.read_file output) '#'));
      (* the same declaration in the source and twice from the catalog *)
      Sys.remove output;
      ok (invoke catalog_source output [ "--codes-from"; catalog; "--codes-from"; catalog ]);
      check "an identical declaration can be shared" (Artifact_io.read_file output = catalog_text);
      (* a conflicting declaration in the source: refused, the target kept *)
      let refused label source options needle =
        Artifact_io.write_file output "EXISTING\n";
        let code, text = invoke source output options in
        check (label ^ ": refused") (code <> 0);
        (match needle with
        | Some n -> check (label ^ ": the refusal names the cause") (contains text n)
        | None -> ());
        check (label ^ ": the output file is as it was") (Artifact_io.read_file output = "EXISTING\n")
      in
      Artifact_io.write_file catalog_source
        ("codes:\n  Custom [[1,1,1]]:\n    logX[0] -X[0]\n    logZ[0] Z[0]\n" ^ program);
      refused "a conflicting declaration" catalog_source [ "--codes-from"; catalog ]
        (Some "conflicting external code declaration");
      refused "a missing catalog" source [ "--codes-from"; file "missing.qec" ] None;
      refused "a repeated option" source [ "--distance"; "2" ] None);
  print_endline
    "external codes: a catalog's declaration is the source's; identical declarations are shared; a \
     conflicting one, a missing catalog and a repeated option are refused with the output file kept"
