(* `prepare_qec --codes-from`: public QPPM compilation with exact external code declarations.

     external_codes_cli PREPARE_QEC

   The command is run as a user runs it.  A code declared in a catalog `.qec` is the code of a source
   that names it; the same declaration given twice, or beside an identical one in the source, is one
   declaration; a conflicting one, a missing catalog or a repeated option is refused, and a refusal
   leaves the output file as it was. *)
open Formalrv_compile

let check label condition = if not condition then (Printf.printf "FAIL external codes: %s\n" label; exit 1)

let declaration = "codes:\n  Custom [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n"
let program = "program[q: 1, c: 1]:\n  measure X data[0] -> c[0]\n"

let with_directory run =
  let directory = Filename.temp_file "formalrv-external-codes-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () ->
    Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
    Unix.rmdir directory) (fun () -> run directory)

let contains text part =
  let rec go i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || go (i + 1)) in
  go 0

let () =
  let prepare = match Sys.argv with [| _; p |] -> p | _ -> prerr_endline "usage: external_codes_cli PREPARE_QEC"; exit 2 in
  with_directory (fun directory ->
    let file name = Filename.concat directory name in
    (* exit status and everything the command printed *)
    let invoke source output options =
      let log = file "command.log" in
      let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
      let child = Fun.protect ~finally:(fun () -> Unix.close out) (fun () ->
        Unix.create_process prepare
          (Array.of_list ([ prepare; source; "--code"; "Custom"; "--distance"; "1" ] @ options @ [ "-o"; output ]))
          Unix.stdin out out) in
      let _, status = Unix.waitpid [] child in
      (status, Artifact_io.read_file log) in
    let ok (status, text) = if status <> Unix.WEXITED 0 then (Printf.printf "FAIL external codes: the command failed:\n%s\n" text; exit 1) in
    let source = file "input.qppm" and catalog_source = file "catalog.qppm" in
    let catalog = file "catalog.qec" and output = file "output.qec" in
    Artifact_io.write_file source program;
    Artifact_io.write_file catalog_source (declaration ^ program);
    ok (invoke catalog_source catalog []);
    let catalog_text = Artifact_io.read_file catalog in
    (* a source without the declaration, the declaration from the catalog *)
    ok (invoke source output [ "--codes-from"; catalog ]);
    check "the external declaration gives the listing the embedded one gives" (Artifact_io.read_file output = catalog_text);
    check "the source is not edited" (Artifact_io.read_file source = program);
    check "no comment is written into the .qec" (not (String.contains (Artifact_io.read_file output) '#'));
    (* the same declaration in the source and twice from the catalog *)
    Sys.remove output;
    ok (invoke catalog_source output [ "--codes-from"; catalog; "--codes-from"; catalog ]);
    check "an identical declaration can be shared" (Artifact_io.read_file output = catalog_text);
    (* a conflicting declaration in the source: refused, the target kept *)
    let refused label source options needle =
      Artifact_io.write_file output "EXISTING\n";
      let status, text = invoke source output options in
      check (label ^ ": refused") (status <> Unix.WEXITED 0);
      (match needle with Some n -> check (label ^ ": the refusal names the cause") (contains text n) | None -> ());
      check (label ^ ": the output file is as it was") (Artifact_io.read_file output = "EXISTING\n") in
    Artifact_io.write_file catalog_source
      ("codes:\n  Custom [[1,1,1]]:\n    logX[0] -X[0]\n    logZ[0] Z[0]\n" ^ program);
    refused "a conflicting declaration" catalog_source [ "--codes-from"; catalog ] (Some "conflicting external code declaration");
    refused "a missing catalog" source [ "--codes-from"; file "missing.qec" ] None;
    refused "a repeated option" source [ "--distance"; "2" ] None);
  print_endline
    "external codes: a catalog's declaration is the source's; identical declarations are shared; a conflicting \
     one, a missing catalog and a repeated option are refused with the output file kept"
