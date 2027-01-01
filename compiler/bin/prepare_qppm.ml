open Formalrv_compile

(* Generate a review candidate without replacing the canonical proof input.  `--dump DIR` writes the
   program after each of the passes P3 to P6 for inspection, and `rewriting.json`: which rule
   rewrote each statement (`Rewriting`).  `--canon` prints every index expression in the normal form
   of the verified normaliser, which is also the spelling of Lean's own compilation
   (`Descent/Passes/Printed.lean`). *)
let () =
  try
    let canonical, arguments = List.partition (( = ) "--canon") (List.tl (Array.to_list Sys.argv)) in
    if canonical <> [] then Canon_emit.enable ();
    let source, target, dump =
      match arguments with
      | [ name; "-o"; target ] -> ((Corpus.find name).source, target, None)
      | [ "--source"; path; "-o"; target ] -> (path, target, None)
      | [ "--source"; path; "-o"; target; "--dump"; directory ] -> (path, target, Some directory)
      | _ ->
          failwith
            "usage: prepare_qppm UNIT -o output.qppm | prepare_qppm --source input.prog -o output.qppm \
             [--dump DIR], and --canon for the normal form of index expressions"
    in
    if not (Filename.check_suffix target ".qppm") then failwith "output must be .qppm";
    let source_before = Artifact_io.read_file source in
    let expanded_before = Progc.load_prog source in
    let target_before = Artifact_io.read_optional target in
    let contents = Progc.compile_path source in
    ignore (Qppm_parse.parse_file contents);
    if Progc.load_prog source <> expanded_before then
      failwith "source include closure changed during compilation";
    Artifact_io.replace_if_unchanged ~source_path:source ~source_before ~target_path:target ~target_before
      ~contents ();
    Option.iter
      (fun directory ->
        Artifact_io.write_dumps directory
          (List.map (fun (pass, text) -> (pass, lazy text)) (Progc.dumps source));
        Progc.write_file (Filename.concat directory "rewriting.json") (Progc.history source))
      dump;
    Printf.printf "Compiled %s -> %s. Generation is not semantic or resource certification.\n" source target
  with error ->
    Printf.eprintf "QPPM compilation refused: %s\n" (Refusal.message error);
    exit 1
