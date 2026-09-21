open Formalrv_compile

(* Generate a review candidate without replacing the canonical proof input. *)
let () =
  try
    let unit_name, target = match Array.to_list Sys.argv with
      | [_; name; "-o"; target] -> name, target
      | _ -> failwith "usage: prepare_qppm UNIT -o output.qppm" in
    if not (Filename.check_suffix target ".qppm") then
      failwith "output must be .qppm";
    let source = Progc.src_of unit_name in
    let source_before = Artifact_io.read_file source in
    let expanded_before = Progc.load_prog source in
    let target_before = Artifact_io.read_optional target in
    let contents = Progc.compile_unit unit_name in
    ignore (Qppm_parse.parse_file contents);
    if Progc.load_prog source <> expanded_before then
      failwith "source include closure changed during compilation";
    Artifact_io.replace_if_unchanged ~source_path:source ~source_before
      ~target_path:target ~target_before ~contents ();
    Printf.printf "Compiled %s -> %s. Generation is not semantic or resource certification.\n"
      source target
  with error ->
    Printf.eprintf "QPPM compilation refused: %s\n" (Printexc.to_string error);
    exit 1
