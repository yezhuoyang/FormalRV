open Formalrv_compile

let () =
  let path =
    match Array.to_list Sys.argv with
    | [ _; path ] -> path
    | _ -> failwith "usage: call_loop_guard <source.qppm>"
  in
  let source = Qppm_parse.parse_file (Artifact_io.read_file path) in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "the guarded loop was refused";
  (* The loop's calls may rewrite the record its guard reads, so the guard reads the cell of
     the source record register, which every write of the register stores. *)
  if not (List.mem (Qppm_ast.C, Gexpr.Lit 0) (Qec_ast.file_source_reads result.file)) then
    failwith "guarded-loop admission changed: review record separation and Lean coverage";
  print_endline "PASS: the guarded loop reads c[0] from the source record register"
