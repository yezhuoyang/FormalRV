(* prepare_qppm INPUT.prog -o OUTPUT.qppm: the first stage of the compiler ([Progc]).  The stored stages of the
   repository's programs are not replaced: this writes a candidate to compare them with. *)
open Formalrv_compile

let help =
  "usage: prepare_qppm INPUT.prog -o OUTPUT.qppm [--canon] [--dump DIR]\n\n\
  \  INPUT.prog    a file, or the name of a program of the repository; also as `--source INPUT.prog`\n\
  \  --canon       index expressions in the normal form of the verified normaliser, as Lean's own\n\
  \                compilation prints them (FormalRV/Descent/Passes/Printed.lean)\n\
  \  --dump DIR    the program after each of the passes P3 to P6, and `rewriting.json`: which rule\n\
  \                rewrote each statement\n"

let source (given : Command_line.t) : string =
  match (given.files, Command_line.value given "--source") with
  | [ name ], None when not (Filename.check_suffix name ".prog") -> (Corpus.find name).source
  | files, path -> Command_line.source { given with files = files @ Option.to_list path } ~suffix:".prog"

let compile (given : Command_line.t) =
  if Command_line.switch given "--canon" then Canon_emit.enable ();
  let source = source given and target = Command_line.target given ~suffix:".qppm" in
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
    (Command_line.value given "--dump");
  Printf.printf "Compiled %s -> %s. Generation is not semantic or resource certification.\n" source target

let () =
  let words = List.tl (Array.to_list Sys.argv) in
  if Command_line.asks_for_help words then print_string help
  else
    try compile (Command_line.parse words ~switches:[ "--canon" ] ~options:[ "--source"; "-o"; "--dump" ])
    with error ->
      Printf.eprintf "QPPM compilation refused: %s\n" (Refusal.message error);
      exit 1
