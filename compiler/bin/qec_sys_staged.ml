(* qec_sys_staged INPUT.qec --machine M --system-spec K -o OUTPUT.sysprog: the last stage of the compiler
   ([System_run], docs/design/QEC_TO_SYS_PASSES.md).  A refusal is one message on the error output and exit code 1;
   SYSC_BACKTRACE=1 adds where it came from. *)
open Formalrv_compile

let () =
  Printexc.record_backtrace (Sys.getenv_opt "SYSC_BACKTRACE" = Some "1");
  Compile_profile.gc_defaults ();
  let words = List.tl (Array.to_list Sys.argv) in
  if Command_line.asks_for_help words then print_string System_options.help
  else
    try
      match System_options.parse words with
      | Canonical_machine file -> print_string (System_run.canonical (Artifact_io.read_file file))
      | Compile options -> System_run.compile options
    with error ->
      let trace = Printexc.get_backtrace () in
      Printf.eprintf "staged compilation refused: %s\n" (Refusal.message error);
      prerr_string trace;
      exit 1
