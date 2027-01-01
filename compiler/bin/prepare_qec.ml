(* prepare_qec INPUT.qppm --code NAME --distance D -o OUTPUT.qec: the second stage of the compiler ([Prepare]).  A
   refusal is one message on the error output and exit code 1. *)
open Formalrv_compile

let () =
  let words = List.tl (Array.to_list Sys.argv) in
  if Command_line.asks_for_help words then print_string (Prepare_options.help ())
  else
    try Prepare.compile (Prepare_options.parse words)
    with error ->
      Printf.eprintf "QEC input preparation refused: %s\n%!" (Refusal.message error);
      if Printexc.backtrace_status () then Printexc.print_backtrace stderr;
      exit 1
