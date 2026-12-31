(* prepare_qec INPUT.qppm --code NAME --distance D -o OUTPUT.qec: the second stage of the compiler ([Prepare]).  A
   refusal is one message on the error output and exit code 1. *)
open Formalrv_compile

let () =
  try Prepare.compile (Prepare_options.parse (List.tl (Array.to_list Sys.argv)))
  with error ->
    Printf.eprintf "QEC input preparation refused: %s\n%!" (Refusal.message error);
    if Printexc.backtrace_status () then Printexc.print_backtrace stderr;
    exit 1
