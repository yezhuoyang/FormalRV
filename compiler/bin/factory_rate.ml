(* factory_rate LISTING.sysprog --machine TRUE.machine --inputs POINT: the factory rate check (Factory_rate).
   The machine is the one with the factories' true latencies, not a buffered one.  Exit 0 on PASS, 1 otherwise. *)
open Formalrv_compile

let () = Refusal.report_uncaught "factory_rate"

let () =
  let words = List.tl (Array.to_list Sys.argv) in
  if Command_line.asks_for_help words then (
    print_endline "usage: factory_rate LISTING.sysprog --machine FILE --inputs FILE";
    exit 0);
  let given = Command_line.parse words ~switches:[] ~options:[ "--machine"; "--inputs" ] in
  let machine = Command_line.required given "--machine" "FILE" in
  let point = Command_line.required given "--inputs" "FILE" in
  let rate =
    Factory_rate.evaluate
      ~machine:(Sysc_machine.of_text (Artifact_io.read_file machine))
      ~point:(Point_file.read_numbers point)
      (Artifact_io.read_file (Command_line.source given ~suffix:".sysprog"))
  in
  print_endline (Factory_rate.render rate);
  exit (if rate.Factory_rate.verdict = "PASS" then 0 else 1)
