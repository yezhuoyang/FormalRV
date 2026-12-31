(* What the tools print when they refuse: the sentence an exception carries, without the name of
   its constructor, and one line for an exception that nothing handles. *)
open Formalrv_compile

let failed = ref 0

let check name expected actual =
  if expected <> actual then begin
    incr failed;
    Printf.printf "FAIL %s: expected %S, got %S\n" name expected actual
  end

exception Counted of int

let () =
  (* the program run by the last check: an exception that nothing handles *)
  match Sys.argv with
  | [| _; "--refuse" |] ->
      Refusal.report_uncaught "refusal_messages";
      raise (Lowering_context.Refuse1 "the rule \"S-CCZ\" does not apply")
  | _ -> ()

let () =
  check "Failure" "no such gadget" (Refusal.message (Failure "no such gadget"));
  check "a refusal of a stage" "the rule \"S-CCZ\" does not apply"
    (Refusal.message (Lowering_context.Refuse1 "the rule \"S-CCZ\" does not apply"));
  check "text with line breaks and non-ASCII letters" "line 1\nangle 3π/4"
    (Refusal.message (Lowering_context.Refuse1 "line 1\nangle 3π/4"));
  check "an empty reason" "" (Refusal.message (Lowering_context.Refuse1 ""));
  check "a system error names the file" "no.qec: No such file or directory"
    (Refusal.message (Unix.Unix_error (Unix.ENOENT, "open", "no.qec")));
  check "a system error without a file names the call" "fork: Resource temporarily unavailable"
    (Refusal.message (Unix.Unix_error (Unix.EAGAIN, "fork", "")));
  check "an exception that carries no text is printed as it is" (Printexc.to_string (Counted 3))
    (Refusal.message (Counted 3));
  let out = Filename.temp_file "refusal" ".txt" in
  let code = Sys.command (Filename.quote_command Sys.executable_name ~stderr:out [ "--refuse" ]) in
  let printed = String.trim (Artifact_io.read_file out) in
  Sys.remove out;
  check "an exception that nothing handles: exit code" "2" (string_of_int code);
  check "an exception that nothing handles: one line" "refusal_messages: the rule \"S-CCZ\" does not apply"
    printed;
  if !failed > 0 then exit 1;
  print_endline "refusal messages: OK"
