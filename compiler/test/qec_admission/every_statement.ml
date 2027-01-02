(* `fixtures/every_statement.qec` holds each statement of the language in each of its forms.  The file reads,
   and what the printer writes of it reads back as the same program. *)

open Formalrv_compile

let () =
  let read = Qec_text_input.parse (Artifact_io.read_file "../fixtures/every_statement.qec") in
  let again = Qec_text_input.parse (Qec_print.render read) in
  if again <> read then failwith "the printed program reads back as another one";
  print_endline "every statement reads back as printed"
