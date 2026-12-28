(* What a refusal says to the person who ran the program. *)

(** The message that an exception carries, without the name of its constructor.  An exception of
    one string prints as [Name("text")] with the text escaped; any other exception is returned as
    [Printexc] prints it. *)
let message (error : exn) : string =
  match error with
  | Failure text | Sys_error text | Invalid_argument text -> text
  | Unix.Unix_error (reason, call, argument) ->
      Printf.sprintf "%s: %s" (if argument = "" then call else argument) (Unix.error_message reason)
  | _ -> (
      let printed = Printexc.to_string error in
      match String.index_opt printed '(' with
      | Some opening
        when String.ends_with ~suffix:"\")" printed
             && String.length printed >= opening + 4
             && printed.[opening + 1] = '"' -> (
          let text = String.sub printed (opening + 2) (String.length printed - opening - 4) in
          try Scanf.unescaped text with Scanf.Scan_failure _ | Failure _ | End_of_file -> printed)
      | _ -> printed)

(** From here on, an exception that nothing in [program] handles ends it with one line,
    [program: message], and the exit code 2, instead of OCaml's "Fatal error" report. *)
let report_uncaught (program : string) : unit =
  Printexc.set_uncaught_exception_handler (fun error _ ->
      Printf.eprintf "%s: %s\n%!" program (message error))
