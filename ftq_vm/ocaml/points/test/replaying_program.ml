(* Not the VM: a program that prints a stored file whatever it is asked, for the test of the point
   check's level 3 (rerun_cases.ml).  It prints the file POINT_TEST_REPLAY names, and
   writes its arguments, its environment and its working directory to the file POINT_TEST_LOG
   names. *)
let () =
  (match Sys.getenv_opt "POINT_TEST_LOG" with
  | Some path when path <> "" ->
      let c = open_out_bin path in
      Array.iter (fun a -> output_string c ("arg " ^ a ^ "\n")) Sys.argv;
      Array.iter (fun e -> output_string c ("env " ^ e ^ "\n")) (Unix.environment ());
      output_string c ("cwd " ^ Sys.getcwd () ^ "\n");
      close_out c
  | _ -> ());
  match Sys.getenv_opt "POINT_TEST_REPLAY" with
  | Some path when path <> "" ->
      let c = open_in_bin path in
      print_string (really_input_string c (in_channel_length c));
      close_in c
  | _ -> ()
