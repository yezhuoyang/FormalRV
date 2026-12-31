(* The `formalrv` command: it lists the stages, refuses an unknown one with status 2, hands the
   arguments to the stage's program and returns that program's status.

   usage: formalrv_command FORMALRV, where FORMALRV is the installed command with `formalrv-qppm` beside
   it. *)

let failures = ref 0

let check label ok =
  if not ok then begin
    incr failures;
    Printf.printf "FAIL %s\n" label
  end

let read file =
  let channel = open_in_bin file in
  let text = really_input_string channel (in_channel_length channel) in
  close_in channel;
  text

let contains text part =
  let n = String.length part in
  let rec at i = i + n <= String.length text && (String.sub text i n = part || at (i + 1)) in
  at 0

(* Run the command with [arguments]: its status, standard output and standard error. *)
let run command arguments =
  let out_file = Filename.temp_file "formalrv_out" ".txt" in
  let err_file = Filename.temp_file "formalrv_err" ".txt" in
  let descriptor file = Unix.openfile file [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
  let out = descriptor out_file and err = descriptor err_file in
  let pid = Unix.create_process command (Array.of_list (command :: arguments)) Unix.stdin out err in
  let status = match snd (Unix.waitpid [] pid) with Unix.WEXITED s -> s | _ -> -1 in
  Unix.close out;
  Unix.close err;
  let result = status, read out_file, read err_file in
  Sys.remove out_file;
  Sys.remove err_file;
  result

let () =
  let command = Sys.argv.(1) in
  let status, out, _ = run command [ "help" ] in
  check "help exits with 0" (status = 0);
  List.iter
    (fun stage -> check ("help lists " ^ stage) (contains out ("\n  " ^ stage ^ " ")))
    [ "qppm"; "qec"; "sys"; "vm"; "noise" ];
  let status, out, err = run command [] in
  check "no stage: status 2, usage on standard error" (status = 2 && out = "" && contains err "usage:");
  let status, _, err = run command [ "translate" ] in
  check "unknown stage: status 2" (status = 2 && contains err "unknown stage translate");
  (* `formalrv-qppm` with a single argument refuses with status 1 and names itself. *)
  let status, _, err = run command [ "qppm"; "one-argument" ] in
  check "qppm runs its program and returns its status"
    (status = 1 && contains err "QPPM compilation refused");
  (* A refusal is the message alone, not the exception that carried it. *)
  let source = Filename.temp_file "formalrv" ".prog" in
  Out_channel.with_open_bin source (fun file -> output_string file "program p[q: 2]:\n  X(k)\n");
  let status, _, err = run command [ "qppm"; "--source"; source; "-o"; source ^ ".qppm" ] in
  Sys.remove source;
  check "a refusal reads as text"
    (status = 1 && contains err "refused: error [p] unbound variable `k`");
  if !failures > 0 then exit 1;
  print_endline "formalrv command: 9 checks pass"
