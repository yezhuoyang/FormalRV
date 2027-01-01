(* The `formalrv` command: it lists the stages, refuses an unknown one with status 2, hands the
   arguments to the stage's program and returns that program's status.

   usage: formalrv_command FORMALRV, where FORMALRV is the installed command with the programs of the
   other stages beside it, without the resource VM. *)

open Test_support

let failures = ref 0
let checks = ref 0

let check label ok =
  incr checks;
  if not ok then begin
    incr failures;
    Printf.printf "FAIL %s\n" label
  end

let read file =
  let channel = open_in_bin file in
  let text = really_input_string channel (in_channel_length channel) in
  close_in channel;
  text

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
  let result = (status, read out_file, read err_file) in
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
  (* Each stage of the compiler lists its options, and refuses a misspelt one with status 1. *)
  List.iter
    (fun (stage, misspelt, meant) ->
      let status, out, err = run command [ stage; "--help" ] in
      check (stage ^ " lists its options")
        (status = 0 && contains out "usage:" && contains out meant && err = "");
      let status, out, err = run command [ stage; "input"; misspelt; "value" ] in
      check
        (stage ^ " refuses a misspelt option")
        (status = 1 && out = "" && contains err (Printf.sprintf "did you mean `%s`?" meant)))
    [
      ("qppm", "--dumb", "--dump");
      ("qec", "--distanse", "--distance");
      ("sys", "--maintenence", "--maintenance");
    ];
  let status, out, _ = run command [ "noise"; "--help" ] in
  check "noise lists its subcommands" (status = 0 && contains out "\n  memory " && contains out "\n  fit ");
  let status, out, _ = run command [ "noise"; "fit"; "--help" ] in
  check "a subcommand lists its options" (status = 0 && contains out "--target-distance D");
  (* A refusal is the message alone, not the exception that carried it. *)
  let source = Filename.temp_file "formalrv" ".prog" in
  Out_channel.with_open_bin source (fun file -> output_string file "program p[q: 2]:\n  X(k)\n");
  let status, _, err = run command [ "qppm"; "--source"; source; "-o"; source ^ ".qppm" ] in
  Sys.remove source;
  check "a refusal reads as text" (status = 1 && contains err "in `p`: unbound variable `k`");
  if !failures > 0 then exit 1;
  Printf.printf "formalrv command: %d checks pass\n" !checks
