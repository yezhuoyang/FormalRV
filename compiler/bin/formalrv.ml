(* The `formalrv` command: `formalrv STAGE ARGUMENT…` runs the program of one stage with the arguments
   given and exits with that program's status.

   Every stage is a program of its own, and the resource VM comes from another package (`formalrv-vm`),
   so that the checker shares no code with the compiler it checks.  This command only finds the program:
   beside itself first, then in the directories of PATH. *)

let stages =
  [
    ("qppm", "formalrv-qppm", "compile a .prog program to .qppm (Pauli-product measurements)");
    ("qec", "formalrv-qec", "compile a .qppm program to .qec (codes and lattice surgery)");
    ("sys", "formalrv-sys", "compile a .qec program to .sysprog (timed system calls on a machine)");
    ("vm", "formalrv-vm", "replay a .sysprog listing on its machine and check its resources");
    ("noise", "formalrv-noise", "list the fault locations of a .qppm, or inject noise into a .sysprog");
  ]

let usage channel =
  output_string channel "usage: formalrv STAGE [ARGUMENT…]\n\nstages:\n";
  List.iter (fun (stage, _, what) -> Printf.fprintf channel "  %-5s %s\n" stage what) stages;
  output_string channel "\nThe arguments after STAGE go to that stage's program unchanged.\n"

(* The file of program [name]: beside this executable, else the first one in a directory of PATH. *)
let find name =
  let file = if Sys.win32 then name ^ ".exe" else name in
  let separator = if Sys.win32 then ';' else ':' in
  let path = try String.split_on_char separator (Sys.getenv "PATH") with Not_found -> [] in
  let directories = Filename.dirname Sys.executable_name :: List.filter (fun d -> d <> "") path in
  let is_program candidate = Sys.file_exists candidate && not (Sys.is_directory candidate) in
  List.find_opt is_program (List.map (fun d -> Filename.concat d file) directories)

let run name arguments =
  match find name with
  | None ->
      Printf.eprintf "formalrv: the program %s is not installed beside formalrv or on PATH\n" name;
      127
  | Some file -> (
      let pid =
        Unix.create_process file (Array.of_list (name :: arguments)) Unix.stdin Unix.stdout Unix.stderr
      in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED status -> status
      | Unix.WSIGNALED _ | Unix.WSTOPPED _ ->
          Printf.eprintf "formalrv: %s was stopped by a signal\n" name;
          1)

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [] ->
      usage stderr;
      exit 2
  | [ ("help" | "--help" | "-h") ] -> usage stdout
  | stage :: arguments -> (
      match List.find_opt (fun (known, _, _) -> known = stage) stages with
      | Some (_, name, _) -> exit (run name arguments)
      | None ->
          Printf.eprintf "formalrv: unknown stage %s\n\n" stage;
          usage stderr;
          exit 2)
