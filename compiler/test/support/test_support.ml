(* What several tests need: the files of the repository, starting a compiled program, a scratch directory, a search in a text. *)

(* The repository that holds the running test. *)
let repository =
  let start = Sys.getcwd () in
  lazy
    (let rec above directory =
       if Sys.file_exists (Filename.concat directory "FormalRV.lean") then directory
       else
         let parent = Filename.dirname directory in
         if parent = directory then failwith ("no repository above " ^ start) else above parent
     in
     above start)

(* A file of the repository: a stage of a paper, an example. *)
let repo path = Filename.concat (Lazy.force repository) path

(* `run` with the repository as the working directory: the `use` lines of a program name files from there. *)
let in_repository run =
  let here = Sys.getcwd () in
  Sys.chdir (Lazy.force repository);
  Fun.protect ~finally:(fun () -> Sys.chdir here) run

(* The current environment with `settings` added; a setting replaces a variable of the same name. *)
let environment settings =
  let set entry = List.exists (fun (name, _) -> String.starts_with ~prefix:(name ^ "=") entry) settings in
  let kept = List.filter (fun entry -> not (set entry)) (Array.to_list (Unix.environment ())) in
  Array.of_list (List.map (fun (name, value) -> name ^ "=" ^ value) settings @ kept)

(* A file's text with `\n` line ends; a program on Windows writes `\r\n` to its standard output. *)
let read_log path =
  let text = In_channel.with_open_bin path In_channel.input_all in
  String.concat "\n"
    (List.map
       (fun line ->
         if String.ends_with ~suffix:"\r" line then String.sub line 0 (String.length line - 1) else line)
       (String.split_on_char '\n' text))

(* `run_program ~env ~log program arguments`: the exit code (-1 when a signal ended the program) and everything the
   program printed on both outputs, which is also left in the file `log`. No shell is used, so the same call
   works on Linux, macOS and Windows. *)
let run_program ?(env = []) ~log program arguments =
  let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
  let child =
    Fun.protect
      ~finally:(fun () -> Unix.close out)
      (fun () ->
        Unix.create_process_env program
          (Array.of_list (program :: arguments))
          (environment env) Unix.stdin out out)
  in
  let code = match snd (Unix.waitpid [] child) with Unix.WEXITED code -> code | _ -> -1 in
  (code, read_log log)

(* The words of a command line whose words hold no spaces. *)
let words text = List.filter (( <> ) "") (String.split_on_char ' ' text)

(* `run` applied to the path of a new private directory, which is removed afterwards with the files in it. *)
let with_directory run =
  let directory = Filename.temp_dir ~perms:0o700 "formalrv-test-" "" in
  Fun.protect
    ~finally:(fun () ->
      Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
      Unix.rmdir directory)
    (fun () -> run directory)

(* `part` occurs in `text`. *)
let contains text part =
  let length = String.length part in
  let rec from i = i + length <= String.length text && (String.sub text i length = part || from (i + 1)) in
  from 0
