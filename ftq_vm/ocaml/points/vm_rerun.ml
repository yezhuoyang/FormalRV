(* The VM run again on a stored point: level 3 (machine_point.ml). *)

open Verdict_json
open Point_names
open Point_text
open Point_json
open Point_paths
open Point_files
open Verdict_facts
open Point_checks
open Folder_moves

(* The caller's environment without the variables the VM reads (mode switches, limits, traces),
   and with `given`, the variables a stored verdict records (`replayed_variables`). *)
let vm_environment ?(given : string list = []) () : string array =
  Array.of_list
    (List.filter
       (fun binding ->
         let variable = String.uppercase_ascii binding in
         not (String.starts_with ~prefix:"FORMALRV_" variable || String.starts_with ~prefix:"V44_" variable))
       (Array.to_list (Unix.environment ()))
    @ given)

(* The variables of a stored verdict that a rerun gives the VM, and those it cannot give (recorded
   as `set`: the value held a path); or why the record is refused.  A name is a variable of the VM
   by its form (`FORMALRV_VM_` or `V44_`, then capitals, digits and `_`), so that nothing else of
   the run's environment is set from a stored file; the VM names the ones it reads in the verdict
   it prints, which is compared.  A value is a plain word.  A test hook of the VM
   (`FORMALRV_VM_TEST_`) makes no verdict to keep. *)
let replayed_variables (stored : (string * json) list) : (string list * string list, string) result =
  let plain c =
    match c with
    | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' | '.' | ',' | ':' | '+' | '-' -> true
    | _ -> false
  in
  let capital c = match c with 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false in
  let rec split given kept = function
    | [] -> Ok (List.rev given, List.rev kept)
    | recorded :: rest ->
        let variable, value = binding_of recorded in
        if
          not
            ((String.starts_with ~prefix:"FORMALRV_VM_" variable || String.starts_with ~prefix:"V44_" variable)
            && String.for_all capital variable)
        then
          Error
            (Printf.sprintf "%s records the variable %s, which is not a variable of the VM: nothing is run"
               verdict_name variable)
        else if String.starts_with ~prefix:"FORMALRV_VM_TEST_" variable then
          Error (Printf.sprintf "%s was made under the test hook %s: nothing is run" verdict_name variable)
        else if (not (String.contains recorded '=')) || not (String.for_all plain value) then
          Error
            (Printf.sprintf "%s records %s with a value that is not a plain word: nothing is run" verdict_name
               variable)
        else if value = "set" then split given (variable :: kept) rest
        else if List.exists (fun g -> fst (binding_of g) = variable) given then
          Error (Printf.sprintf "%s records the variable %s twice: nothing is run" verdict_name variable)
        else split (recorded :: given) kept rest
  in
  split [] [] (recorded_variables stored)

type vm_run = { answer : (string * json) list option; exit_code : int; printed : string }

(* Run the VM on a listing given by its name in `cwd`: default mode, the printed contracts required,
   with the variables `given` and none other of the VM's.
   An executable that cannot be started has answered nothing (exit status 126, the system's words). *)
let ask_vm ?(given : string list = []) (exe : string) ~(cwd : string) (listing : string) ~(machine : string)
    ~(inputs : string) (vm_args : string list) : vm_run =
  let exe = resolve exe in
  let scratch = fresh_folder "point_folder_run_" in
  Fun.protect
    ~finally:(fun () -> ignore (remove_folder scratch))
    (fun () ->
      let out_path = scratch // "stdout" and err_path = scratch // "stderr" in
      let create path = Unix.openfile path [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
      let nothing = Unix.openfile Filename.null [ Unix.O_RDONLY ] 0 in
      let out = create out_path and err = create err_path in
      let here = Sys.getcwd () in
      let started =
        Fun.protect
          ~finally:(fun () ->
            Unix.chdir here;
            List.iter Unix.close [ nothing; out; err ])
          (fun () ->
            try
              Unix.chdir cwd;
              Ok
                (Unix.create_process_env exe
                   (Array.of_list
                      ([ exe; listing; "--json"; "--require-specs"; "--machine"; machine; "--inputs"; inputs ]
                      @ vm_args))
                   (vm_environment ~given ()) nothing out err)
            with Unix.Unix_error (e, f, a) -> Error (Printf.sprintf "%s %s: %s" f a (Unix.error_message e)))
      in
      match started with
      | Error message -> { answer = None; exit_code = 126; printed = message }
      | Ok pid ->
          let exit_code =
            match snd (Unix.waitpid [] pid) with
            | Unix.WEXITED n -> n
            | Unix.WSIGNALED s | Unix.WSTOPPED s -> -s
          in
          let printed = read out_path in
          let answer =
            match if String.is_valid_utf_8 printed then parse_json printed else Null with
            | Obj fields -> Some fields
            | _ | (exception Bad _) -> None
          in
          { answer; exit_code; printed = printed ^ read err_path })

(* Is `exe` a VM, and the VM of this tree?  It is given a listing it has never seen (a random number
   in the machine block) and must report that listing's md5, default mode, and the tree's source
   hashes.  A program that prints a stored verdict cannot answer. *)
let challenge (exe : string) (root : string) : string list =
  let folder = fresh_folder "point_folder_challenge_" in
  Fun.protect
    ~finally:(fun () -> ignore (remove_folder folder))
    (fun () ->
      let state = Random.State.make_self_init () in
      let number = 1_000_000_000 + Random.State.int state 1_000_000_000 in
      let machine = Printf.sprintf "machine { qubits: %d total }\n" number in
      let text = machine ^ "program:\n  skip\n" in
      write (folder // "c.sysprog") text;
      write (folder // "c.machine") machine;
      write (folder // "c.inputs") "";
      let run =
        ask_vm exe ~cwd:folder "c.sysprog" ~machine:(folder // "c.machine") ~inputs:(folder // "c.inputs") []
      in
      match run.answer with
      | None ->
          [
            Printf.sprintf "the executable printed no JSON object for a fresh listing (exit %d): not the VM"
              run.exit_code;
          ]
      | Some answer ->
          provenance_errors ~what:"answer of the executable to a fresh listing" answer root
            ~machine_md5:(Some (md5 machine))
            ~inputs_md5:(Some (md5 ""))
            ~listing_md5:(Some (md5 text)))

(* A program the system runs itself, by the first bytes of the file (PE, ELF, Mach-O): a script is
   none, under any name. *)
let is_program (path : string) : bool =
  match read path with
  | bytes ->
      List.exists
        (fun magic ->
          String.length bytes >= String.length magic && String.sub bytes 0 (String.length magic) = magic)
        [
          "MZ";
          "\x7fELF";
          "\xfe\xed\xfa\xce";
          "\xfe\xed\xfa\xcf";
          "\xce\xfa\xed\xfe";
          "\xcf\xfa\xed\xfe";
          "\xca\xfe\xba\xbe";
        ]
  | exception Sys_error _ -> false

(* Run the VM on the point and compare its JSON with the stored verdict (level 3): the errors, and
   what was run. *)
let rerun ?(paper = false) ?(vm_args : string list = []) ~(root : string) (folder : string) (vm_exe : string)
    : string list * (string * json) list =
  let errors = ref [] in
  match point_parts folder root paper errors with
  | Some { machine_path; inputs_path; stage_path = Some stage; _ } ->
      if not (is_file vm_exe) then ([ vm_exe ^ ": no such VM executable" ], [])
      else if List.mem (String.lowercase_ascii (Filename.extension vm_exe)) scripts || not (is_program vm_exe)
      then
        ( [
            Printf.sprintf "%s: a script is not the VM; give the binary built from %s" vm_exe
              (List.assoc "vm_source_sha1" vm_sources);
          ],
          [] )
      else begin
        let stored_verdict = read_object (folder // verdict_name) errors in
        let refused, (given, not_given) =
          match replayed_variables stored_verdict with
          | Ok lists -> (false, lists)
          | Error why ->
              add errors why;
              (true, ([], []))
        in
        let info =
          [
            ("vm_binary_sha1", Str (sha1 (read vm_exe)));
            ( "vm_arguments",
              strings
                ([
                   name stage;
                   "--json";
                   "--require-specs";
                   "--machine";
                   name machine_path;
                   "--inputs";
                   name inputs_path;
                 ]
                @ vm_args) );
            ("vm_variables", strings given);
            ("vm_variables_not_given", strings not_given);
          ]
        in
        if not refused then add_all errors (challenge vm_exe root);
        if !errors <> [] then (found errors, info)
        else begin
          let stage = resolve stage in
          let run =
            ask_vm ~given vm_exe ~cwd:(parent stage) (name stage) ~machine:(resolve machine_path)
              ~inputs:(resolve inputs_path) vm_args
          in
          let info = info @ [ ("vm_exit", Num (string_of_int run.exit_code)) ] in
          match run.answer with
          | None ->
              let shown =
                if String.length run.printed > 300 then String.sub run.printed 0 300 else run.printed
              in
              ([ Printf.sprintf "the VM printed no JSON object (exit %d): %s" run.exit_code shown ], info)
          | Some fresh ->
              let stored = comparable stored_verdict and fresh = comparable fresh in
              (* a field that one verdict lacks and the other holds as null is no named difference, and
             still the two are not equal *)
              let differ k =
                match (get stored k, get fresh k) with
                | Some a, Some b -> not (json_equal a b)
                | (None | Some Null), (None | Some Null) -> false
                | _ -> true
              in
              (match
                 ( json_equal (Obj stored) (Obj fresh),
                   List.filter differ (sorted_unique (List.map fst stored @ List.map fst fresh)) )
               with
              | true, _ -> ()
              | false, keys ->
                  let short j =
                    let t = json_line_opt j in
                    if String.length t > 80 then String.sub t 0 80 else t
                  in
                  add errors
                    (Printf.sprintf "%s is not what the VM prints now (%d fields differ: %s)" verdict_name
                       (List.length keys)
                       (String.concat "; "
                          (List.map
                             (fun k ->
                               Printf.sprintf "%s: stored %s, fresh %s" k
                                 (short (get stored k))
                                 (short (get fresh k)))
                             (take 4 keys)))));
              (found errors, info)
        end
      end
  | _ -> (found errors @ [ "nothing to run: the point has no listing" ], [])
