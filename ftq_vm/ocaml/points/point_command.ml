(* The commands that read a point folder, and the command line. *)

open Verdict_json
open Point_names
open Point_json
open Point_paths
open Machine_block
open Listing_facts
open Point_files
open Point_checks
open Point_neighbours
open Vm_rerun
open Install_steps
open Point_install

let evidence_levels =
  "consistency of the stored files (levels 1 and 2): does not show that a VM wrote vm.json"

(* The defects a check finds; a file or folder the system does not let it read is one. *)
let read_through (check : unit -> 'a) (unread : string list -> 'a) : 'a =
  try check ()
  with e when unreadable e <> None -> unread [ "the point could not be read: " ^ Option.get (unreadable e) ]

let verify ~(root : string) ?(paper = false) ?(recorded : string option) ?(vm_exe : string option)
    ?(vm_args : string list = []) (folder : string) : outcome =
  let errors =
    read_through
      (fun () ->
        check_point ?recorded ~paper ~root folder
        @ if (not paper) && is_dir folder then neighbour_errors folder root else [])
      (fun unread -> unread)
  in
  let errors, info, evidence =
    match given vm_exe with
    | Some vm_exe when errors = [] ->
        let more, info =
          read_through (fun () -> rerun ~paper ~vm_args ~root folder vm_exe) (fun unread -> (unread, []))
        in
        ( more,
          info,
          if more = [] then "the VM was run again and printed the stored verdict (level 3)"
          else "the VM run did NOT reproduce the stored verdict" )
    | _ -> (errors, [], evidence_levels)
  in
  {
    code = (if errors = [] then 0 else 1);
    out =
      json_lines 0
        (Obj
           ([
              ("status", Str (if errors = [] then "PASS" else "FAIL"));
              ("folder", Str folder);
              ("verdict", Str (match given recorded with Some verdict -> verdict | None -> validated));
              ("evidence", Str evidence);
            ]
           @ info
           @ [ ("errors", strings errors) ]))
      ^ "\n";
    err = "";
  }

(* What scripts/check_audit_layout.py reads of one point: the defects of levels 1 and 2 (no
   neighbour rule: the script compares the points of a paper itself), with `vm_exe` and no defect
   those of level 3, whether a verdict is stored, the machine's identity ([machine_identity], as its
   md5) and, for a paper point, the path its listing reference names. *)
let facts ~(root : string) ?(paper = false) ?(recorded : string option) ?(vm_exe : string option)
    ?(vm_args : string list = []) (folder : string) : outcome =
  let errors = read_through (fun () -> check_point ?recorded ~paper ~root folder) (fun unread -> unread) in
  let stored = is_file (folder // verdict_name) in
  let listed =
    paper || (is_dir folder && Array.exists (fun n -> is_stage_folder (folder // n)) (Sys.readdir folder))
  in
  let run_again = stored && listed && errors = [] && given vm_exe <> None in
  let errors =
    if run_again then
      read_through
        (fun () -> fst (rerun ~paper ~vm_args ~root folder (Option.get vm_exe)))
        (fun unread -> unread)
    else errors
  in
  let or_null = function Some text -> Str text | None -> Null in
  {
    code = 0;
    out =
      json_lines 0
        (Obj
           [
             ("folder", Str folder);
             ("errors", strings errors);
             ("verdict_stored", Bool stored);
             ("rerun", Bool run_again);
             ( "machine_identity",
               or_null
                 (Option.map
                    (fun machine -> md5 (machine_identity machine))
                    (point_machine ~paper folder root)) );
             ( "listing",
               or_null
                 (match if paper then get (read_object (folder // listing_ref) (ref [])) "path" else None with
                 | Some (Str path) -> Some path
                 | _ -> None) );
           ])
      ^ "\n";
    err = "";
  }

let index (readme : string) : outcome =
  {
    code = 0;
    out =
      json_lines 0 (Obj (List.map (fun (point, verdict) -> (point, Str verdict)) (index_verdicts readme)))
      ^ "\n";
    err = "";
  }

let usage =
  "usage: point_folder install OUT_DIR --root DIR --name NAME --machine FILE --inputs FILE\n\
  \                            --compile-report FILE [--listing STAGE --vm-json FILE] [--accept-refusal]\n\
  \       point_folder install-paper OUT_DIR --root DIR --stage PAPER_ROOT/NAME.<ext> --machine FILE\n\
  \                            --inputs FILE --listing STAGE --compile-report FILE --vm-json FILE\n\
  \                            [--accept-refusal] [--replace]\n\
  \       point_folder verify DIR --root DIR [--paper] [--recorded VERDICT] [--rerun VM_EXE [--vm-arg ARG]...]\n\
  \       point_folder recover OUT_DIR --root DIR [--stage PAPER_ROOT/NAME.<ext>]\n\
  \       point_folder facts DIR --root DIR [--paper] [--recorded VERDICT] [--rerun VM_EXE [--vm-arg ARG]...]\n\
  \       point_folder index README\n\
  \   every command but `index` needs --root DIR: the repository the paths in *.ref.json are read\n\
  \   from and whose VM sources a stored verdict must come from\n\
  \   facts: the defects of levels 1 and 2 (with --rerun, of level 3) and what\n\
  \          scripts/check_audit_layout.py reads of a point, as one JSON object; exit 0\n\
  \   index: the recorded verdict of each point, from the first table of README with the columns\n\
  \          `point` and `verdict`, as one JSON object\n\
  \   exit status: 0 installed / verified / recovered; 1 refused, nothing changed; 3 installed, a\n\
  \   leftover remains; 2 a command line this tool does not read"

exception Usage of string

type arguments = { positional : string list; values : (string * string) list; switches : string list }

(* `--option VALUE`, `--option=VALUE`, `--switch`, and the other words in order. *)
let arguments ~(valued : string list) ~(switches : string list) (words : string list) : arguments =
  let rec go parsed = function
    | [] -> { parsed with positional = List.rev parsed.positional; values = List.rev parsed.values }
    | word :: rest when String.length word > 2 && String.sub word 0 2 = "--" ->
        let option, inline =
          match String.index_opt word '=' with
          | Some at -> (String.sub word 0 at, Some (String.sub word (at + 1) (String.length word - at - 1)))
          | None -> (word, None)
        in
        if List.mem option switches && inline = None then
          go { parsed with switches = option :: parsed.switches } rest
        else if List.mem option valued then
          match (inline, rest) with
          | Some value, _ -> go { parsed with values = (option, value) :: parsed.values } rest
          | None, value :: rest -> go { parsed with values = (option, value) :: parsed.values } rest
          | None, [] -> raise (Usage (Printf.sprintf "argument %s: expected one argument" option))
        else raise (Usage ("unrecognized arguments: " ^ word))
    | word :: rest -> go { parsed with positional = word :: parsed.positional } rest
  in
  go { positional = []; values = []; switches = [] } words

let command (words : string list) : outcome =
  let one (parsed : arguments) what =
    match parsed.positional with [ path ] -> plain path | _ -> raise (Usage ("give one " ^ what))
  in
  let value (parsed : arguments) option =
    List.fold_left (fun found (o, v) -> if o = option then Some v else found) None parsed.values
  in
  let required parsed option =
    match value parsed option with
    | Some v -> v
    | None -> raise (Usage ("the following arguments are required: " ^ option))
  in
  let switch (parsed : arguments) option = List.mem option parsed.switches in
  (* (no default: a point is judged against the repository the caller names, never against the one that
     happens to hold it) *)
  let root parsed = required parsed "--root" in
  let vm_args (parsed : arguments) =
    List.filter_map (fun (o, v) -> if o = "--vm-arg" then Some v else None) parsed.values
  in
  let sources parsed =
    {
      machine = required parsed "--machine";
      inputs = required parsed "--inputs";
      compile_report = required parsed "--compile-report";
      listing = value parsed "--listing";
      vm_json = value parsed "--vm-json";
      accept_refusal = switch parsed "--accept-refusal";
    }
  in
  try
    match words with
    | _ when List.mem "--help" words || List.mem "-h" words -> { code = 0; out = usage ^ "\n"; err = "" }
    | "install" :: rest ->
        let parsed =
          arguments
            ~valued:
              [ "--machine"; "--inputs"; "--compile-report"; "--listing"; "--vm-json"; "--name"; "--root" ]
            ~switches:[ "--accept-refusal" ] rest
        in
        let out = one parsed "OUT_DIR" in
        install ~root:(root parsed) ~point:(required parsed "--name") (sources parsed) out
    | "install-paper" :: rest ->
        let parsed =
          arguments
            ~valued:
              [ "--machine"; "--inputs"; "--compile-report"; "--listing"; "--vm-json"; "--stage"; "--root" ]
            ~switches:[ "--accept-refusal"; "--replace" ] rest
        in
        let out = one parsed "OUT_DIR" in
        ignore (required parsed "--listing", required parsed "--vm-json");
        install_paper ~root:(root parsed)
          ~stage:(plain (required parsed "--stage"))
          ~replace:(switch parsed "--replace") (sources parsed) out
    | (("verify" | "facts") as command) :: rest ->
        let parsed =
          arguments ~valued:[ "--recorded"; "--rerun"; "--vm-arg"; "--root" ] ~switches:[ "--paper" ] rest
        in
        let folder = one parsed "DIR" in
        (if command = "verify" then verify else facts)
          ~root:(root parsed) ~paper:(switch parsed "--paper") ?recorded:(value parsed "--recorded")
          ?vm_exe:(value parsed "--rerun") ~vm_args:(vm_args parsed) folder
    | "recover" :: rest ->
        let parsed = arguments ~valued:[ "--stage"; "--root" ] ~switches:[] rest in
        let out = one parsed "OUT_DIR" in
        recover ~root:(root parsed) ?stage:(Option.map plain (given (value parsed "--stage"))) out
    | "index" :: rest -> index (one (arguments ~valued:[] ~switches:[] rest) "README")
    | _ -> raise (Usage "give a command: install, install-paper, verify, recover, facts or index")
  with
  | Usage message -> { code = 2; out = ""; err = Printf.sprintf "%s\npoint_folder: %s\n" usage message }
  | e when failure e <> None ->
      { code = 1; out = ""; err = Printf.sprintf "point_folder: %s\n" (Option.get (failure e)) }
