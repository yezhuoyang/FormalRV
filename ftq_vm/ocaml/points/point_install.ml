(* The commands that write a point folder: install, install-paper and recover. *)

open Verdict_json
open Point_names
open Point_text
open Point_json
open Point_paths
open Point_checks
open Point_neighbours
open Folder_moves
open Install_steps
open Interrupted_install

let evidence_stored =
  "consistency of the stored files (levels 1 and 2); run `verify --rerun VM_EXE` for the VM itself"

let finish ?(leftovers : string list = []) (out : string) (verdict : string) (recovered : string list) :
    outcome =
  let is_validated = verdict = validated in
  let status =
    (if is_validated then "INSTALLED" else "INSTALLED_NOT_VALIDATED")
    ^ if leftovers <> [] then "_WITH_LEFTOVER" else ""
  in
  {
    code = (if leftovers <> [] then 3 else 0);
    out =
      json_lines 0
        (Obj
           ([
              ("status", Str status);
              ("folder", Str out);
              ("verdict", Str verdict);
              ("evidence", Str evidence_stored);
            ]
           @ (if recovered <> [] then [ ("recovered_first", strings recovered) ] else [])
           @ if leftovers <> [] then [ ("leftover", strings leftovers) ] else []))
      ^ "\n";
    err =
      ((if is_validated then ""
        else
          Printf.sprintf "NOT VALIDATED: %s holds the verdict %s; record it in the index of the points\n" out
            verdict)
      ^
      if leftovers = [] then ""
      else
        Printf.sprintf
          "INSTALLED, WITH LEFTOVER: the new folders are in place; remove by hand or run `recover`: %s\n"
          (quoted_list leftovers));
  }

let not_installed (errors : string list) (recovered : string list) : outcome =
  {
    code = 1;
    out = "";
    err =
      json_lines 0
        (Obj
           ([ ("status", Str "NOT_INSTALLED"); ("errors", strings errors) ]
           @ if recovered <> [] then [ ("recovered_first", strings recovered) ] else []))
      ^ "\n";
  }

type sources = {
  machine : string;
  inputs : string;
  compile_report : string;
  listing : string option; (* with `vm_json`, or neither: a refused compile *)
  vm_json : string option;
  accept_refusal : bool;
}

let given (option : string option) : string option = match option with Some "" -> None | given -> given

(* Install a sensitivity point: `out` is <paper>/Resource/Sensitivity/<point>, `point` names its
   machine file and its stage folder. *)
let install ~(root : string) ~(point : string) (sources : sources) (out : string) : outcome =
  let made = ref [] and recovered = ref [] and verdict = ref "" in
  let errors =
    try
      let listing = given sources.listing and vm_json = given sources.vm_json in
      if listing = None <> (vm_json = None) then
        raise (Refused "give --listing and --vm-json together (a refused compile has neither)");
      if
        point = "" || point = "." || point = ".."
        || String.exists (fun c -> c = '/' || c = '\\' || c = ':') point
      then
        raise
          (Refused
             (Printf.sprintf "--name %s: the name of the point's machine file and stage folder, not a path"
                point));
      recovered := recover_point out;
      if Sys.file_exists out then
        raise (Refused (out ^ " exists: a point folder is installed once; remove it to reinstall"));
      verdict := stated_verdict vm_json;
      if !verdict <> validated && not sources.accept_refusal then
        raise
          (Refused
             (Printf.sprintf
                "the verdict is %s, not %s: a refused point is installed only with --accept-refusal, and is \
                 then recorded as refused in the index of the points"
                !verdict validated));
      let machine = read sources.machine in
      (match neighbour_errors ~machine out root with
      | [] -> ()
      | near -> raise (Refused (String.concat "\n" near)));
      let staged = beside out "installing" in
      made := [ make_folder staged ];
      write (staged // (point ^ machine_suffix)) machine;
      write (staged // inputs_ref) (reference sources.inputs root (md5 (read sources.inputs)));
      write (staged // report_name) (read sources.compile_report);
      (match (listing, vm_json) with
      | Some listing, Some vm_json ->
          let text = listing_text listing in
          let stage = staged // (point ^ Program_source.suffix_of listing) in
          write_stage stage text;
          write (staged // verdict_name) (vm_text vm_json (name stage))
      | _ -> ());
      let errors = check_point ~recorded:!verdict ~root staged in
      if errors = [] then rename staged out;
      errors
    with e when failure e <> None -> String.split_on_char '\n' (Option.get (failure e))
  in
  List.iter
    (fun path ->
      if Sys.file_exists path && (errors <> [] || ends_with ".installing" path) then ignore (remove_tree path))
    !made;
  if errors <> [] then not_installed errors !recovered else finish out !verdict !recovered

(* Install the paper point `out` (<paper>/Resource/Reports/PaperPoint) and its listing `stage` (at
   the paper root) together.  Atomic up to the last check (installing above). *)
let install_paper ~(root : string) ~(stage : string) ?(replace = false) (sources : sources) (out : string) :
    outcome =
  let made = ref [] and moved = ref [] and recovered = ref [] and verdict = ref "" in
  let new_home = beside stage "installing" and new_point = beside out "installing" in
  let old_stage = beside stage "replaced" and old_point = beside out "replaced" in
  let kept = ref false in
  let errors =
    try
      if stage_extension stage = None then
        raise (Refused (Printf.sprintf "%s: a stage folder is named NAME%s" stage stage_names));
      recovered := recover_paper out stage root;
      if Sys.file_exists stage && ((not (is_stage_folder stage)) || is_link stage) then
        raise (Refused (stage ^ ": exists and is not a stage folder of its own"));
      if Sys.file_exists out && not replace then
        raise (Refused (out ^ " exists: give --replace to install a new paper point over it"));
      let machine = read sources.machine and inputs = read sources.inputs in
      let listing, vm_json =
        match (given sources.listing, given sources.vm_json) with
        | Some listing, Some vm_json -> (listing, vm_json)
        | _ -> raise (Refused "a paper point needs --listing and --vm-json")
      in
      let text = listing_text listing in
      verdict := stated_verdict (Some vm_json);
      if !verdict <> validated && not sources.accept_refusal then
        raise
          (Refused
             (Printf.sprintf
                "the verdict is %s, not %s: a refused paper point is installed only with --accept-refusal"
                !verdict validated));
      let references =
        [
          (machine_ref, reference sources.machine root (md5 machine));
          (inputs_ref, reference sources.inputs root (md5 inputs));
          (listing_ref, reference stage root (md5 text));
        ]
      in
      let new_stage = new_home // name stage in
      made := [ make_folder new_home ];
      write_stage new_stage text;
      made := !made @ [ make_folder new_point ];
      List.iter (fun (file, data) -> write (new_point // file) data) references;
      write (new_point // report_name) (read sources.compile_report);
      write (new_point // verdict_name) (vm_text vm_json (name stage));
      (match check_point ~recorded:!verdict ~paper:true ~stage_at:new_stage ~root new_point with
      | [] -> ()
      | errors -> raise (Refused (String.concat "\n" errors)));
      write (new_home // marker)
        (json_line
           (Obj
              [
                ("had_old_stage", Bool (Sys.file_exists stage)); ("had_old_point", Bool (Sys.file_exists out));
              ]));
      List.iter
        (fun (target, old, fresh) ->
          if Sys.file_exists target then (
            rename target old;
            moved := (old, target) :: !moved);
          rename fresh target;
          moved := (target, fresh) :: !moved)
        [ (stage, old_stage, new_stage); (out, old_point, new_point) ];
      match check_point ~recorded:!verdict ~paper:true ~root out with
      | [] -> []
      | errors -> raise (Refused (String.concat "\n" errors))
    with e when failure e <> None -> (
      let errors = String.split_on_char '\n' (Option.get (failure e)) in
      (* put everything back, the last move first; if that fails the dot-folders and the marker stay
         for `recover` *)
      try
        List.iter (fun (now, was) -> if Sys.file_exists now then move now was) !moved;
        errors
      with e when failure e <> None ->
        kept := true;
        errors
        @ [
            Printf.sprintf
              "the folders could not be put back (%s): the staging folders and the marker are kept; run \
               `recover`"
              (Option.get (failure e));
          ])
  in
  if errors <> [] then begin
    if not !kept then List.iter (fun path -> ignore (remove_tree path)) !made;
    not_installed errors !recovered
  end
  else begin
    (* The new folders are installed and checked.  What follows only tidies up and never undoes the install. *)
    let leftovers = List.filter_map remove_tree [ old_stage; old_point ] in
    (* the marker stays with a leftover, so that `recover` can finish the tidying *)
    let leftovers = if leftovers = [] then List.filter_map remove_tree [ new_home ] else leftovers in
    finish ~leftovers out !verdict !recovered
  end

let recover ~(root : string) ?(stage : string option) (out : string) : outcome =
  match match given stage with Some stage -> recover_paper out stage root | None -> recover_point out with
  | actions ->
      {
        code = 0;
        out =
          json_lines 0
            (Obj
               [
                 ("status", Str (if actions <> [] then "RECOVERED" else "NOTHING_TO_RECOVER"));
                 ("actions", strings actions);
               ])
          ^ "\n";
        err = "";
      }
  | exception e when failure e <> None ->
      {
        code = 1;
        out = "";
        err =
          json_lines 0
            (Obj
               [
                 ("status", Str "NOT_RECOVERED");
                 ("errors", strings (String.split_on_char '\n' (Option.get (failure e))));
               ])
          ^ "\n";
      }
