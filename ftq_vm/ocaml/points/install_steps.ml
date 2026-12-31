(* What a command prints, and the steps that the installs share. *)

open Verdict_json
open Point_names
open Point_json
open Point_paths
open Listing_facts
open Point_files
open Verdict_facts

(* An install that must not happen; nothing was changed. *)
exception Refused of string

(* What a command printed and its exit status. *)
type outcome = { code : int; out : string; err : string }

(* The failures an install or a recovery reports and survives. *)
let failure : exn -> string option = function Refused m -> Some m | e -> unreadable e

let reference (path : string) (root : string) (digest : string) : string =
  match below (resolve path) ~above:(resolve root) with
  | Some pieces -> json_lines 0 (Obj [ ("path", Str (String.concat "/" pieces)); ("md5", Str digest) ]) ^ "\n"
  | None -> raise (Refused (Printf.sprintf "%s: not below the repository root %s" path root))

let stage_names = String.concat "|" stage_extensions

(* Write `text` as the stage folder `stage` in the machine layout (the shared writer, so the split
   rule and the join check are the shared ones). *)
let write_stage (stage : string) (text : string) : unit =
  Artifact_io.write_file ~layout:Program_source.Machine stage text

let listing_text (listing : string) : string =
  if stage_extension listing = None then
    raise (Refused (Printf.sprintf "%s: a listing is a program stage NAME%s" listing stage_names));
  let text = Artifact_io.read_file listing in
  if not (String.is_valid_utf_8 text) then raise (Refused (listing ^ ": the listing is not UTF-8"));
  text

let beside (target : string) (tag : string) : string =
  parent target // Printf.sprintf ".%s.%s" (name target) tag

(* Create the folder `path`; the topmost folder this creates is returned, so that a failed install
   removes even the parents it made. *)
let make_folder (path : string) : string =
  let rec top p = if Sys.file_exists (parent p) || parent p = p then p else top (parent p) in
  let rec make p =
    if not (Sys.file_exists p) then (
      make (parent p);
      Unix.mkdir p 0o755)
  in
  let made = top path in
  if Sys.file_exists path then raise (Refused (path ^ ": exists")) else make path;
  made

let stated_verdict (vm_file : string option) : string =
  match vm_file with None -> refused | Some path -> vm_verdict (read_object path (ref []))

let vm_text (vm_json : string) (source : string) : string =
  let raw = read vm_json in
  if not (String.is_valid_utf_8 raw) then raise (Refused (vm_json ^ ": not UTF-8"));
  without_local_paths raw source
