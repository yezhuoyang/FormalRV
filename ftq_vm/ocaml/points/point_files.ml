(* The JSON files of a point folder and the files that they name. *)

open Verdict_json
open Point_names
open Point_json
open Point_paths

(* The errors of a check, in the order they are found. *)
type errors = string list ref

let add (errors : errors) (message : string) : unit = errors := message :: !errors
let add_all (errors : errors) (messages : string list) : unit = List.iter (add errors) messages
let found (errors : errors) : string list = List.rev !errors

let read_object (path : string) (errors : errors) : (string * json) list =
  match
    let text = read path in
    if String.is_valid_utf_8 text then parse_json text else raise (Bad "not UTF-8")
  with
  | Obj fields -> fields
  | _ ->
      add errors (name path ^ ": not a JSON object");
      []
  | exception (Bad m | Sys_error m) ->
      add errors (Printf.sprintf "%s: not a JSON object (%s)" (name path) m);
      []

(* `/x`, `\x`, `C:...`: a path that is not from the repository root. *)
let rooted (path : string) : bool =
  let n = String.length path in
  (n >= 1 && (path.[0] = '/' || path.[0] = '\\'))
  || n >= 2
     && path.[1] = ':'
     && ((path.[0] >= 'a' && path.[0] <= 'z') || (path.[0] >= 'A' && path.[0] <= 'Z'))

(* The path a `*.ref.json` names (below `root`), after checking the recorded md5 of a file. *)
let referenced (folder : string) (ref_name : string) (root : string) (errors : errors) : string option =
  let reference = read_object (folder // ref_name) errors in
  match get reference "path" with
  | Some (Str rel)
    when rel <> ""
         && (not (rooted rel))
         && (not (List.mem ".." (String.split_on_char '/' rel)))
         && not (String.contains rel '\\') ->
      let target = plain (root // rel) in
      if not (Sys.file_exists target) then (
        add errors (Printf.sprintf "%s: %s does not exist" ref_name rel);
        None)
      else begin
        (if is_file target then
           let actual = md5 (read target) in
           if get reference "md5" <> Some (Str actual) then
             add errors
               (Printf.sprintf "%s: md5 of %s is %s, recorded %s" ref_name rel actual
                  (shown_bare (get reference "md5"))));
        Some target
      end
  | _ ->
      add errors (ref_name ^ ": \"path\" must be a /-separated path from the repository root");
      None
