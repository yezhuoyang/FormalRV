(* Folders made, moved and removed; a test can make a move or a removal fail. *)

open Point_paths
open Listing_facts

let fresh_folder (prefix : string) : string =
  let rec pick k =
    let path = Filename.get_temp_dir_name () // Printf.sprintf "%s%d_%d" prefix (Unix.getpid ()) k in
    match Unix.mkdir path 0o700 with
    | () -> path
    | exception Unix.Unix_error (Unix.EEXIST, _, _) -> pick (k + 1)
  in
  pick 0

(* Remove a folder, read-only files included.  Only a folder of its own is gone into; a link or a
   junction is removed itself, never what it leads to. *)
let rec remove_entry (path : string) : unit =
  let writable operation =
    try operation path
    with Unix.Unix_error _ ->
      (try Unix.chmod path 0o700 with Unix.Unix_error _ -> ());
      Artifact_io.retry (fun () -> operation path)
  in
  if own_folder path then begin
    Array.iter (fun n -> remove_entry (path // n)) (Sys.readdir path);
    writable Unix.rmdir
  end
  else if is_dir path then try Unix.rmdir path with Unix.Unix_error _ -> Unix.unlink path
  else writable Unix.unlink

(* Remove a folder; the error text when something of it remains. *)
let remove_folder (path : string) : string option =
  if not (Sys.file_exists path || is_link path) then None
  else if is_link path then Some (path ^ ": is a link or junction; it is not removed")
  else if not (is_dir path) then Some (path ^ ": not a folder")
  else
    match remove_entry path with
    | () -> None
    | exception e -> ( match unreadable e with Some m -> Some (path ^ ": " ^ m) | None -> raise e)

let move (src : string) (dst : string) : unit = Artifact_io.retry (fun () -> Unix.rename src dst)

(* The one place an install or a recovery removes a folder, and the one place it moves one (a test
   replaces them to make a removal or a move fail). *)
let remove_gate : (string -> string option) ref = ref remove_folder
let rename_gate : (string -> string -> unit) ref = ref move
let remove_tree (path : string) : string option = !remove_gate path
let rename (src : string) (dst : string) : unit = !rename_gate src dst
