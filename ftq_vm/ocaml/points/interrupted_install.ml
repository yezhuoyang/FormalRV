(* An install that was killed: finished or undone from the folders it left. *)

open Point_names
open Point_text
open Point_json
open Point_paths
open Point_files
open Point_checks
open Folder_moves
open Install_steps

(* An interrupted `install` of a sensitivity point: it makes one move, so its staging folder was
   never installed and is removed. *)
let recover_point (out : string) : string list =
  let staged = beside out "installing" in
  if not (Sys.file_exists staged) then []
  else
    match remove_tree staged with
    | Some failed -> raise (Refused ("leftover of an interrupted install could not be removed: " ^ failed))
    | None ->
        [ Printf.sprintf "removed %s (an interrupted install; nothing had been installed)" (name staged) ]

(* Finish or undo an interrupted `install-paper`, from the dot-folders it left (installing above).
   The actions taken, for the caller to print; [Refused] when the state is not one an interrupted
   run leaves. *)
let recover_paper (out : string) (stage : string) (root : string) : string list =
  let new_home = beside stage "installing" and new_point = beside out "installing" in
  let old_stage = beside stage "replaced" and old_point = beside out "replaced" in
  if not (List.exists Sys.file_exists [ new_home; new_point; old_stage; old_point ]) then []
  else begin
    let actions = ref [] in
    let remove path why =
      if Sys.file_exists path then begin
        (match remove_tree path with
        | Some failed ->
            raise
              (Refused
                 (Printf.sprintf "recovery stopped, %s could not be removed: %s; done so far: %s" why failed
                    (quoted_list (List.rev !actions))))
        | None -> ());
        actions := Printf.sprintf "removed %s (%s)" (name path) why :: !actions
      end
    in
    let back old target =
      rename old target;
      actions := Printf.sprintf "moved %s back to %s" (name old) (name target) :: !actions
    in
    let marker_file = new_home // marker in
    if not (is_file marker_file) then begin
      if Sys.file_exists old_stage || Sys.file_exists old_point then
        raise
          (Refused
             (Printf.sprintf
                "%s exists without the marker %s: not a state an interrupted install leaves; inspect it"
                (if Sys.file_exists old_stage then old_stage else old_point)
                marker_file));
      remove new_home "staged listing; the swap had not begun";
      remove new_point "staged point folder; the swap had not begun"
    end
    else begin
      let plan = read_object marker_file (ref []) in
      let had key = truthy (get plan key) in
      let waiting = Sys.file_exists (new_home // name stage) in
      if (not waiting) && (not (Sys.file_exists new_point)) && is_dir stage && is_dir out then begin
        (match check_point ~recorded:(stated_verdict (Some (out // verdict_name))) ~paper:true ~root out with
        | first :: _ ->
            raise
              (Refused
                 (Printf.sprintf
                    "both new folders are in place but the point does not pass its check (%s); the replaced \
                     folders are %s and %s; nothing was changed"
                    first (name old_stage) (name old_point)))
        | [] -> ());
        actions :=
          [ "the swap was complete and the installed point passes its check: completing the install" ];
        remove old_stage "the replaced listing";
        remove old_point "the replaced point folder";
        remove new_home "empty staging folder"
      end
      else begin
        actions := [ "the swap was interrupted: rolling back to the folders that were installed before" ];
        if had "had_old_point" then begin
          if Sys.file_exists old_point then (
            remove out "the new point folder";
            back old_point out)
        end
        else if Sys.file_exists out && not (Sys.file_exists new_point) then
          remove out "the new point folder; there was none before";
        if had "had_old_stage" then begin
          if Sys.file_exists old_stage then (
            remove stage "the new listing";
            back old_stage stage)
        end
        else if Sys.file_exists stage && not waiting then
          remove stage "the new listing; there was none before";
        remove new_point "staged point folder";
        remove new_home "staged listing"
      end
    end;
    List.rev !actions
  end
