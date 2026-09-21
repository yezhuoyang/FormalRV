(** Guarded replacement of generated artifacts. The completed temporary file is
    created beside its destination, so replacement stays on one filesystem.
    No failure path deletes or truncates the destination. *)
exception Changed of string

(** Program formats use # to end of line as a comment. Keep diagnostics in
    compiler output and reports, never in the reviewable program artifact. *)
let without_comments text =
  String.split_on_char '\n' text
  |> List.filter_map (fun line ->
      match String.index_opt line '#' with
      | None -> Some line
      | Some at ->
          let code = String.sub line 0 at in
          if String.trim code = "" then None else
          let last = ref (String.length code) in
          while !last > 0 && List.mem code.[!last - 1] [' ';'\t';'\r'] do decr last done;
          Some (String.sub code 0 !last))
  |> String.concat "\n"

let program_contents target contents =
  if List.exists (Filename.check_suffix target) [".prog";".qppm";".qec";".sysprog"]
  then without_comments contents else contents

let ends_with suffix text =
  let n = String.length text and k = String.length suffix in
  n >= k && String.sub text (n-k) k = suffix

let transient = function
  | Unix.Unix_error ((Unix.EACCES | Unix.EAGAIN | Unix.EBUSY | Unix.EINTR | Unix.EINVAL),_,_) -> true
  | Sys_error message ->
      List.exists (fun suffix -> ends_with suffix message)
        ["Permission denied";"Resource temporarily unavailable";"Device or resource busy"
        ;"Interrupted system call";"Invalid argument"]
  | _ -> false

let retry ?(pause = Unix.sleepf) operation =
  let rec attempt remaining delay =
    try operation () with
    | error when remaining > 0 && transient error ->
        pause delay;
        attempt (remaining-1) (delay*.2.) in
  attempt 5 0.02

let read_file path = retry (fun () ->
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
    really_input_string channel (in_channel_length channel)))

let read_optional path =
  (* A permission/sharing error is not evidence that a target is absent. *)
  match retry (fun () -> Unix.lstat path) with
  | _ -> Some (read_file path)
  | exception Unix.Unix_error (Unix.ENOENT,_,_) -> None

let remove_temp path = try Sys.remove path with Sys_error _ -> ()

let prepare_temp ?pause target contents =
  let contents = program_contents target contents in
  let path,channel = retry ?pause (fun () ->
    Filename.open_temp_file ~temp_dir:(Filename.dirname target)
      ~mode:[Open_binary] ".qppmc-install-" ".tmp") in
  try
    Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () ->
      output_string channel contents;
      flush channel;
      Unix.fsync (Unix.descr_of_out_channel channel);
      close_out channel);
    path
  with error -> remove_temp path; raise error

let write_file target contents =
  let temporary = prepare_temp target contents in
  Fun.protect ~finally:(fun () -> remove_temp temporary) (fun () ->
    retry (fun () -> Unix.rename temporary target))

let replace_if_unchanged ?(rename = Unix.rename) ?(pause = Unix.sleepf)
    ~source_path ~source_before ~target_path ~target_before ~contents () =
  let temporary = prepare_temp ~pause target_path contents in
  Fun.protect ~finally:(fun () -> remove_temp temporary) (fun () ->
    retry ~pause (fun () ->
      (* A failed rename may have yielded to an editor. Revalidate on every
         attempt, after the temporary file is complete and closed. *)
      if read_file source_path <> source_before then raise (Changed "source");
      if read_optional target_path <> target_before then raise (Changed "target");
      rename temporary target_path))
