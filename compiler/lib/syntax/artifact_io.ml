(** Guarded replacement of generated artifacts. The completed temporary file is created beside its
    destination, so replacement stays on one filesystem. No failure path deletes or truncates the destination.
*)
exception Changed of string

(** Program formats use # to end of line as a comment. Keep diagnostics in compiler output and reports, never
    in the reviewable program artifact. *)
let without_comments text =
  String.split_on_char '\n' text
  |> List.filter_map (fun line ->
         match String.index_opt line '#' with
         | None -> Some line
         | Some at ->
             let code = String.sub line 0 at in
             if String.trim code = "" then None
             else
               let last = ref (String.length code) in
               while !last > 0 && List.mem code.[!last - 1] [ ' '; '\t'; '\r' ] do
                 decr last
               done;
               Some (String.sub code 0 !last))
  |> String.concat "\n"

let program_contents target contents =
  if List.exists (Filename.check_suffix target) [ ".prog"; ".qppm"; ".qec"; ".sysprog" ] then
    without_comments contents
  else contents

let ends_with suffix text =
  let n = String.length text and k = String.length suffix in
  n >= k && String.sub text (n - k) k = suffix

let transient = function
  | Unix.Unix_error ((Unix.EACCES | Unix.EAGAIN | Unix.EBUSY | Unix.EINTR | Unix.EINVAL), _, _) -> true
  | Sys_error message ->
      List.exists
        (fun suffix -> ends_with suffix message)
        [
          "Permission denied";
          "Resource temporarily unavailable";
          "Device or resource busy";
          "Interrupted system call";
          "Invalid argument";
        ]
  | _ -> false

let retry ?(pause = Unix.sleepf) operation =
  let rec attempt remaining delay =
    try operation ()
    with error when remaining > 0 && transient error ->
      pause delay;
      attempt (remaining - 1) (delay *. 2.)
  in
  attempt 5 0.02

(* A program stage may be a source folder (Program_source): its text is the listed members joined. *)
let read_file path =
  retry (fun () ->
      if Program_source.is_stage path && Program_source.is_folder path then Program_source.join path
      else
        let channel = open_in_bin path in
        Fun.protect
          ~finally:(fun () -> close_in_noerr channel)
          (fun () -> really_input_string channel (in_channel_length channel)))

let read_optional path =
  (* A permission/sharing error is not evidence that a target is absent. *)
  match retry (fun () -> Unix.lstat path) with
  | _ -> Some (read_file path)
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None

let remove_temp path = try Sys.remove path with Sys_error _ -> ()

let prepare_temp ?pause target contents =
  let contents = program_contents target contents in
  let path, channel =
    retry ?pause (fun () ->
        Filename.open_temp_file ~temp_dir:(Filename.dirname target) ~mode:[ Open_binary ] ".qppmc-install-"
          ".tmp")
  in
  try
    Fun.protect
      ~finally:(fun () -> close_out_noerr channel)
      (fun () ->
        output_string channel contents;
        flush channel;
        Unix.fsync (Unix.descr_of_out_channel channel);
        close_out channel);
    path
  with error ->
    remove_temp path;
    raise error

(* A program stage that is a source folder is rewritten as a folder: the folder is
   built complete beside the target, then swapped in; the old one is removed only after the swap.  A target
   that is a single file, or does not exist yet, keeps the single-file form; `scripts/program_sources.py
   split` turns it into a folder.  A folder keeps its layout (Program_source.folder_layout).  A caller that
   asks for a layout asks for a folder: a target that does not exist yet is then created as one, and a
   target that is a single file is refused. *)
let folder_target target = Program_source.is_stage target && Program_source.is_folder target

let fresh_beside target tag =
  let rec pick k =
    let candidate = Printf.sprintf "%s.%s-%d-%d" target tag (Unix.getpid ()) k in
    if Sys.file_exists candidate then pick (k + 1) else candidate
  in
  pick 0

let prepare_folder ?layout target contents =
  let layout = match layout with Some _ -> layout | None -> Program_source.folder_layout target in
  (* before the comments are dropped: in the machine layout the text is written as given or not at all *)
  if layout = Some Program_source.Machine then Program_source.refuse_comment contents;
  let staged = fresh_beside target "qppmc-folder" in
  (try Program_source.write_folder ~stage:target ?layout staged (program_contents target contents)
   with error ->
     Program_source.remove_tree staged;
     raise error);
  staged

let swap_in ?(rename = Unix.rename) staged target =
  if Sys.file_exists target then begin
    let old = fresh_beside target "qppmc-old" in
    rename target old;
    (try rename staged target
     with error ->
       rename old target;
       raise error);
    Program_source.remove_tree old
  end
  else rename staged target

let write_file ?layout target contents =
  if layout <> None && not (Program_source.is_stage target) then
    raise (Program_source.Bad_stage (target ^ ": a layout is for a program stage"));
  if layout <> None && Sys.file_exists target && not (Program_source.is_folder target) then
    raise (Program_source.Bad_stage (target ^ ": is a single file; a layout is for a stage folder"));
  if folder_target target || layout <> None then begin
    let staged = prepare_folder ?layout target contents in
    Fun.protect
      ~finally:(fun () -> if Sys.file_exists staged then Program_source.remove_tree staged)
      (fun () -> retry (fun () -> swap_in staged target))
  end
  else
    let temporary = prepare_temp target contents in
    Fun.protect
      ~finally:(fun () -> remove_temp temporary)
      (fun () -> retry (fun () -> Unix.rename temporary target))

(* The intermediate programs of a compile, for `--dump DIR`: one file `N_PASS.txt` for each pass, in order. *)
let write_dumps directory dumps =
  (try Unix.mkdir directory 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  List.iteri
    (fun i (pass, text) ->
      let name = String.map (function ' ' | '(' | ')' -> '_' | c -> c) pass in
      let channel = open_out_bin (Filename.concat directory (Printf.sprintf "%d_%s.txt" i name)) in
      output_string channel (Lazy.force text);
      close_out channel)
    dumps

let replace_if_unchanged ?(rename = Unix.rename) ?(pause = Unix.sleepf) ~source_path ~source_before
    ~target_path ~target_before ~contents () =
  if folder_target target_path then begin
    let staged = prepare_folder target_path contents in
    Fun.protect
      ~finally:(fun () -> if Sys.file_exists staged then Program_source.remove_tree staged)
      (fun () ->
        retry ~pause (fun () ->
            if read_file source_path <> source_before then raise (Changed "source");
            if read_optional target_path <> target_before then raise (Changed "target");
            swap_in ~rename staged target_path))
  end
  else
    let temporary = prepare_temp ~pause target_path contents in
    Fun.protect
      ~finally:(fun () -> remove_temp temporary)
      (fun () ->
        retry ~pause (fun () ->
            (* A failed rename may have yielded to an editor. Revalidate on every
         attempt, after the temporary file is complete and closed. *)
            if read_file source_path <> source_before then raise (Changed "source");
            if read_optional target_path <> target_before then raise (Changed "target");
            rename temporary target_path))
