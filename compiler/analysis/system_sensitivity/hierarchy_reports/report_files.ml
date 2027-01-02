(* The files of a report: its JSON, the digests it names, and the revision it was made at. *)

let text s = `String s
let strings xs = `List (List.map text xs)

(* ---- digests ---- *)

let md5 content = Digest.to_hex (Digest.string content)
let file_md5 path = md5 (Artifact_io.read_file path)

(* Capture at process start, before a concurrent rebuild can replace the path
   while a long-running stage is still using this executable image. *)
let executable_digest = Digest.to_hex (Digest.file Sys.executable_name)
let producing_executable_md5 () = executable_digest

(* The md5 of a text with carriage returns removed: the program a report was
   made for, and a report a later step reads. A checkout's line endings change
   neither, so the md5 is the same from every clone. *)
let lf_md5 content = md5 (String.concat "" (String.split_on_char '\r' content))

(* ---- JSON ---- *)

(* an artifact a report was made from, by its path and the md5 of its text *)
let artifact path content = `Assoc [ ("path", text path); ("joined_bytes_md5", text (md5 content)) ]
let fingerprint root path = artifact path (Artifact_io.read_file (Filename.concat root path))

let save path data =
  let channel = open_out_bin path in
  Fun.protect
    ~finally:(fun () -> close_out_noerr channel)
    (fun () ->
      Yojson.Safe.pretty_to_channel channel data;
      output_char channel '\n')

(* ---- git ---- *)

(* what git prints for [arguments] at [root]; [None] when it fails *)
let git root arguments =
  let out = Filename.temp_file "formalrv-git" ".txt" in
  let code =
    Sys.command
      (Printf.sprintf "git -C %s %s > %s 2> %s" (Filename.quote root) arguments (Filename.quote out)
         Filename.null)
  in
  let printed = if code <> 0 then None else Some (Artifact_io.read_file out) in
  (try Sys.remove out with _ -> ());
  printed

(* The paths under [paths] that differ from the revision a report names: the
   build compiles the working tree, so these are part of what produced it. *)
let uncommitted_sources root paths =
  match git root ("diff --name-only HEAD -- " ^ String.concat " " (List.map Filename.quote paths)) with
  | None -> [ "unknown: git diff failed" ]
  | Some names -> List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n' names))

(* The commit the root is at, by git itself: a worktree's .git is a file and a
   branch's ref may be packed, neither of which a read of .git/HEAD follows. *)
let git_head root = match git root "rev-parse HEAD" with None -> "unknown" | Some head -> String.trim head
