(* Exercise actual atomic replacement and deterministic failures at the rename
   boundary. No corpus file is read or modified by this regression. *)
open Formalrv_compile

let check label condition = if not condition then failwith ("artifact IO: " ^ label)
let write_raw path contents =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel)
    (fun () -> output_string channel contents)

let with_directory run =
  let directory = Filename.temp_file "formalrv-artifact-io-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () ->
    Sys.readdir directory |> Array.iter (fun name ->
      let path = Filename.concat directory name in
      if Sys.is_directory path then failwith "artifact IO: unexpected nested temporary directory";
      Sys.remove path);
    Unix.rmdir directory) (fun () -> run directory)

let with_pair run = with_directory (fun directory ->
  let source_path = Filename.concat directory "source.qppm" in
  let target_path = Filename.concat directory "target.qec" in
  write_raw source_path "source before\n";
  write_raw target_path "target before\n";
  let replace ?rename () = Artifact_io.replace_if_unchanged
    ?rename ~pause:(fun _ -> ())
    ~source_path ~source_before:"source before\n"
    ~target_path ~target_before:(Some "target before\n") ~contents:"fresh target\n" () in
  let no_temps () = check "temporary file leaked after install attempt"
    (Array.to_list (Sys.readdir directory) |> List.sort compare = ["source.qppm";"target.qec"]) in
  run source_path target_path replace no_temps)

let () =
  List.iter (fun suffix -> with_directory (fun directory ->
    let target = Filename.concat directory ("review" ^ suffix) in
    Artifact_io.write_file target "# heading\nprogram:\n  H q[0]  # explanation\n  skip\n";
    check "comments removed without changing code indentation"
      (Artifact_io.read_file target = "program:\n  H q[0]\n  skip\n")))
    [".prog";".qppm";".qec";".sysprog"];
  with_directory (fun directory ->
    let target = Filename.concat directory "report.md" in
    Artifact_io.write_file target "# Review notes\n";
    check "Markdown headings retained" (Artifact_io.read_file target = "# Review notes\n"));
  with_pair (fun _ target replace no_temps ->
    replace ();
    check "existing artifact was not replaced" (Artifact_io.read_file target = "fresh target\n");
    no_temps ());
  with_directory (fun directory ->
    let target = Filename.concat directory "new.qec" in
    Artifact_io.write_file target "first\n";
    Artifact_io.write_file target "second\n";
    check "unconditional atomic replacement" (Artifact_io.read_file target = "second\n");
    check "unconditional write leaked temporary files" (Sys.readdir directory = [|"new.qec"|]));
  with_pair (fun _ target replace no_temps ->
    let attempts = ref 0 in
    let rename temporary destination =
      incr attempts;
      if !attempts <= 2 then raise (Unix.Unix_error (Unix.EACCES,"rename",destination));
      Unix.rename temporary destination in
    replace ~rename ();
    check "two transient failures were not retried" (!attempts = 3);
    check "retry did not install complete target" (Artifact_io.read_file target = "fresh target\n");
    no_temps ());
  with_pair (fun _ target replace no_temps ->
    let rename _ destination = raise (Unix.Unix_error (Unix.EACCES,"rename",destination)) in
    (match replace ~rename () with
     | () -> failwith "artifact IO: permanent rename failure was ignored"
     | exception Unix.Unix_error _ | exception Sys_error _ -> ());
    check "permanent failure changed the old artifact" (Artifact_io.read_file target = "target before\n");
    no_temps ());
  List.iter (fun change_source ->
    with_pair (fun source target replace no_temps ->
      let attempts = ref 0 in
      let rename _ destination =
        incr attempts;
        write_raw (if change_source then source else target) "concurrent edit\n";
        raise (Unix.Unix_error (Unix.EACCES,"rename",destination)) in
      (match replace ~rename () with
       | () -> failwith "artifact IO: concurrent edit was overwritten"
       | exception Artifact_io.Changed _ -> ());
      check "rename retried after its snapshot became stale" (!attempts = 1);
      check "concurrent edit was lost"
        (Artifact_io.read_file (if change_source then source else target) = "concurrent edit\n");
      if change_source then check "source change damaged target"
        (Artifact_io.read_file target = "target before\n");
      no_temps ())) [true;false];
  (* A stage that is a source folder stays a folder when rewritten; a single-file stage stays a file. *)
  let folder_root = Filename.temp_file "formalrv-artifact-folder-" "" in
  Sys.remove folder_root;
  Unix.mkdir folder_root 0o700;
  Fun.protect ~finally:(fun () -> Program_source.remove_tree folder_root) (fun () ->
    let before = "params n\ngadget g:\n  H q[0]\nspec g:\n  pre true\nprogram:\n  g\n" in
    let after = "params n\ngadget g:\n  X q[0]\nspec g:\n  pre true\nprogram:\n  g\n" in
    let target = Filename.concat folder_root "stage.qppm" in
    Program_source.write_folder target before;
    check "folder join" (Artifact_io.read_file target = before);
    Artifact_io.write_file target after;
    check "rewritten folder stays a folder" (Program_source.is_folder target);
    check "rewritten folder joins to the new text" (Artifact_io.read_file target = after);
    check "folder members" (Program_source.members target = ["stage.qppm";"g.qppm";"g.spec.qppm";"main.qppm"]);
    let source_path = Filename.concat folder_root "source.prog" in
    write_raw source_path "source\n";
    Artifact_io.replace_if_unchanged ~pause:(fun _ -> ()) ~source_path ~source_before:"source\n"
      ~target_path:target ~target_before:(Some after) ~contents:before ();
    check "guarded replacement of a folder" (Artifact_io.read_file target = before);
    let single = Filename.concat folder_root "single.qec" in
    Artifact_io.write_file single "program:\n  skip\n";
    check "single-file stage stays a file" (not (Program_source.is_folder single));
    check "no staging leftovers" (List.sort compare (Array.to_list (Sys.readdir folder_root))
      = ["single.qec";"source.prog";"stage.qppm"]));
  print_endline "artifact IO: atomic replacement, transient/permanent rename failures, concurrent edits, temporary cleanup and stage folders passed"
