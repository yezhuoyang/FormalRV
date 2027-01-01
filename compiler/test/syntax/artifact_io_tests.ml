(* Exercise actual atomic replacement and deterministic failures at the rename
   boundary. No corpus file is read or modified by this regression. *)
open Formalrv_compile

let check label condition = if not condition then failwith ("artifact IO: " ^ label)

let write_raw path contents =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel contents)

let with_directory run =
  let directory = Filename.temp_file "formalrv-artifact-io-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect
    ~finally:(fun () ->
      Sys.readdir directory
      |> Array.iter (fun name ->
             let path = Filename.concat directory name in
             if Sys.is_directory path then failwith "artifact IO: unexpected nested temporary directory";
             Sys.remove path);
      Unix.rmdir directory)
    (fun () -> run directory)

let with_pair run =
  with_directory (fun directory ->
      let source_path = Filename.concat directory "source.qppm" in
      let target_path = Filename.concat directory "target.qec" in
      write_raw source_path "source before\n";
      write_raw target_path "target before\n";
      let replace ?rename () =
        Artifact_io.replace_if_unchanged ?rename
          ~pause:(fun _ -> ())
          ~source_path ~source_before:"source before\n" ~target_path ~target_before:(Some "target before\n")
          ~contents:"fresh target\n" ()
      in
      let no_temps () =
        check "temporary file leaked after install attempt"
          (Array.to_list (Sys.readdir directory) |> List.sort compare = [ "source.qppm"; "target.qec" ])
      in
      run source_path target_path replace no_temps)

let () =
  List.iter
    (fun suffix ->
      with_directory (fun directory ->
          let target = Filename.concat directory ("review" ^ suffix) in
          Artifact_io.write_file target "# heading\nprogram:\n  H q[0]  # explanation\n  skip\n";
          check "comments removed without changing code indentation"
            (Artifact_io.read_file target = "program:\n  H q[0]\n  skip\n")))
    [ ".prog"; ".qppm"; ".qec"; ".sysprog" ];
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
      check "unconditional write leaked temporary files" (Sys.readdir directory = [| "new.qec" |]));
  with_pair (fun _ target replace no_temps ->
      let attempts = ref 0 in
      let rename temporary destination =
        incr attempts;
        if !attempts <= 2 then raise (Unix.Unix_error (Unix.EACCES, "rename", destination));
        Unix.rename temporary destination
      in
      replace ~rename ();
      check "two transient failures were not retried" (!attempts = 3);
      check "retry did not install complete target" (Artifact_io.read_file target = "fresh target\n");
      no_temps ());
  with_pair (fun _ target replace no_temps ->
      let rename _ destination = raise (Unix.Unix_error (Unix.EACCES, "rename", destination)) in
      (match replace ~rename () with
      | () -> failwith "artifact IO: permanent rename failure was ignored"
      | (exception Unix.Unix_error _) | (exception Sys_error _) -> ());
      check "permanent failure changed the old artifact" (Artifact_io.read_file target = "target before\n");
      no_temps ());
  List.iter
    (fun change_source ->
      with_pair (fun source target replace no_temps ->
          let attempts = ref 0 in
          let rename _ destination =
            incr attempts;
            write_raw (if change_source then source else target) "concurrent edit\n";
            raise (Unix.Unix_error (Unix.EACCES, "rename", destination))
          in
          (match replace ~rename () with
          | () -> failwith "artifact IO: concurrent edit was overwritten"
          | exception Artifact_io.Changed _ -> ());
          check "rename retried after its snapshot became stale" (!attempts = 1);
          check "concurrent edit was lost"
            (Artifact_io.read_file (if change_source then source else target) = "concurrent edit\n");
          if change_source then
            check "source change damaged target" (Artifact_io.read_file target = "target before\n");
          no_temps ()))
    [ true; false ];
  (* A stage that is a source folder stays a folder when rewritten; a single-file stage stays a file. *)
  let folder_root = Filename.temp_file "formalrv-artifact-folder-" "" in
  Sys.remove folder_root;
  Unix.mkdir folder_root 0o700;
  Fun.protect
    ~finally:(fun () -> Program_source.remove_tree folder_root)
    (fun () ->
      let before = "params n\ngadget g:\n  H q[0]\nspec g:\n  pre true\nprogram:\n  g\n" in
      let after = "params n\ngadget g:\n  X q[0]\nspec g:\n  pre true\nprogram:\n  g\n" in
      let target = Filename.concat folder_root "stage.qppm" in
      Program_source.write_folder target before;
      check "folder join" (Artifact_io.read_file target = before);
      Artifact_io.write_file target after;
      check "rewritten folder stays a folder" (Program_source.is_folder target);
      check "rewritten folder joins to the new text" (Artifact_io.read_file target = after);
      check "folder members"
        (Program_source.members target = [ "stage.qppm"; "g.qppm"; "g.spec.qppm"; "main.qppm" ]);
      let source_path = Filename.concat folder_root "source.prog" in
      write_raw source_path "source\n";
      Artifact_io.replace_if_unchanged
        ~pause:(fun _ -> ())
        ~source_path ~source_before:"source\n" ~target_path:target ~target_before:(Some after)
        ~contents:before ();
      check "guarded replacement of a folder" (Artifact_io.read_file target = before);
      let single = Filename.concat folder_root "single.qec" in
      Artifact_io.write_file single "program:\n  skip\n";
      check "single-file stage stays a file" (not (Program_source.is_folder single));
      check "no staging leftovers"
        (List.sort compare (Array.to_list (Sys.readdir folder_root))
        = [ "single.qec"; "source.prog"; "stage.qppm" ]);
      (* Layout machine: asked for once, then kept by every rewrite; the machine member holds the machine
       block and the specs directly after it. *)
      let machine_part = "machine { qubits: 4 total }\nspec factory:\n  resource { latency: 1 ns }\n" in
      let listing body =
        machine_part ^ "resource { gate1q: 1 }\nspec g:\n  resource { qubits: 1 total }\ngadget g:\n  " ^ body
        ^ " q[0]\nspec program:\n  resource { qubits: 1 total }\nprogram:\n  g\n"
      in
      let point = Filename.concat folder_root "point.sysprog" in
      Artifact_io.write_file ~layout:Program_source.Machine point (listing "H");
      check "a layout creates a folder" (Program_source.is_folder point);
      check "machine layout members"
        (Program_source.members point
        = [
            "point.machine";
            "point.sysprog";
            "g.spec.sysprog";
            "g.sysprog";
            "main.spec.sysprog";
            "main.sysprog";
          ]);
      check "machine member is the machine input"
        (Artifact_io.read_file (Filename.concat point "point.machine") = machine_part);
      check "machine layout join" (Artifact_io.read_file point = listing "H");
      Artifact_io.write_file point (listing "X");
      check "a rewrite keeps the machine layout"
        (Program_source.folder_layout point = Some Program_source.Machine);
      check "machine layout rewrite joins" (Artifact_io.read_file point = listing "X");
      check "plain folder has no layout" (Program_source.folder_layout target = None);
      let refused f = match f () with () -> false | exception Program_source.Bad_stage _ -> true in
      check "a layout on a single file is refused"
        (refused (fun () -> Artifact_io.write_file ~layout:Program_source.Machine single "program:\n  skip\n"));
      check "refused write left the file" (Artifact_io.read_file single = "program:\n  skip\n");
      check "a gadget spec directly after the machine block is refused"
        (refused (fun () ->
             Artifact_io.write_file point
               "machine { qubits: 4 total }\n\
                spec g:\n\
               \  resource { qubits: 1 total }\n\
                gadget g:\n\
               \  H q[0]\n\
                program:\n\
               \  g\n"));
      check "a text without a leading machine block is refused"
        (refused (fun () ->
             Artifact_io.write_file point
               "resource { gate1q: 1 }\nmachine { qubits: 4 total }\nprogram:\n  skip\n"));
      check "a text with a comment is refused in the machine layout, not stripped"
        (refused (fun () -> Artifact_io.write_file point ("# note\n" ^ listing "Y")));
      check "a trailing comment is refused in the machine layout"
        (refused (fun () -> Artifact_io.write_file point (listing "Y # note")));
      check "refused writes left the folder" (Artifact_io.read_file point = listing "X");
      (* A gadget name over 64 characters gets a short member name; the join is unchanged. *)
      let long_name =
        "gMultiplicationRwLoaded__W_e9ab82d_addrZone_e239730_eBase_e2ee834_m_r0m2_numWinMul_e6c197e"
      in
      let long_text =
        Printf.sprintf "params n\ngadget %s:\n  H q[0]\nspec %s:\n  pre true\nprogram:\n  %s\n" long_name
          long_name long_name
      in
      let long_stage = Filename.concat folder_root "long.qec" in
      Program_source.write_folder long_stage long_text;
      let short =
        String.sub long_name 0 40 ^ "__" ^ String.sub (Digest.to_hex (Digest.string long_name)) 0 12
      in
      check "a long gadget name gets a short member"
        (Program_source.members long_stage = [ "long.qec"; short ^ ".qec"; short ^ ".spec.qec"; "main.qec" ]);
      check "short members join to the text" (Artifact_io.read_file long_stage = long_text);
      check "a name of 64 characters is kept"
        (Program_source.member_base (String.make 64 'a') = String.make 64 'a');
      check "no staging leftovers after the layout cases"
        (List.sort compare (Array.to_list (Sys.readdir folder_root))
        = [ "long.qec"; "point.sysprog"; "single.qec"; "source.prog"; "stage.qppm" ]));
  print_endline
    "artifact IO: atomic replacement, transient/permanent rename failures, concurrent edits, temporary \
     cleanup and stage folders passed"
