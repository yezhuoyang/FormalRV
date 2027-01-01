(* R1 corpus audit without expanding physical schedules or witness loops.
   Default mode is read-only; --write replaces only sibling derived .qec files.
   --preview-dir writes changed positive candidates outside the source tree.
   --check fails if any positive artifact differs, for repeatable review scripts.
   A source code declaration always wins over the fallback code argument. *)
open Formalrv_compile

let rec sources dir =
  Sys.readdir dir |> Array.to_list |> List.sort compare
  |> List.concat_map (fun name ->
         let path = Filename.concat dir name in
         if Sys.is_directory path && not (Filename.check_suffix path ".qppm") then sources path
         else if Filename.check_suffix path ".qppm" then [ path ]
         else [])

let read = Artifact_io.read_file
let write = Artifact_io.write_file
let contents = Artifact_io.read_optional

let starts prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

let canonical path =
  let path = Unix.realpath path in
  if Sys.win32 then String.lowercase_ascii path else path

let directory_prefix root =
  if String.length root > 0 && List.mem root.[String.length root - 1] [ '\\'; '/' ] then root
  else root ^ Filename.dir_sep

let inside root path = path = root || starts (directory_prefix root) path

let rec mkdirs path =
  if not (Sys.file_exists path) then (
    mkdirs (Filename.dirname path);
    Unix.mkdir path 0o755)
  else if not (Sys.is_directory path) then failwith ("preview parent is not a directory: " ^ path)

let relative root path =
  let prefix = directory_prefix root in
  if not (starts prefix path) then failwith "source escaped the corpus root";
  String.sub path (String.length prefix) (String.length path - String.length prefix)

let first_difference old_text new_text =
  let rec go line old_lines new_lines =
    match (old_lines, new_lines) with
    | a :: old_rest, b :: new_rest when a = b -> go (line + 1) old_rest new_rest
    | [], [] -> 0
    | _ -> line
  in
  go 1 (String.split_on_char '\n' old_text) (String.split_on_char '\n' new_text)

let () =
  let args = Array.to_list Sys.argv |> List.tl in
  let inventory_only = ref false in
  let rec options commit preview check manifest positional = function
    | [] -> (commit, preview, check, manifest, List.rev positional)
    | "--write" :: rest -> options true preview check manifest positional rest
    | "--check" :: rest -> options commit preview true manifest positional rest
    | "--manifest" :: path :: rest -> options commit preview check (Some path) positional rest
    | "--inventory-only" :: rest ->
        inventory_only := true;
        options commit preview check manifest positional rest
    | "--preview-dir" :: dir :: rest -> options commit (Some dir) check manifest positional rest
    | x :: _ when starts "--" x -> failwith ("unknown or incomplete option: " ^ x)
    | x :: rest -> options commit preview check manifest (x :: positional) rest
  in
  let commit, preview, check, manifest_path, positional = options false None false None [] args in
  if commit && preview <> None then failwith "--write and --preview-dir are alternatives";
  if check && (commit || preview <> None) then
    failwith "--check cannot be combined with --write or --preview-dir";
  let dir, fallback =
    match positional with
    | [ dir ] -> (dir, "surface")
    | [ dir; code ] -> (dir, code)
    | _ ->
        failwith
          "usage: qec_corpus <directory> [surface|steane|lp2] [--manifest FILE] [--inventory-only | --check \
           | --write | --preview-dir directory]"
  in
  let source_files = sources dir in
  let manifest = Option.map (Corpus_manifest.load ~root:dir ~sources:source_files) manifest_path in
  if !inventory_only then begin
    if commit || check || preview <> None then failwith "--inventory-only cannot change or check artifacts";
    if manifest = None then failwith "--inventory-only requires --manifest";
    Printf.printf "Corpus inventory: %d registered sources\n%!" (List.length source_files);
    exit 0
  end;
  let preview_root =
    Option.map
      (fun path ->
        if not (Sys.file_exists path && Sys.is_directory path) then
          failwith "preview directory must already exist";
        let root = canonical path in
        if inside (canonical dir) root then failwith "preview directory must be outside the source tree";
        (path, root))
      preview
  in
  let ok = ref 0 and refused = ref 0 and changed = ref 0 and written = ref 0 in
  let positives = ref 0 and controls = ref 0 and positive_changes = ref 0 and previews = ref 0 in
  List.iter
    (fun path ->
      let name = Filename.basename path in
      let rec bad i = i + 3 <= String.length name && (String.sub name i 3 = "Bad" || bad (i + 1)) in
      let entry = Option.map (fun manifest -> Corpus_manifest.find manifest path) manifest in
      let control =
        match entry with
        | Some entry -> entry.Corpus_manifest.expected <> Corpus_manifest.Compile
        | None -> bad 0
      in
      Printf.printf "CHECK %s%!: " path;
      try
        let source_text = read path in
        let source = Qppm_parse.parse_file source_text in
        let name, d = match source.Qppm_ast.code_decl with Some x -> x | None -> (fallback, 3) in
        let code = Code.resolve ~declared:source.Qppm_ast.codes_decl name d in
        let wf = Code.check_wf code in
        if not wf.Code.wf_ok then failwith (String.concat "; " wf.Code.wf_notes);
        let result = Rules1.compile code source in
        if result.Rules1.refusals <> [] then
          failwith (String.concat "; " (List.map (fun (name, why) -> name ^ ": " ^ why) result.refusals));
        if List.length result.file.Qec_ast.gadgets <> List.length source.Qppm_ast.gadgets then
          failwith "lowering changed the declared gadget count";
        let d = result.drops in
        (* mixed_axis counts handled cases; y_prep_unfreed is intentionally live
         encoded storage. Neither means source semantics were erased. *)
        let lost =
          d.Qec_ast.axis_erased + d.outcome_slot + d.cond_flattened + d.magic_site_erased
          + d.prep_state_erased + d.rot_detail + d.frame_p + d.frame_c
        in
        if lost <> 0 then
          failwith ("lowering reports erased source semantics: " ^ Qec_ast.drops_report result.drops);
        (match Qec_surgery_preparation.validate result.file with
        | Ok () -> ()
        | Error message -> failwith message);
        (match Qec_surgery_completion.validate ~code result.file with
        | Ok () -> ()
        | Error message -> failwith message);
        (match entry with
        | Some { expected = Corpus_manifest.Refuse _; _ } -> failwith "expected refusal unexpectedly compiled"
        | _ -> ());
        let raw = Qec_print.render result.file in
        let census = Qec_print.counts_pretty (Qec_print.count_file result.file) in
        let text =
          match entry with
          | Some entry -> Corpus_manifest.canonical_text entry ~raw ~census
          | None -> raw ^ "\n" ^ census ^ "\n"
        in
        let output = Filename.remove_extension path ^ ".qec" in
        let old_output = contents output in
        let differs = old_output <> Some text in
        if read path <> source_text then
          failwith "source changed during compilation; rerun the audit before writing its output";
        if differs then incr changed;
        if control then incr controls
        else begin
          incr positives;
          if differs then incr positive_changes
        end;
        let preview_path =
          if differs && not control then
            Option.map
              (fun (base, root) ->
                let candidate = Filename.concat base (relative dir output) in
                mkdirs (Filename.dirname candidate);
                if not (inside root (canonical (Filename.dirname candidate))) then
                  failwith "preview destination resolves outside the requested directory";
                write candidate text;
                incr previews;
                candidate)
              preview_root
          else None
        in
        if commit && differs && not control then begin
          if read path <> source_text || contents output <> old_output then
            failwith "source or target changed during the audit; refusing to overwrite concurrent work";
          Artifact_io.replace_if_unchanged ~source_path:path ~source_before:source_text ~target_path:output
            ~target_before:old_output ~contents:text ();
          incr written
        end;
        incr ok;
        Printf.printf "OK code=%s bytes=%d %s\n%!" code.Code.name (String.length text)
          (if control then "negative-control (not written)"
           else if differs then if commit then "updated" else "differs"
           else "identical");
        if differs && not control then begin
          (match old_output with
          | Some old -> Printf.printf "  first differing line: %d\n%!" (first_difference old text)
          | None -> Printf.printf "  no previous artifact\n%!");
          Option.iter (fun path -> Printf.printf "  preview: %s\n%!" path) preview_path
        end
      with
      | Artifact_io.Changed why ->
          incr refused;
          Printf.printf "REFUSED concurrent %s edit; rerun review\n%!" why
      | Qppm_parse.Parse_error why | Lowering_context.Refuse1 why | Gexpr.Refused why ->
          let expected =
            match entry with
            | Some { expected = Corpus_manifest.Refuse prefix; _ } -> starts prefix why
            | Some _ -> false
            | None -> control
          in
          if expected then begin
            incr controls;
            Printf.printf "CONTROL REFUSED %s\n%!" why
          end
          else begin
            incr refused;
            Printf.printf "REFUSED %s\n%!" why
          end
      | Failure why ->
          incr refused;
          Printf.printf "REFUSED %s\n%!" why)
    source_files;
  Printf.printf "%d compiled, %d refused, %d differing artifacts, %d updated\n%!" !ok !refused !changed
    !written;
  Printf.printf "%d positive examples (%d differing), %d negative controls (never written), %d previews\n%!"
    !positives !positive_changes !controls !previews;
  if !refused <> 0 || (check && !positive_changes <> 0) then exit 1
