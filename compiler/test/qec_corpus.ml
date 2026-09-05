(* R1 corpus audit without expanding physical schedules or witness loops.
   Default mode is read-only; --write replaces only sibling derived .qec files.
   A source code declaration always wins over the fallback code argument. *)
open Formalrv_compile

let rec sources dir =
  Sys.readdir dir |> Array.to_list |> List.sort compare
  |> List.concat_map (fun name ->
    let path = Filename.concat dir name in
    if Sys.is_directory path then sources path
    else if Filename.check_suffix path ".qppm" then [path] else [])

let read path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () -> really_input_string ch (in_channel_length ch))

let write path text =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch text)

let () =
  let args = Array.to_list Sys.argv |> List.tl in
  let commit = List.mem "--write" args in
  let positional = List.filter ((<>) "--write") args in
  let dir, fallback = match positional with
    | [dir] -> dir,"surface" | [dir;code] -> dir,code
    | _ -> failwith "usage: qec_corpus <directory> [surface|steane|lp2] [--write]" in
  let ok = ref 0 and refused = ref 0 and changed = ref 0 and written = ref 0 in
  List.iter (fun path ->
    Printf.printf "CHECK %s%!: " path;
    try
      let source = Qppm_parse.parse_path path in
      let name,d = match source.Qppm_ast.code_decl with Some x -> x | None -> fallback,3 in
      let code = Code.of_name name d in
      let wf = Code.check_wf code in
      if not wf.Code.wf_ok then failwith (String.concat "; " wf.Code.wf_notes);
      let result = Rules1.compile code source in
      if result.Rules1.refusals <> [] then
        failwith (String.concat "; " (List.map (fun (name,why) -> name ^ ": " ^ why) result.refusals));
      if List.length result.file.Qec_ast.gadgets <> List.length source.Qppm_ast.gadgets then
        failwith "lowering changed the declared gadget count";
      let d = result.drops in
      (* mixed_axis counts handled cases; y_prep_unfreed is intentionally live
         encoded storage. Neither means source semantics were erased. *)
      let lost = d.Qec_ast.axis_erased + d.outcome_slot + d.cond_flattened
        + d.magic_site_erased + d.prep_state_erased + d.rot_detail + d.frame_p + d.frame_c in
      if lost <> 0 then
        failwith ("lowering reports erased source semantics: " ^ Qec_ast.drops_report result.drops);
      let text = Qec_print.render result.file ^ "\n"
        ^ Qec_print.counts_pretty (Qec_print.count_file result.file) ^ "\n" in
      let output = Filename.remove_extension path ^ ".qec" in
      let name = Filename.basename path in
      let rec bad i = i+3 <= String.length name &&
        (String.sub name i 3 = "Bad" || bad (i+1)) in
      let control = bad 0 in
      let differs = not (Sys.file_exists output) || read output <> text in
      if differs then incr changed;
      if commit && differs && not control then (write output text; incr written);
      incr ok;
      Printf.printf "OK code=%s bytes=%d %s\n%!" code.Code.name (String.length text)
        (if control then "negative-control (not written)"
         else if differs then if commit then "updated" else "differs" else "identical")
    with
    | Qppm_parse.Parse_error why | Rules1.Refuse1 why | Gexpr.Refused why | Failure why ->
        incr refused; Printf.printf "REFUSED %s\n%!" why) (sources dir);
  Printf.printf "%d compiled, %d refused, %d differing artifacts, %d updated\n%!"
    !ok !refused !changed !written;
  if !refused <> 0 then exit 1
