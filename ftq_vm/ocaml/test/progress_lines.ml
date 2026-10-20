(* progress_lines VM LISTING...: FORMALRV_VM_PROGRESS_EVERY (Vm_progress) is diagnostics only.  Run
   with it at 0 (a line at every tick), each listing gives the same verdict, byte for byte, as with
   it unset, and its stderr has the progress lines: at least one `PROGRESS statements a/b`, a <= b,
   and the closing `PROGRESS done statements a/b` with b > 0.  Unset, it writes nothing. *)
(* the built VM's exit code, stdout and stderr on [listing] (it is run, not reimplemented) *)
let vm_output exe listing env =
  let out = Filename.temp_file "progress" ".json" and err = Filename.temp_file "progress" ".err" in
  let cmd = Printf.sprintf "%s %s --json > %s 2> %s" env (Filename.quote exe ^ " " ^ Filename.quote listing)
      (Filename.quote out) (Filename.quote err) in
  let code = Sys.command cmd in
  let read f = In_channel.with_open_bin f In_channel.input_all in
  let o = read out and e = read err in
  Sys.remove out; Sys.remove err;
  (code, o, e)

(* the verdict without its cpu time *)
let verdict s = Str.global_replace (Str.regexp "\"cpu_seconds\":[0-9.e+-]+,?") "" s

let () =
  let exe = Sys.argv.(1) and listings = List.tl (List.tl (Array.to_list Sys.argv)) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("progress_lines: " ^ m); exit 1) fmt in
  let line_re = Str.regexp "^PROGRESS statements \\([0-9]+\\)/\\([0-9]+\\) " in
  let done_re = Str.regexp "^PROGRESS done statements \\([0-9]+\\)/\\([0-9]+\\) " in
  List.iter (fun l ->
    let c0, o0, e0 = vm_output exe l "env -u FORMALRV_VM_PROGRESS_EVERY" in
    let c1, o1, e1 = vm_output exe l "FORMALRV_VM_PROGRESS_EVERY=0" in
    if c0 <> c1 || verdict o0 <> verdict o1 then fail "%s: the verdict moves with the progress line" l;
    if List.exists (fun x -> String.length x >= 8 && String.sub x 0 8 = "PROGRESS") (String.split_on_char '\n' e0)
    then fail "%s: a progress line without the variable" l;
    let lines = String.split_on_char '\n' e1 in
    let counts re = List.filter_map (fun x ->
      if Str.string_match re x 0 then Some (int_of_string (Str.matched_group 1 x), int_of_string (Str.matched_group 2 x)) else None) lines in
    (match counts line_re with
     | [] -> fail "%s: no progress line" l
     | xs -> List.iter (fun (a, b) -> if a > b then fail "%s: %d of %d statements" l a b) xs);
    (match counts done_re with
     | [ (a, b) ] when b > 0 && a <= b -> ()
     | _ -> fail "%s: no closing line" l)) listings;
  Printf.printf "progress lines: %d listings, the same verdict with the line and without, the lines well formed\n" (List.length listings)
