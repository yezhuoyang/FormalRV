(* Print the Program_source split plan (member, byte length) of each listed stage file, one line per file, for
   comparison with scripts/program_sources.py.  usage: program_source_plan.exe [--layout machine] LIST_FILE
   With --layout the members are printed as full file names (the plan is given the stage's extension). *)
let () =
  let layout, list_file = match Array.to_list Sys.argv with
    | [ _; "--layout"; l; f ] -> Some (Formalrv_compile.Program_source.layout_of_string l), f
    | [ _; f ] -> None, f
    | _ -> prerr_endline "usage: program_source_plan.exe [--layout machine] LIST_FILE"; exit 2 in
  let ic = open_in_bin list_file in
  (try while true do
    let path = String.trim (input_line ic) in
    if path <> "" then begin
      let text = Formalrv_compile.Program_source.read_member path in
      let stem = Formalrv_compile.Program_source.stem_of path in
      let ext = if layout = None then "" else Formalrv_compile.Program_source.suffix_of path in
      match Formalrv_compile.Program_source.plan ~ext ?layout text stem with
      | runs -> Printf.printf "%s\t%s\n" path
                  (String.concat " " (List.map (fun (n, b) -> Printf.sprintf "%s:%d" n (String.length b)) runs))
      | exception Formalrv_compile.Program_source.Bad_stage m -> Printf.printf "%s\tREFUSED %s\n" path m
    end
  done with End_of_file -> ());
  close_in ic
