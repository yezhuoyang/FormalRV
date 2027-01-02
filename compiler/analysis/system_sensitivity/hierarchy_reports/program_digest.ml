(* The md5 by which a report names the program it was made for.

   A `.prog` uses libraries, so its own file is not enough.  Each `use` stands for the text of the file it names, with
   that file's own uses in the same way: the declarations of the used files come before the file's own declarations,
   and their units before its own units.  A file used twice stands there twice.  The installed reports record the md5
   of this text, so the rule may not follow the program reader (Prog_load), which reads each file once. *)

let starts_unit line =
  let line = String.trim line in
  List.exists (fun word -> String.starts_with ~prefix:word line) [ "gadget "; "program"; "spec " ]

let rec declarations_and_units before = function
  | line :: rest when not (starts_unit line) -> declarations_and_units (line :: before) rest
  | units -> (List.rev before, units)

(* The file that a `use` line names. *)
let used line =
  let line = String.trim line in
  if String.starts_with ~prefix:"use " line then
    Some (String.trim (String.sub line 4 (String.length line - 4)))
  else None

let rec lines_with_uses path =
  let text = String.concat "" (String.split_on_char '\r' (Artifact_io.read_file path)) in
  let uses, own = List.partition (fun line -> used line <> None) (String.split_on_char '\n' text) in
  let of_used file =
    let beside = Filename.concat (Filename.dirname path) file in
    lines_with_uses (if Sys.file_exists beside then beside else file)
  in
  (* the used texts end with a line break each, so an empty line follows them *)
  let libraries = List.concat_map of_used (List.filter_map used uses) @ [ "" ] in
  let library_declarations, library_units = declarations_and_units [] libraries in
  let declarations, units = declarations_and_units [] own in
  library_declarations @ declarations @ library_units @ units

(** The digest of the stage at [path]: of a `.prog` with the files it uses, of another stage by its own text.
*)
let of_stage (layer : Runtime_spec.layer) path =
  match layer with
  | Prog -> Report_files.md5 (String.concat "\n" (lines_with_uses path))
  | Qppm | Qec -> Report_files.lf_md5 (Artifact_io.read_file path)
