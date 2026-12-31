(* prog_load.ml — a `.prog` file with the files that it uses, as lines that know where they stand.

   `use <file>` brings the declarations and the units of another file into scope.  The path is relative to the file that
   has the line or, if nothing is there, to the current directory.  A file that is used twice is read once. *)

open Prog

let read (path : string) : line list =
  let members =
    if Program_source.is_stage path && Program_source.is_folder path then
      List.map (Filename.concat path) (Program_source.members path)
    else [ path ]
  in
  (* a member that does not end with a newline goes on in the next one *)
  List.fold_left
    (fun lines file ->
      match (List.rev lines, lines_of ~file (Program_source.read_member file)) with
      | last :: before, first :: rest when last.text <> "" ->
          List.rev_append before ({ last with text = last.text ^ first.text } :: rest)
      | _ :: before, own -> List.rev_append before own
      | [], own -> own)
    [] members

let used (l : line) : string option =
  let t = trim (without_comment l.text) in
  if starts_with "use " t then Some (trim (drp 4 t)) else None

let starts_unit (l : line) : bool =
  let t = trim l.text in
  List.exists (fun w -> starts_with w t) [ "gadget "; "program"; "spec " ]

(** The path without its steps `x/..`, so that one file has one name. *)
let direct (path : string) : string =
  let parts = String.split_on_char '/' (String.map (fun c -> if c = '\\' then '/' else c) path) in
  let step found part =
    match (part, found) with
    | "..", before :: rest when before <> ".." && before <> "" && before <> "." -> rest
    | ".", _ :: _ -> found
    | _ -> part :: found
  in
  String.concat "/" (List.rev (List.fold_left step [] parts))

let lines (path : string) : line list =
  let read_already = ref [] in
  (* the declarations of the files so far, and their units, the last file first *)
  let rec add chain path (declarations, units) =
    if List.mem path chain then
      err "`%s` uses itself: %s" path (String.concat ", " (List.rev (path :: chain)));
    if List.mem path !read_already then (declarations, units)
    else begin
      let own = read path in
      let declarations, units =
        List.fold_left
          (fun found l ->
            match used l with
            | None -> found
            | Some target ->
                let beside = direct (Filename.concat (Filename.dirname path) target) in
                let file = if Sys.file_exists beside then beside else target in
                if not (Sys.file_exists file) then
                  Prog_lexer.fail l
                    "there is no file `%s` to use, beside this one or in the current directory" target;
                add (path :: chain) file found)
          (declarations, units) own
      in
      read_already := path :: !read_already;
      let own = List.filter (fun l -> used l = None) own in
      let rec split before = function
        | l :: rest when not (starts_unit l) -> split (l :: before) rest
        | rest -> (List.rev before, rest)
      in
      let own_declarations, own_units = split [] own in
      (declarations @ own_declarations, units @ own_units)
    end
  in
  let declarations, units = add [] path ([], []) in
  declarations @ units

let text_of (lines : line list) : string = String.concat "\n" (List.map (fun l -> l.text) lines)

(** The line that opens the unit [name], which can be a copy of a gadget (`!at0!read` of `read`). *)
let opening (lines : line list) (name : string) : line option =
  let source = List.hd (List.rev (String.split_on_char '!' name)) in
  let opens l =
    match String.split_on_char '[' (trim l.text) with
    | head :: _ :: _ -> (
        match List.filter (( <> ) "") (String.split_on_char ' ' head) with
        | [ "gadget"; g ] -> g = source
        | [ "program" ] -> source = "program"
        | [ "program"; p ] -> p = source
        | _ -> false)
    | _ -> false
  in
  List.find_opt opens lines

(** The unit [name] in the words of its author, who has not seen the copies: `!at0!read` is `read` where a
    call places it. *)
let in_words (name : string) : string =
  let marks = String.split_on_char '!' name in
  let source = List.nth marks (List.length marks - 1) in
  let placed = List.exists (starts_with "at") (List.filter (( <> ) source) marks)
  and controlled = List.mem "ctl" marks in
  Printf.sprintf "`%s`%s" source
    (match (placed, controlled) with
    | true, true -> ", where a call under a control places it"
    | true, false -> ", where a call places it"
    | false, true -> ", under a control"
    | false, false -> "")

(** A message "in `unit`: …" after the file and the line of the unit. *)
let located (lines : line list) (message : string) : string =
  match String.split_on_char '`' message with
  | "in " :: name :: rest -> (
      let message = "in " ^ in_words name ^ String.concat "`" rest in
      match opening lines name with
      | Some l -> Printf.sprintf "%s: %s" (Prog_lexer.place l) message
      | None -> message)
  | _ -> message
