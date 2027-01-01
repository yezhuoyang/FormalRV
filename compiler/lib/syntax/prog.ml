(* prog.ml — `.prog`: its syntax in memory (`Prog_ast`), its text blocks (`Prog_blocks`) and its reader (`Prog_parser`)
   under one name. *)

include Prog_ast
include Prog_blocks

let parse_expr = Prog_parser.parse_expr

(** One statement, for example a call, with the maps that it may use. *)
let parse_statement = Prog_parser.parse_statement

(** The file with the given lines, which may come from several files (`use`). *)
let parse_lines (lines : line list) : prog_file =
  let texts = List.map (fun l -> l.text) lines in
  let famps, fdefines = header_tables texts in
  { (Prog_parser.parse_lines lines) with fpreamble = header_preamble texts; famps; fdefines }

let lines_of ?(file = "") (text : string) : line list =
  (* an editor on Windows may begin a file with the mark of UTF-8 *)
  let text = if starts_with "\xEF\xBB\xBF" text then drp 3 text else text in
  List.mapi (fun i text -> { file; number = i + 1; text = replace "\r" "" text }) (split_on "\n" text)

let parse_file (text : string) : prog_file = parse_lines (lines_of text)
