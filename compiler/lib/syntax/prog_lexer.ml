(* prog_lexer.ml — the tokens of one unit of a `.prog` file.

   A unit is a header `gadget …:` or `program …:` and the indented lines after it.  Blocks are given by indentation as
   in Python: a deeper line opens a block, and a shallower one returns to the depth of an open block.  Inside brackets,
   and in the header up to its colon, the end of a line is a space. *)

open Prog_ast

type line = Prog_ast.line = { file : string; number : int; text : string }

(** [line] as the beginning of a message. *)
let place (l : line) : string =
  if l.file = "" then Printf.sprintf "line %d" l.number else Printf.sprintf "%s:%d" l.file l.number

let fail (l : line) fmt = Printf.ksprintf (fun m -> err "%s: %s" (place l) m) fmt

type token = Name of string | Number of int | Symbol of string | Newline | Indent | Dedent | End

let describe = function
  | Name n -> Printf.sprintf "`%s`" n
  | Number n -> Printf.sprintf "`%d`" n
  | Symbol s -> Printf.sprintf "`%s`" s
  | Newline -> "the end of the line"
  | Indent -> "an indented line"
  | Dedent -> "the end of the block"
  | End -> "the end of the unit"

let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_digit c = c >= '0' && c <= '9'

(** The spellings of the symbols, longer ones first, each with its token. *)
let symbols =
  [
    ("≤", "<=");
    ("≥", ">=");
    ("≠", "!=");
    ("↦", "->");
    ("⊕", "⊕");
    ("∧", "∧");
    ("·", "*");
    ("//", "//");
    (">>", ">>");
    ("<=", "<=");
    (">=", ">=");
    ("!=", "!=");
    ("->", "->");
  ]
  @ List.map
      (fun c -> (c, c))
      [ "("; ")"; "["; "]"; ","; ":"; "."; "@"; "="; "<"; ">"; "+"; "-"; "*"; "/"; "%"; "^" ]

(** The character that begins at byte [i], as UTF-8. *)
let character (text : string) (i : int) : string =
  let n = Uchar.utf_decode_length (String.get_utf_8_uchar text i) in
  String.sub text i (min n (String.length text - i))

(** The tokens of one line, without its comment. *)
let tokens_of_line (l : line) : token list =
  let text = l.text in
  let n = String.length text in
  let rec stop_of ok i = if i < n && ok text.[i] then stop_of ok (i + 1) else i in
  let rec go i found =
    if i >= n || text.[i] = '#' then List.rev found
    else if is_space text.[i] then go (i + 1) found
    else if is_letter text.[i] then
      let j = stop_of (fun c -> is_letter c || is_digit c) i in
      go j (Name (String.sub text i (j - i)) :: found)
    else if is_digit text.[i] then begin
      let j = stop_of is_digit i in
      let digits = String.sub text i (j - i) in
      if j < n && is_letter text.[j] then begin
        let k = stop_of (fun c -> is_letter c || is_digit c) j in
        fail l "`%s` is neither a number nor a name (a product is written `%s*%s`)"
          (String.sub text i (k - i))
          digits
          (String.sub text j (k - j))
      end;
      match int_of_string_opt digits with
      | Some v -> go j (Number v :: found)
      | None -> fail l "the number `%s` is too large" digits
    end
    else
      let here (spelling, _) =
        let k = String.length spelling in
        i + k <= n && String.sub text i k = spelling
      in
      match List.find_opt here symbols with
      | Some (spelling, symbol) -> go (i + String.length spelling) (Symbol symbol :: found)
      | None -> fail l "`%s` is not part of the language" (character text i)
  in
  go 0 []

let depth_of (l : line) : int =
  let rec go i =
    if i < String.length l.text then
      match l.text.[i] with
      | ' ' -> go (i + 1)
      | '\t' -> fail l "a tab in the indentation: indent with spaces"
      | _ -> i
    else i
  in
  go 0

let is_blank (l : line) : bool =
  let t = trim l.text in
  t = "" || t.[0] = '#'

(** Does a new unit or declaration begin on this line? *)
let starts_block (l : line) : bool = (not (is_blank l)) && not (is_space l.text.[0])

(** The tokens of the unit whose header begins at [lines.(first)], each with its line, and the index of the
    line after the unit. *)
let unit_ (lines : line array) (first : int) : (token * line) array * int =
  let out = ref [] in
  let add l t = out := (t, l) :: !out in
  let brackets = ref [] in
  let in_header = ref true in
  let depths = ref [ 0 ] in
  let tokens l =
    List.iter
      (fun t ->
        add l t;
        match t with
        | Symbol (("(" | "[") as b) -> brackets := (b, l) :: !brackets
        | Symbol ((")" | "]") as b) -> (
            match !brackets with
            | (opening, _) :: rest when opening = "(" = (b = ")") -> brackets := rest
            | _ -> fail l "`%s` closes no bracket" b)
        | Symbol ":" when !brackets = [] -> in_header := false
        | _ -> ())
      (tokens_of_line l);
    if !brackets = [] && not !in_header then add l Newline
  in
  let indent l =
    let depth = depth_of l in
    if depth > List.hd !depths then begin
      add l Indent;
      depths := depth :: !depths
    end
    else
      while depth < List.hd !depths do
        add l Dedent;
        depths := List.tl !depths;
        if depth > List.hd !depths then fail l "this line is indented like no block around it"
      done
  in
  let count = Array.length lines in
  let rec go i =
    if i >= count then i
    else
      let l = lines.(i) in
      if is_blank l then go (i + 1)
      else if i > first && starts_block l && !brackets = [] then i
      else begin
        if i > first && !brackets = [] && not !in_header then indent l;
        tokens l;
        go (i + 1)
      end
  in
  let next = go first in
  let last = lines.(next - 1) in
  (match !brackets with (b, l) :: _ -> fail l "`%s` is never closed" b | [] -> ());
  if !in_header then fail lines.(first) "a header ends with `:`";
  List.iter (fun depth -> if depth > 0 then add last Dedent) !depths;
  add last End;
  (Array.of_list (List.rev !out), next)
