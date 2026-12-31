(* Text read as bytes: blanks, words, quotes and natural numbers of any size. *)

let is_space =
  Program_source.is_space (* blank, tab, the two line ends, vertical tab, form feed: the split rule's *)

let is_digit c = c >= '0' && c <= '9'
let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_word c = is_letter c || is_digit c || Char.code c >= 128

let strip (s : string) : string =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < n && is_space s.[!i] do
    incr i
  done;
  while !j > !i && is_space s.[!j - 1] do
    decr j
  done;
  String.sub s !i (!j - !i)

let strip_chars (c : char) (s : string) : string =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < n && s.[!i] = c do
    incr i
  done;
  while !j > !i && s.[!j - 1] = c do
    decr j
  done;
  String.sub s !i (!j - !i)

let skip_space (s : string) (i : int) : int =
  let i = ref i in
  while !i < String.length s && is_space s.[!i] do
    incr i
  done;
  !i

let has_at (s : string) (i : int) (word : string) : bool =
  let k = String.length word in
  i >= 0
  && i + k <= String.length s
  &&
  let ok = ref true in
  for d = 0 to k - 1 do
    if s.[i + d] <> word.[d] then ok := false
  done;
  !ok

let find_from (s : string) (i : int) (c : char) : int option =
  if i >= String.length s then None else String.index_from_opt s i c

(* A string as Python prints it inside a list (the form the messages of this tool have always had). *)
let quoted (s : string) : string =
  let quote = if String.contains s '\'' && not (String.contains s '"') then '"' else '\'' in
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b quote;
  String.iter
    (fun c ->
      if c = quote || c = '\\' then (
        Buffer.add_char b '\\';
        Buffer.add_char b c)
      else if c = '\n' then Buffer.add_string b "\\n"
      else if c = '\r' then Buffer.add_string b "\\r"
      else if c = '\t' then Buffer.add_string b "\\t"
      else if Char.code c < 0x20 || Char.code c = 0x7f then
        Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code c))
      else Buffer.add_char b c)
    s;
  Buffer.add_char b quote;
  Buffer.contents b

let quoted_list (items : string list) : string = "[" ^ String.concat ", " (List.map quoted items) ^ "]"
let rec take n = function x :: rest when n > 0 -> x :: take (n - 1) rest | _ -> []
let sorted_unique (l : string list) : string list = List.sort_uniq compare l

(* A natural number as its digits without leading zeros, so that two of any size compare. *)
let natural (digits : string) : string =
  let n = String.length digits in
  let i = ref 0 in
  while !i < n - 1 && digits.[!i] = '0' do
    incr i
  done;
  String.sub digits !i (n - !i)

let natural_compare (a : string) (b : string) : int =
  let c = compare (String.length a) (String.length b) in
  if c <> 0 then c else compare a b
