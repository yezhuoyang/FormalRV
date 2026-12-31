(* JSON values of a verdict: fields, exact numbers, equality and the printed form. *)

open Verdict_json
open Point_text

(* The fields of an object as a reader of the file sees them: a repeated key has its last value. *)
let fields_of (fields : (string * json) list) : (string * json) list =
  let last = Hashtbl.create 16 and listed = Hashtbl.create 16 in
  List.iter (fun (k, v) -> Hashtbl.replace last k v) fields;
  List.filter_map
    (fun (k, _) ->
      if Hashtbl.mem listed k then None
      else (
        Hashtbl.replace listed k ();
        Some (k, Hashtbl.find last k)))
    fields

let get (fields : (string * json) list) (key : string) : json option =
  List.fold_left (fun found (k, v) -> if k = key then Some v else found) None fields

(* A JSON number that is whole: (negative, its digits).  1.0 and 1e3 are not. *)
let whole : json -> (bool * string) option = function
  | Num t ->
      let neg = String.length t > 0 && t.[0] = '-' in
      let digits = if neg then String.sub t 1 (String.length t - 1) else t in
      if digits <> "" && String.for_all is_digit digits then
        let digits = natural digits in
        Some (neg && digits <> "0", digits)
      else None
  | _ -> None

let whole_text ((neg, digits) : bool * string) : string = (if neg then "-" else "") ^ digits

(* The value of a JSON number's text, exactly: (negative, digits without leading or closing zeros,
   power of ten); nothing when the exponent is beyond any figure of a verdict.  4, 4.0 and 40e-1
   have one value. *)
let number_value (text : string) : (bool * string * int) option =
  let n = String.length text in
  let neg = n > 0 && text.[0] = '-' in
  let mantissa, exponent =
    match match String.index_opt text 'e' with Some at -> Some at | None -> String.index_opt text 'E' with
    | Some at -> (String.sub text 0 at, String.sub text (at + 1) (n - at - 1))
    | None -> (text, "0")
  in
  let mantissa = if neg then String.sub mantissa 1 (String.length mantissa - 1) else mantissa in
  let before, after =
    match String.index_opt mantissa '.' with
    | Some at -> (String.sub mantissa 0 at, String.sub mantissa (at + 1) (String.length mantissa - at - 1))
    | None -> (mantissa, "")
  in
  if String.length exponent > 9 then None
  else
    match
      int_of_string_opt
        (if exponent <> "" && exponent.[0] = '+' then String.sub exponent 1 (String.length exponent - 1)
         else exponent)
    with
    | None -> None
    | Some exponent ->
        let digits = before ^ after in
        let first = ref 0 and last = ref (String.length digits) in
        while !first < !last && digits.[!first] = '0' do
          incr first
        done;
        while !last > !first && digits.[!last - 1] = '0' do
          decr last
        done;
        if !first = !last then Some (false, "", 0)
        else
          Some
            ( neg,
              String.sub digits !first (!last - !first),
              exponent - String.length after + (String.length digits - !last) )

let number_equal (x : string) (y : string) : bool =
  match (number_value x, number_value y) with Some a, Some b -> a = b | _ -> x = y

let rec json_equal (a : json) (b : json) : bool =
  match (a, b) with
  | Null, Null -> true
  | Bool x, Bool y -> x = y
  | Str x, Str y -> x = y
  | Num x, Num y -> number_equal x y
  | Arr x, Arr y -> List.length x = List.length y && List.for_all2 json_equal x y
  | Obj x, Obj y ->
      let x = fields_of x and y = fields_of y in
      let in_y = Hashtbl.create 16 in
      List.iter (fun (k, v) -> Hashtbl.replace in_y k v) y;
      List.length x = List.length y
      && List.for_all
           (fun (k, v) -> match Hashtbl.find_opt in_y k with Some w -> json_equal v w | None -> false)
           x
  | _ -> false

(* What a marker's field says: false for an absent one, null, false, a zero and an empty text,
   list or object; true for everything else. *)
let truthy : json option -> bool = function
  | None | Some Null | Some (Bool false) | Some (Str "") | Some (Arr []) | Some (Obj []) -> false
  | Some (Num text) -> ( match number_value text with Some (_, "", _) -> false | _ -> true)
  | Some _ -> true

let json_string (s : string) : string =
  let b = Buffer.create (String.length s + 2) in
  let n = String.length s in
  let i = ref 0 in
  Buffer.add_char b '"';
  while !i < n do
    let c = s.[!i] in
    if Char.code c < 0x80 then begin
      (match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | '\b' -> Buffer.add_string b "\\b"
      | '\012' -> Buffer.add_string b "\\f"
      | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c);
      incr i
    end
    else begin
      (* the output is ASCII: a code point above 127 is written as its escape *)
      let d = String.get_utf_8_uchar s !i in
      let u = Uchar.to_int (Uchar.utf_decode_uchar d) in
      if u >= 0x10000 then
        Buffer.add_string b
          (Printf.sprintf "\\u%04x\\u%04x"
             (0xD800 lor ((u - 0x10000) lsr 10))
             (0xDC00 lor ((u - 0x10000) land 0x3FF)))
      else Buffer.add_string b (Printf.sprintf "\\u%04x" u);
      i := !i + Uchar.utf_decode_length d
    end
  done;
  Buffer.add_char b '"';
  Buffer.contents b

(* On one line, `, ` between items and `: ` after a key. *)
let rec json_line : json -> string = function
  | Null -> "null"
  | Bool b -> string_of_bool b
  | Num t as j -> ( match whole j with Some w -> whole_text w | None -> t)
  | Str s -> json_string s
  | Arr l -> "[" ^ String.concat ", " (List.map json_line l) ^ "]"
  | Obj f ->
      "{"
      ^ String.concat ", " (List.map (fun (k, v) -> json_string k ^ ": " ^ json_line v) (fields_of f))
      ^ "}"

let json_line_opt : json option -> string = function None -> "null" | Some j -> json_line j

(* Over several lines, two blanks a level: the form of everything this tool prints and writes. *)
let rec json_lines (indent : int) : json -> string = function
  | Arr (_ :: _ as l) ->
      let pad = String.make (indent + 2) ' ' in
      "[\n"
      ^ String.concat ",\n" (List.map (fun v -> pad ^ json_lines (indent + 2) v) l)
      ^ "\n" ^ String.make indent ' ' ^ "]"
  | Obj (_ :: _ as f) ->
      let pad = String.make (indent + 2) ' ' in
      "{\n"
      ^ String.concat ",\n"
          (List.map (fun (k, v) -> pad ^ json_string k ^ ": " ^ json_lines (indent + 2) v) f)
      ^ "\n" ^ String.make indent ' ' ^ "}"
  | j -> json_line j

let strings (l : string list) : json = Arr (List.map (fun s -> Str s) l)

(* A value inside a message: None for an absent one, a string bare at the top and quoted inside a
   list (the form the messages of this tool have always had). *)
let rec shown_inside : json -> string = function
  | Null -> "None"
  | Bool true -> "True"
  | Bool false -> "False"
  | Num t as j -> ( match whole j with Some w -> whole_text w | None -> t)
  | Str s -> quoted s
  | Arr l -> "[" ^ String.concat ", " (List.map shown_inside l) ^ "]"
  | Obj f ->
      "{" ^ String.concat ", " (List.map (fun (k, v) -> quoted k ^ ": " ^ shown_inside v) (fields_of f)) ^ "}"

let shown_bare : json option -> string = function
  | None -> "None"
  | Some (Str s) -> s
  | Some j -> shown_inside j

let shown_value : json option -> string = function None -> "None" | Some j -> shown_inside j
