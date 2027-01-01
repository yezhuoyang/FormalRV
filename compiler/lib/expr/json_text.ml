(* JSON written as text, for the reports that other programs read. *)

let quoted text =
  let out = Buffer.create (String.length text + 2) in
  String.iter
    (function
      | ('"' | '\\') as c ->
          Buffer.add_char out '\\';
          Buffer.add_char out c
      | c when Char.code c < 32 -> Printf.bprintf out "\\u%04x" (Char.code c)
      | c -> Buffer.add_char out c)
    text;
  "\"" ^ Buffer.contents out ^ "\""

let record fields = "{" ^ String.concat "," (List.map (fun (k, v) -> quoted k ^ ":" ^ v) fields) ^ "}"
let list f items = "[" ^ String.concat "," (List.map f items) ^ "]"
let option f = function Some x -> f x | None -> "null"
let number = string_of_int

(* The same with a space behind each comma and colon, as the reports of the repository are stored. The items of a list are
   texts already. *)
module Spaced = struct
  let record fields = "{" ^ String.concat ", " (List.map (fun (k, v) -> quoted k ^ ": " ^ v) fields) ^ "}"
  let list items = "[" ^ String.concat ", " items ^ "]"
end
