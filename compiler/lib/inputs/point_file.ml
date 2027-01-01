(* A parameter point: a value for each parameter and table that a program leaves open.  One `NAME=VALUE` stands on a
   line and `#` starts a comment.  The resource VM reads the same text with `--inputs`. *)

exception Invalid of string

(* [at]: the file and the line, for a message *)
type entry = { name : string; value : string; at : string }

let is_name s =
  s <> ""
  && (match s.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false)
  && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true | _ -> false) s

(* The entries in their order.  A line that is not an entry and a name that is given twice are refused: a value that is
   passed over in silence leaves the program at another point than the one its author wrote. *)
let parse ~(path : string) (text : string) : entry list =
  let seen = Hashtbl.create 16 in
  let entry number line =
    let bad fmt = Printf.ksprintf (fun s -> raise (Invalid (Printf.sprintf "%s:%d: %s" path number s))) fmt in
    match String.trim (List.hd (String.split_on_char '#' line)) with
    | "" -> None
    | line -> (
        match String.split_on_char '=' line |> List.map String.trim with
        | [ name; value ] when is_name name && value <> "" ->
            if Hashtbl.mem seen name then bad "`%s` is given twice" name;
            Hashtbl.add seen name ();
            Some { name; value; at = Printf.sprintf "%s:%d" path number }
        | _ -> bad "expected NAME=VALUE, not `%s`" line)
  in
  String.split_on_char '\n' text |> List.mapi (fun i line -> entry (i + 1) line) |> List.filter_map Fun.id

let read (path : string) : entry list = parse ~path (Artifact_io.read_file path)

(* The entries whose value is a number; the others are tables or texts. *)
let numbers (entries : entry list) : (string * int) list =
  List.filter_map (fun e -> Option.map (fun n -> (e.name, n)) (int_of_string_opt e.value)) entries

let read_numbers (path : string) : (string * int) list = numbers (read path)
