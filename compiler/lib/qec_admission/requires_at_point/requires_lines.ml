(* The `requires` text of each unit of a `.qec`, as written: `Qec_text_input` keeps only the conjuncts in the clause
   language of `Requires`, and a check has to name the others too. *)

let keyword = "requires "

let after prefix s =
  let n = String.length prefix in
  String.sub s n (String.length s - n)

(* the unit whose header a line is *)
let unit_of (line : string) : string option =
  if String.starts_with ~prefix:"gadget " line then
    let s = after "gadget " line in
    let stop = List.filter_map (String.index_opt s) [ '['; '('; ':' ] in
    Some (String.trim (String.sub s 0 (List.fold_left min (String.length s) stop)))
  else if String.starts_with ~prefix:"program" line then Some "program"
  else None

(* each unit with the text after its `requires`, in the order of the file *)
let read (text : string) : (string * string) list =
  let without_return l =
    if String.ends_with ~suffix:"\r" l then String.sub l 0 (String.length l - 1) else l
  in
  let rec go current acc = function
    | [] -> List.rev acc
    | line :: rest -> (
        let line = without_return line in
        let indented = line = "" || line.[0] = ' ' || line.[0] = '\t' in
        let t = String.trim line in
        match current with
        | _ when not indented -> go (unit_of line) acc rest
        | Some u when String.starts_with ~prefix:keyword t -> go current ((u, after keyword t) :: acc) rest
        | _ -> go current acc rest)
  in
  go None [] (String.split_on_char '\n' text)
