(* The `machine { ... }` block of a listing: its fields, and when two machines are the same. *)

open Point_text

(* The contents of the first `{ ... }` of `text`, or nothing when it does not close. *)
let braces (text : string) : string option =
  match String.index_opt text '{' with
  | None -> None
  | Some at ->
      let depth = ref 0 and found = ref None and i = ref at in
      while !found = None && !i < String.length text do
        if text.[!i] = '{' then incr depth else if text.[!i] = '}' then decr depth;
        if !depth = 0 then found := Some (String.sub text (at + 1) (!i - at - 1));
        incr i
      done;
      !found

let top_level_fields (body : string) : string list =
  let out = ref [] and depth = ref 0 and start = ref 0 in
  String.iteri
    (fun i c ->
      if c = '(' || c = '[' || c = '{' then incr depth else if c = ')' || c = ']' || c = '}' then decr depth;
      if c = ',' && !depth = 0 then (
        out := String.sub body !start (i - !start) :: !out;
        start := i + 1))
    body;
  List.filter
    (fun f -> strip f <> "")
    (List.rev (String.sub body !start (String.length body - !start) :: !out))

exception Not_a_machine of string

(* One field of a machine block, `key: <natural> <unit>`: the key, the value's digits, the unit.
   A value directly followed by nothing has its last digit read as the unit, as the tool always
   has: `qubits: 16` is 1 of unit `6`. *)
let machine_field (field : string) : (string * (string * string)) option =
  let n = String.length field in
  let i = skip_space field 0 in
  if i >= n || not (is_letter field.[i]) then None
  else begin
    let j = ref (i + 1) in
    while !j < n && is_word field.[!j] do
      incr j
    done;
    let key = String.sub field i (!j - i) in
    let k = skip_space field !j in
    if k >= n || field.[k] <> ':' then None
    else begin
      let d = skip_space field (k + 1) in
      let e = ref d in
      while !e < n && is_digit field.[!e] do
        incr e
      done;
      let digits = String.sub field d (!e - d) in
      let rest = strip (String.sub field !e (n - !e)) in
      if digits = "" then None
      else if rest = "" then
        if String.length digits >= 2 then
          Some
            ( key,
              ( natural (String.sub digits 0 (String.length digits - 1)),
                String.sub digits (String.length digits - 1) 1 ) )
        else None
      else if String.exists is_space rest then None
      else Some (key, (natural digits, rest))
    end
  end

(* The fields of the `machine { ... }` block that starts `machine_text`: key -> (value, unit), in
   the block's order.  [Not_a_machine] when the block is not a list of `key: <natural> <unit>`. *)
let machine_fields (machine_text : string) : (string * (string * string)) list =
  let first_line =
    match String.index_opt machine_text '\n' with
    | Some j -> String.sub machine_text 0 j
    | None -> machine_text
  in
  match if has_at machine_text 0 "machine" then braces first_line else None with
  | None -> raise (Not_a_machine "no one-line `machine { ... }` block at the start")
  | Some body ->
      List.fold_left
        (fun found field ->
          match machine_field field with
          | Some (key, value) when not (List.mem_assoc key found) -> found @ [ (key, value) ]
          | _ ->
              raise
                (Not_a_machine
                   (Printf.sprintf "machine field %s is not `key: <natural> <unit>`, or repeats"
                      (quoted (strip field)))))
        [] (top_level_fields body)

(* What makes two machine inputs the same machine: the parsed fields and the remaining text without
   its blanks (so a reordered or re-spaced copy is the same machine); the bytes when it does not
   parse.  Two machines are the same exactly when this text is equal. *)
let machine_identity (machine : string) : string =
  match if String.is_valid_utf_8 machine then Some (machine_fields machine) else None with
  | Some fields ->
      let rest =
        match String.index_opt machine '\n' with
        | Some j -> String.sub machine (j + 1) (String.length machine - j - 1)
        | None -> ""
      in
      let words =
        List.filter (( <> ) "")
          (String.split_on_char ' ' (String.map (fun c -> if is_space c then ' ' else c) rest))
      in
      "fields\n"
      ^ String.concat ""
          (List.map (fun (k, (v, u)) -> Printf.sprintf "%s %s %s\n" k v u) (List.sort compare fields))
      ^ "rest\n"
      ^ String.concat "" (List.map (fun w -> w ^ "\n") words)
  | None | (exception Not_a_machine _) -> "bytes\n" ^ machine
