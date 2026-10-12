(* The verdict the resource VM prints, as a tree, and the two file helpers the tests share
   (standard library only). *)

type json = Null | Bool of bool | Num of string | Str of string | Arr of json list | Obj of (string * json) list

exception Bad of string

let parse_json (s : string) : json =
  let n = String.length s and pos = ref 0 in
  let peek () = if !pos < n then s.[!pos] else '\000' in
  let rec space () = if !pos < n && (match s.[!pos] with ' ' | '\n' | '\r' | '\t' -> true | _ -> false) then (incr pos; space ()) in
  let expect c = space (); if peek () <> c then raise (Bad (Printf.sprintf "expected %c at %d" c !pos)); incr pos in
  let literal word v =
    if !pos + String.length word <= n && String.sub s !pos (String.length word) = word then (pos := !pos + String.length word; v)
    else raise (Bad (Printf.sprintf "unexpected text at %d" !pos)) in
  let string () =
    expect '"';
    let b = Buffer.create 32 in
    let rec go () =
      if !pos >= n then raise (Bad "unterminated string");
      let c = s.[!pos] in
      incr pos;
      if c = '"' then ()
      else if c = '\\' then (
        if !pos >= n then raise (Bad "unterminated escape");
        let e = s.[!pos] in
        incr pos;
        (match e with
         | 'n' -> Buffer.add_char b '\n' | 'r' -> Buffer.add_char b '\r' | 't' -> Buffer.add_char b '\t'
         | 'b' -> Buffer.add_char b '\b' | 'f' -> Buffer.add_char b '\012'
         | 'u' ->
           if !pos + 4 > n then raise (Bad "short \\u escape");
           let code = int_of_string ("0x" ^ String.sub s !pos 4) in
           pos := !pos + 4;
           (* the VM escapes control characters only *)
           if code < 128 then Buffer.add_char b (Char.chr code) else Buffer.add_string b (Printf.sprintf "\\u%04x" code)
         | c -> Buffer.add_char b c);
        go ())
      else (Buffer.add_char b c; go ()) in
    go (); Buffer.contents b in
  let rec value () =
    space ();
    match peek () with
    | '{' ->
      incr pos; space ();
      if peek () = '}' then (incr pos; Obj [])
      else (
        let rec fields acc =
          space ();
          let k = string () in
          expect ':';
          let v = value () in
          space ();
          if peek () = ',' then (incr pos; fields ((k, v) :: acc))
          else (expect '}'; Obj (List.rev ((k, v) :: acc))) in
        fields [])
    | '[' ->
      incr pos; space ();
      if peek () = ']' then (incr pos; Arr [])
      else (
        let rec items acc =
          let v = value () in
          space ();
          if peek () = ',' then (incr pos; items (v :: acc))
          else (expect ']'; Arr (List.rev (v :: acc))) in
        items [])
    | '"' -> Str (string ())
    | 't' -> literal "true" (Bool true)
    | 'f' -> literal "false" (Bool false)
    | 'n' -> literal "null" Null
    | _ ->
      let start = !pos in
      while !pos < n && (match s.[!pos] with '0' .. '9' | '-' | '+' | '.' | 'e' | 'E' -> true | _ -> false) do incr pos done;
      if !pos = start then raise (Bad (Printf.sprintf "unexpected character at %d" start));
      Num (String.sub s start (!pos - start)) in
  let v = value () in
  space ();
  if !pos <> n then raise (Bad (Printf.sprintf "text after the verdict at %d" !pos));
  v

let rec field (j : json) = function
  | [] -> Some j
  | k :: rest ->
    (match j with
     | Obj fs -> (match List.assoc_opt k fs with Some v -> field v rest | None -> None)
     | Arr items ->
       (match int_of_string_opt k with
        | Some i when i >= 0 -> (match List.nth_opt items i with Some v -> field v rest | None -> None)
        | _ -> None)
     | Str t when k = "length" && rest = [] -> Some (Num (string_of_int (String.length t)))
     | _ -> None)

let shown = function
  | None -> "<absent>"
  | Some Null -> "null"
  | Some (Bool b) -> string_of_bool b
  | Some (Num t) -> t
  | Some (Str t) -> t
  | Some (Arr _) -> "<array>"
  | Some (Obj _) -> "<object>"

let read path =
  let c = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr c) (fun () -> really_input_string c (in_channel_length c))

let write path text =
  let c = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out_noerr c) (fun () -> output_string c text)
