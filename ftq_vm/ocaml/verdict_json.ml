(* JSON as a tree, read strictly (RFC 8259), and two file helpers; standard library only.  The
   VM's tests read the verdict the VM prints with it; the point-folder tool (points/) reads the
   verdict, the compile report and the reference files of a machine point.  A number keeps its
   text; an object keeps its fields in order, repeated keys included.  Refused beyond the grammar: a
   surrogate escape that is not half of a pair, and nesting deeper than [max_depth]. *)

type json =
  | Null
  | Bool of bool
  | Num of string
  | Str of string
  | Arr of json list
  | Obj of (string * json) list

exception Bad of string

(* How deep arrays and objects may nest: far above any verdict, far below any stack. *)
let max_depth = 500

let parse_json (s : string) : json =
  let n = String.length s and pos = ref 0 in
  let peek () = if !pos < n then s.[!pos] else '\000' in
  let rec space () =
    if !pos < n && match s.[!pos] with ' ' | '\n' | '\r' | '\t' -> true | _ -> false then (
      incr pos;
      space ())
  in
  let expect c =
    space ();
    if peek () <> c then raise (Bad (Printf.sprintf "expected %c at %d" c !pos));
    incr pos
  in
  let literal word v =
    if !pos + String.length word <= n && String.sub s !pos (String.length word) = word then (
      pos := !pos + String.length word;
      v)
    else raise (Bad (Printf.sprintf "unexpected text at %d" !pos))
  in
  let hex4 () =
    if !pos + 4 > n then raise (Bad "short \\u escape");
    let digit c =
      match c with
      | '0' .. '9' -> Char.code c - 48
      | 'a' .. 'f' -> Char.code c - 87
      | 'A' .. 'F' -> Char.code c - 55
      | _ -> raise (Bad (Printf.sprintf "bad \\u escape at %d" !pos))
    in
    let code = ref 0 in
    for i = 0 to 3 do
      code := (!code * 16) + digit s.[!pos + i]
    done;
    pos := !pos + 4;
    !code
  in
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
        | 'n' -> Buffer.add_char b '\n'
        | 'r' -> Buffer.add_char b '\r'
        | 't' -> Buffer.add_char b '\t'
        | 'b' -> Buffer.add_char b '\b'
        | 'f' -> Buffer.add_char b '\012'
        | '"' | '\\' | '/' -> Buffer.add_char b e
        | 'u' ->
            (* a code point as UTF-8; a surrogate pair is one code point, a surrogate alone is no text *)
            let code = hex4 () in
            let code =
              if code >= 0xD800 && code <= 0xDBFF && !pos + 6 <= n && s.[!pos] = '\\' && s.[!pos + 1] = 'u'
              then (
                let back = !pos in
                pos := !pos + 2;
                let low = hex4 () in
                if low >= 0xDC00 && low <= 0xDFFF then 0x10000 + ((code - 0xD800) lsl 10) + (low - 0xDC00)
                else (
                  pos := back;
                  code))
              else code
            in
            if not (Uchar.is_valid code) then
              raise (Bad (Printf.sprintf "surrogate escape alone before %d" !pos));
            Buffer.add_utf_8_uchar b (Uchar.of_int code)
        | _ -> raise (Bad (Printf.sprintf "unknown escape at %d" (!pos - 2))));
        go ())
      else if Char.code c < 0x20 then
        raise (Bad (Printf.sprintf "control character in a string at %d" (!pos - 1)))
      else (
        Buffer.add_char b c;
        go ())
    in
    go ();
    Buffer.contents b
  in
  let depth = ref 0 in
  let deeper () =
    incr depth;
    if !depth > max_depth then raise (Bad (Printf.sprintf "nested deeper than %d at %d" max_depth !pos))
  in
  let rec value () =
    space ();
    match peek () with
    | '{' ->
        deeper ();
        incr pos;
        space ();
        let v =
          if peek () = '}' then (
            incr pos;
            Obj [])
          else
            let rec fields acc =
              space ();
              let k = string () in
              expect ':';
              let v = value () in
              space ();
              if peek () = ',' then (
                incr pos;
                fields ((k, v) :: acc))
              else (
                expect '}';
                Obj (List.rev ((k, v) :: acc)))
            in
            fields []
        in
        decr depth;
        v
    | '[' ->
        deeper ();
        incr pos;
        space ();
        let v =
          if peek () = ']' then (
            incr pos;
            Arr [])
          else
            let rec items acc =
              let v = value () in
              space ();
              if peek () = ',' then (
                incr pos;
                items (v :: acc))
              else (
                expect ']';
                Arr (List.rev (v :: acc)))
            in
            items []
        in
        decr depth;
        v
    | '"' -> Str (string ())
    | 't' -> literal "true" (Bool true)
    | 'f' -> literal "false" (Bool false)
    | 'n' -> literal "null" Null
    | _ ->
        (* an optional minus; 0, or digits that do not start with 0; an optional fraction (a dot and
         digits); an optional exponent (e or E, an optional sign, digits) *)
        let start = !pos in
        let digits () =
          let first = !pos in
          while !pos < n && match s.[!pos] with '0' .. '9' -> true | _ -> false do
            incr pos
          done;
          if !pos = first then raise (Bad (Printf.sprintf "unexpected character at %d" first))
        in
        if peek () = '-' then incr pos;
        if peek () = '0' then incr pos else digits ();
        if peek () = '.' then (
          incr pos;
          digits ());
        if peek () = 'e' || peek () = 'E' then (
          incr pos;
          if peek () = '+' || peek () = '-' then incr pos;
          digits ());
        Num (String.sub s start (!pos - start))
  in
  let v = value () in
  space ();
  if !pos <> n then raise (Bad (Printf.sprintf "text after the verdict at %d" !pos));
  v

let rec field (j : json) = function
  | [] -> Some j
  | k :: rest -> (
      match j with
      | Obj fs -> ( match List.assoc_opt k fs with Some v -> field v rest | None -> None)
      | Arr items -> (
          match int_of_string_opt k with
          | Some i when i >= 0 -> ( match List.nth_opt items i with Some v -> field v rest | None -> None)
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
