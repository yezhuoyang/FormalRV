(* Verdict tests of the resource VM (standard library only).

   usage: vm_verdicts VM FIXTURES EXPECTED.tsv

   Each row of the table runs the built VM once on a fixture listing with `--json
   --validate-resources` and compares fields of the verdict it prints.  Columns, separated by
   tabs (the first row is the header):

     listing   a file of FIXTURES
     variant   `plain`, or `hash-line`: the listing with the line `# note` put before its first
               line (fixture listings hold no `#` line, as every listing of the repository)
     options   further VM options separated by spaces, or `-`
     expect    `path=value` pairs separated by spaces: `path` names a field of the verdict (keys
               joined by `.`), `value` is its text: a string without its quotes, a number as
               printed, `true`, `false`, `null`, or `<absent>` for a field the verdict lacks.
               Two short forms for the verdict's `protocol_findings`: `no-findings` (the five
               rule counts are 0) and `only:RULE` (the four other rule counts are 0)

   Checked for every row besides the pairs: the VM prints exactly one JSON object, and its exit
   code is 2 for status ERROR and 0 otherwise.  The test fails when any row differs. *)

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
  | k :: rest -> (match j with Obj fs -> (match List.assoc_opt k fs with Some v -> field v rest | None -> None) | _ -> None)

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

let words s = List.filter (( <> ) "") (String.split_on_char ' ' s)

let rules = [ "gate_without_route"; "read_before_decode"; "read_unwritten"; "syndrome_never_decoded"; "record_overwrite" ]

(* The short forms written out as path=value pairs. *)
let expand pair =
  let zero rule = Printf.sprintf "protocol_findings.%s.count=0" rule in
  if pair = "no-findings" then List.map zero rules
  else if String.length pair > 5 && String.sub pair 0 5 = "only:" then (
    let rule = String.sub pair 5 (String.length pair - 5) in
    if not (List.mem rule rules) then (prerr_endline ("unknown rule " ^ rule); exit 2);
    List.map zero (List.filter (( <> ) rule) rules))
  else [ pair ]

let () =
  let vm, fixtures, table = match Sys.argv with
    | [| _; vm; fixtures; table |] -> vm, fixtures, table
    | _ -> prerr_endline "usage: vm_verdicts VM FIXTURES EXPECTED.tsv"; exit 2 in
  let rows = match List.filter (fun l -> String.trim l <> "") (String.split_on_char '\n' (read table)) with
    | _header :: rows -> rows
    | [] -> prerr_endline "empty table"; exit 2 in
  let out = Filename.temp_file "vm_verdicts" ".json" and err = Filename.temp_file "vm_verdicts" ".err"
  and copy = Filename.temp_file "vm_verdicts" ".sysprog" in
  let failures = ref 0 in
  List.iteri (fun i row ->
    let row = if row <> "" && row.[String.length row - 1] = '\r' then String.sub row 0 (String.length row - 1) else row in
    let name, variant, options, expect = match String.split_on_char '\t' row with
      | [ a; b; c; d ] -> a, b, c, d
      | _ -> Printf.eprintf "row %d: four tab-separated columns expected\n" (i + 2); exit 2 in
    let label = Printf.sprintf "%s [%s%s]" name variant (if options = "-" then "" else " " ^ options) in
    let complain fmt = Printf.ksprintf (fun m -> incr failures; Printf.printf "FAIL %s: %s\n" label m) fmt in
    let listing = match variant with
      | "plain" -> Filename.concat fixtures name
      | "hash-line" -> write copy ("# note\n" ^ read (Filename.concat fixtures name)); copy
      | v -> Printf.eprintf "row %d: unknown variant %s\n" (i + 2) v; exit 2 in
    let args = listing :: "--json" :: "--validate-resources" :: (if options = "-" then [] else words options) in
    let code = Sys.command (Filename.quote_command vm ~stdout:out ~stderr:err args) in
    match parse_json (String.trim (read out)) with
    | exception Bad m -> complain "no verdict (exit %d): %s; stderr: %s" code m (String.trim (read err))
    | verdict ->
      let status = shown (field verdict [ "status" ]) in
      if code <> (if status = "ERROR" then 2 else 0) then complain "exit code %d with status %s" code status;
      List.iter (fun pair ->
        match String.index_opt pair '=' with
        | None -> Printf.eprintf "row %d: `%s` is not path=value\n" (i + 2) pair; exit 2
        | Some at ->
          let path = String.sub pair 0 at and want = String.sub pair (at + 1) (String.length pair - at - 1) in
          let got = shown (field verdict (String.split_on_char '.' path)) in
          if got <> want then complain "%s is %s, expected %s" path got want) (List.concat_map expand (words expect))) rows;
  List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) [ out; err; copy ];
  Printf.printf "%d rows, %d failures\n" (List.length rows) !failures;
  if !failures > 0 then exit 1
