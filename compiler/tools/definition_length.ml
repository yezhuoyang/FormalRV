(* How long a definition may be.

     ocaml compiler/tools/definition_length.ml [--lower] [REPOSITORY]

   A top-level definition of the compiler, its analyses or the resource VM has at most 150 lines, as the
   formatter lays them out; tests are not measured. `long_definitions.txt` beside this program names the longer
   ones that are still to be split, each with the length that it may have. That list only gets shorter: a
   listed definition must not grow, and leaves the list when it is short. `--lower` rewrites the list with
   today's smaller lengths and never raises one.

   The program uses only the standard library, so it runs without a build. It first applies the rules to
   small files with a known answer. A violation gives exit code 1. *)

let most = 150

type definition = { path : string; name : string; length : int }

(* ---- Measuring ---- *)

let first_word line =
  String.sub line 0 (Option.value ~default:(String.length line) (String.index_opt line ' '))

(* What starts at the left margin ends the definition above it: another item or its comment. *)
let starts_item line =
  String.starts_with ~prefix:"(*" line
  || List.mem (first_word line) [ "let"; "and"; "module"; "type"; "exception"; "open"; "include" ]

(* The name that `let`, `let rec` or `and` defines. *)
let defined line =
  match List.filter (( <> ) "") (String.split_on_char ' ' line) with
  | "let" :: "rec" :: name :: _ | "let" :: name :: _ | "and" :: name :: _ -> Some name
  | _ -> None

let definitions path text : definition list =
  let close current found = match current with Some d -> d :: found | None -> found in
  let current, found =
    List.fold_left
      (fun (current, found) line ->
        if starts_item line then
          (Option.map (fun name -> { path; name; length = 1 }) (defined line), close current found)
        else (Option.map (fun d -> { d with length = d.length + 1 }) current, found))
      (None, [])
      (String.split_on_char '\n' (String.trim text))
  in
  List.rev (close current found)

(* ---- The rule ---- *)

let same a b = a.path = b.path && a.name = b.name

(* The longest definition of that file and name (a file can have several `let () =`). *)
let longest d all = List.fold_left (fun n d' -> if same d d' then max n d'.length else n) 0 all

let problems ~listed found =
  let allowed d = max most (longest d listed) in
  List.filter_map
    (fun d ->
      if d.length > allowed d then
        Some
          (Printf.sprintf "%s: `%s` has %d lines, at most %d: split it by subject" d.path d.name d.length
             (allowed d))
      else None)
    found
  @ List.filter_map
      (fun d ->
        if longest d found <= most then
          Some (Printf.sprintf "%s: `%s` is short now, or gone: run this program with --lower" d.path d.name)
        else None)
      listed

let lowered ~listed found =
  List.filter_map
    (fun d ->
      let now = longest d found in
      if now > most then Some { d with length = min d.length now } else None)
    listed

let self_test () =
  let text n =
    "let a = 1\n\n(* b *)\nlet rec b x =\n" ^ String.concat "\n" (List.init (n - 1) (fun _ -> "  x"))
  in
  let listed n = [ { path = "f.ml"; name = "b"; length = n } ] in
  let cases =
    [
      ("a short file", text most, [], 0);
      ("a long definition", text (most + 1), [], 1);
      ("a listed definition", text (most + 9), listed (most + 9), 0);
      ("a listed definition that shrank", text (most + 5), listed (most + 9), 0);
      ("a listed definition that grew", text (most + 10), listed (most + 9), 1);
      ("a listed definition that became short", text most, listed (most + 9), 1);
      ("a listed definition that is gone", "let c = 1", listed (most + 9), 1);
    ]
  in
  let right (_, text, listed, n) = List.length (problems ~listed (definitions "f.ml" text)) = n in
  let wrong = List.filter (fun case -> not (right case)) cases in
  List.iter (fun (name, _, _, _) -> Printf.printf "self-test FAILED: %s\n" name) wrong;
  let lowers = lowered ~listed:(listed 200) (definitions "f.ml" (text 180)) = listed 180 in
  if not lowers then print_endline "self-test FAILED: --lower";
  wrong = [] && lowers

(* ---- Reading the repository ---- *)

let read path = In_channel.with_open_bin path In_channel.input_all

let lines_of_command command =
  let out = Filename.temp_file "lines" ".txt" in
  let code = Sys.command (Filename.quote_command (List.hd command) ~stdout:out (List.tl command)) in
  let text = read out in
  Sys.remove out;
  if code <> 0 then failwith (String.concat " " command ^ ": failed");
  List.filter (( <> ) "") (String.split_on_char '\n' text)

(* The stored verdicts hold the hash of `resource_vm.ml`, so it stays as it is. *)
let measured path =
  let ends suffix = String.ends_with ~suffix path in
  ends ".ml"
  && path <> "ftq_vm/ocaml/resource_vm.ml"
  && (not (List.mem "test" (String.split_on_char '/' path)))
  && not (ends "_cases.ml" || ends "_tests.ml" || ends "_test.ml")

let parse_listed line =
  match String.split_on_char ' ' line with
  | [ length; path; name ] -> { path; name; length = int_of_string length }
  | _ -> failwith ("long_definitions.txt: not `LENGTH PATH NAME`: " ^ line)

let () =
  let options, roots = List.partition (( = ) "--lower") (List.tl (Array.to_list Sys.argv)) in
  let lower = options <> [] and root = match roots with [] -> "." | root :: _ -> root in
  let at path = Filename.concat root path in
  let list = at "compiler/tools/long_definitions.txt" in
  let ok = self_test () in
  let found =
    lines_of_command [ "git"; "-C"; root; "ls-files"; "compiler"; "ftq_vm/ocaml" ]
    |> List.filter (fun path -> measured path && Sys.file_exists (at path))
    |> List.concat_map (fun path -> definitions path (read (at path)))
  in
  let listed = List.map parse_listed (List.filter (( <> ) "") (String.split_on_char '\n' (read list))) in
  let listed = if lower then lowered ~listed found else listed in
  if lower then
    Out_channel.with_open_bin list (fun out ->
        List.iter (fun d -> Printf.fprintf out "%d %s %s\n" d.length d.path d.name) listed);
  let found = problems ~listed found in
  List.iter print_endline found;
  Printf.printf "%d definitions still longer than %d lines; definition length: %s\n" (List.length listed) most
    (match List.length found with 0 -> "OK" | 1 -> "1 violation" | n -> Printf.sprintf "%d violations" n);
  exit (if ok && found = [] then 0 else 1)
