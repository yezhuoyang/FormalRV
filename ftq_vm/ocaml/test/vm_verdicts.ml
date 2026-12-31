(* Verdict tests of the resource VM (standard library only).

   usage: vm_verdicts VM FIXTURES EXPECTED.tsv [CASES] [--actual]

   Each row of the table and each case of the case files runs the built VM once on a listing with
   `--json --validate-resources` and compares fields of the verdict it prints.  Checked for every
   run besides the fields: the VM prints exactly one JSON object, and its exit code is 2 for status
   ERROR, 3 for INCONCLUSIVE, 4 for VM_FAILURE and 0 otherwise.  The test fails when any run differs.

   The table.  Columns, separated by tabs (the first row is the header):

     listing   a file of FIXTURES
     variant   `plain`, or `hash-line`: the listing with the line `# note` put before its first
               line (fixture listings hold no `#` line, as every listing of the repository)
     options   further VM options separated by spaces, or `-`
     expect    `path=value` pairs separated by spaces: `path` names a field of the verdict (keys
               joined by `.`; a number is the place of an item in a list, from 0; `length` after a
               text field is its length in bytes), `value` is its text: a string without its quotes, a number as
               printed, `true`, `false`, `null`, or `<absent>` for a field the verdict lacks.
               `path<=N` and `path>=N` bound a field that is a whole number, N one too, without
               a sign (for a count that may move without the verdict moving).
               Short forms: `no-findings` (the six rule counts of `protocol_findings` are 0),
               `only:RULE` (the five other rule counts are 0), and `services=G,F,D,C,R,A` (the six
               fields of `service_reservations`: max_parallel_gates, factories, decoders,
               classical_data_bandwidth, qubit_routing_bandwidth, ancilla_bandwidth)

   Case FILES.  Every `*.cases` file of the folder CASES; one file per subject.  A file holds
   listings and cases; blank lines separate them and there is no comment form (a case has `note`).

     listing NAME            the lines that follow, each `| ` and a line of the listing (`|` alone
     | first line            for an empty line)
     | second line

     listing NAME from PATH  a committed listing, PATH from the repository root (the nearest
                             directory above dune's source root that holds lakefile.toml); a file,
                             or a stage folder, which the VM reads itself

     case NAME               the lines of a case are indented by two spaces
       of LISTING            its listing, before the changes below
       machine FIELD VALUE   the number of FIELD in the machine line
       line N | TEXT         line N is TEXT
       drop N                line N is removed (`drop N-M`: lines N to M)
       after N | TEXT        TEXT is a new line after line N (0: before the first line); several
                             after the same line keep their order
       options OPTS          further VM options
       inputs | TEXT         a line of the case's execution inputs, the file given to the VM with
                             `--inputs`; several make the file's lines in order
       inputs from PATH      a committed inputs file instead, PATH from the repository root
       note TEXT             free text
       expect PAIRS          as the table's column
       contains PATH | TEXT  the field PATH of the verdict, as `expect` shows it, holds TEXT (for a
                             message, whose words `expect` cannot hold)
       lacks PATH | TEXT     it does not hold TEXT

       in MEMBER             the `line`, `drop` and `after` lines that follow are in this file of
                             the stage folder (required for a committed stage folder, and only there)

   Every line number of a case is a line of its listing, or of the named file of its stage folder,
   as written or committed, whatever the case's other changes.  For a changed stage folder the VM
   is given a copy of the folder with the changed files rewritten; this test never joins a stage.  `--actual` prints, for every case, the `expect`
   line the VM gives it now: the way to renew expectations after an intended change. *)

open Verdict_json

let words s = List.filter (( <> ) "") (String.split_on_char ' ' s)

let rules =
  [
    "gate_without_route";
    "read_before_decode";
    "read_unwritten";
    "syndrome_never_decoded";
    "record_overwrite";
    "record_rewritten_before_read";
  ]

(* The short forms written out as path=value pairs. *)
let expand pair =
  let zero rule = Printf.sprintf "protocol_findings.%s.count=0" rule in
  if pair = "no-findings" then List.map zero rules
  else if String.length pair > 5 && String.sub pair 0 5 = "only:" then (
    let rule = String.sub pair 5 (String.length pair - 5) in
    if not (List.mem rule rules) then (
      prerr_endline ("unknown rule " ^ rule);
      exit 2);
    List.map zero (List.filter (( <> ) rule) rules))
  else if String.length pair > 9 && String.sub pair 0 9 = "services=" then (
    match String.split_on_char ',' (String.sub pair 9 (String.length pair - 9)) with
    | [ _; _; _; _; _; _ ] as values ->
        List.map2
          (fun k v -> Printf.sprintf "service_reservations.%s=%s" k v)
          [
            "max_parallel_gates";
            "factories";
            "decoders";
            "classical_data_bandwidth";
            "qubit_routing_bandwidth";
            "ancilla_bandwidth";
          ]
          values
    | _ ->
        prerr_endline ("six values expected in " ^ pair);
        exit 2)
  else [ pair ]

(* One run of the VM on [listing] and the comparison with [expect]; [complain] reports a
   difference, [actual] receives the verdict (for `--actual`). *)
let check ~vm ~out ~err ~complain ?(actual = fun _ -> ()) ?(extra = []) ?(texts = []) ~where listing options
    expect =
  let args =
    (listing :: "--json" :: "--validate-resources" :: (if options = "-" then [] else words options)) @ extra
  in
  let code = Sys.command (Filename.quote_command vm ~stdout:out ~stderr:err args) in
  match parse_json (String.trim (read out)) with
  | exception Bad m ->
      complain (Printf.sprintf "no verdict (exit %d): %s; stderr: %s" code m (String.trim (read err)))
  | verdict ->
      actual verdict;
      let status = shown (field verdict [ "status" ]) in
      let wanted = match status with "ERROR" -> 2 | "INCONCLUSIVE" -> 3 | "VM_FAILURE" -> 4 | _ -> 0 in
      if code <> wanted then complain (Printf.sprintf "exit code %d with status %s" code status);
      List.iter
        (fun (wanted, path, text) ->
          let got = shown (field verdict (String.split_on_char '.' path)) in
          let n = String.length text and m = String.length got in
          let rec from i = i + n <= m && (String.sub got i n = text || from (i + 1)) in
          if from 0 <> wanted then
            complain
              (Printf.sprintf "%s %s `%s`: %s" path (if wanted then "does not hold" else "holds") text got))
        texts;
      List.iter
        (fun pair ->
          match String.index_opt pair '=' with
          | None ->
              Printf.eprintf "%s: `%s` is not path=value\n" where pair;
              exit 2
          | Some at ->
              let path = String.sub pair 0 at
              and want = String.sub pair (at + 1) (String.length pair - at - 1) in
              let bound = if path <> "" then path.[String.length path - 1] else ' ' in
              if bound = '<' || bound = '>' then (
                let path = String.sub path 0 (String.length path - 1) in
                let got = shown (field verdict (String.split_on_char '.' path)) in
                let whole t = t <> "" && String.for_all (fun c -> c >= '0' && c <= '9') t in
                if not (whole want) then (
                  Printf.eprintf "%s: `%s`: a whole number expected after the bound\n" where pair;
                  exit 2);
                (* whole numbers of any size: the shorter is the smaller, then the order of the digits *)
                let strip t =
                  let i = ref 0 in
                  while !i < String.length t - 1 && t.[!i] = '0' do
                    incr i
                  done;
                  String.sub t !i (String.length t - !i)
                in
                let le a b =
                  let a = strip a and b = strip b in
                  String.length a < String.length b || (String.length a = String.length b && a <= b)
                in
                if not (whole got) then
                  complain (Printf.sprintf "%s is %s, expected a whole number %c= %s" path got bound want)
                else if not (if bound = '<' then le got want else le want got) then
                  complain (Printf.sprintf "%s is %s, expected %c= %s" path got bound want))
              else
                let got = shown (field verdict (String.split_on_char '.' path)) in
                if got <> want then complain (Printf.sprintf "%s is %s, expected %s" path got want))
        (List.concat_map expand (words expect))

(* Case files *)

type base = Inline of string array | Committed of string

(* A change of a case names the member of a stage folder it is in ("": a one-file listing). *)
type case = {
  cname : string;
  mutable base : string;
  mutable machine : (string * string) list;
  mutable member : string;
  mutable replaced : (string * (int * string)) list;
  mutable dropped : (string * (int * int)) list;
  mutable added : (string * (int * string)) list;
  mutable options : string;
  mutable inputs : string list;
  mutable inputs_from : string;
  mutable texts : (bool * string * string) list;
  mutable expect : string;
  at : int;
}

let starts prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

let after prefix s = String.sub s (String.length prefix) (String.length s - String.length prefix)
let chomp l = if l <> "" && l.[String.length l - 1] = '\r' then String.sub l 0 (String.length l - 1) else l

(* The repository root: the nearest directory at or above dune's source root (or the working
   directory) that holds lakefile.toml. *)
let repository =
  lazy
    (let rec up dir =
       if Sys.file_exists (Filename.concat dir "lakefile.toml") then dir
       else
         let parent = Filename.dirname dir in
         if parent = dir then (
           prerr_endline "no lakefile.toml above the tests: committed listings cannot be found";
           exit 2)
         else up parent
     in
     up (match Sys.getenv_opt "DUNE_SOURCEROOT" with Some d -> d | None -> Sys.getcwd ()))

(* `N | text`: the number, and the text after the bar and one space *)
let numbered ~where s =
  match String.index_opt s '|' with
  | None ->
      Printf.eprintf "%s: `N | text` expected\n" where;
      exit 2
  | Some bar ->
      let n =
        match int_of_string_opt (String.trim (String.sub s 0 bar)) with
        | Some n -> n
        | None ->
            Printf.eprintf "%s: a line number expected before the bar\n" where;
            exit 2
      in
      let rest = String.sub s (bar + 1) (String.length s - bar - 1) in
      (n, if starts " " rest then after " " rest else rest)

let read_cases path =
  let lines = Array.of_list (List.map chomp (String.split_on_char '\n' (read path))) in
  let bases = Hashtbl.create 16 and cases = ref [] in
  let i = ref 0 and n = Array.length lines in
  while !i < n do
    let l = lines.(!i) and where = Printf.sprintf "%s:%d" path (!i + 1) in
    incr i;
    if String.trim l = "" then ()
    else if starts "listing " l then (
      match words (after "listing " l) with
      | [ name ] ->
          let body = ref [] in
          while !i < n && starts "|" lines.(!i) do
            let t = after "|" lines.(!i) in
            body := (if starts " " t then after " " t else t) :: !body;
            incr i
          done;
          Hashtbl.replace bases name (Inline (Array.of_list (List.rev !body)))
      | [ name; "from"; file ] -> Hashtbl.replace bases name (Committed file)
      | _ ->
          Printf.eprintf "%s: `listing NAME` or `listing NAME from PATH` expected\n" where;
          exit 2)
    else if starts "case " l then (
      let c =
        {
          cname = String.trim (after "case " l);
          base = "";
          machine = [];
          member = "";
          replaced = [];
          dropped = [];
          added = [];
          options = "-";
          inputs = [];
          inputs_from = "";
          texts = [];
          expect = "";
          at = !i;
        }
      in
      while !i < n && starts "  " lines.(!i) do
        let d = after "  " lines.(!i) and where = Printf.sprintf "%s:%d" path (!i + 1) in
        incr i;
        if starts "of " d then c.base <- String.trim (after "of " d)
        else if starts "machine " d then (
          match words (after "machine " d) with
          | [ f; v ] -> c.machine <- c.machine @ [ (f, v) ]
          | _ ->
              Printf.eprintf "%s: `machine FIELD VALUE` expected\n" where;
              exit 2)
        else if starts "in " d then c.member <- String.trim (after "in " d)
        else if starts "line " d then
          c.replaced <- (c.member, numbered ~where (after "line " d)) :: c.replaced
        else if starts "after " d then c.added <- c.added @ [ (c.member, numbered ~where (after "after " d)) ]
        else if starts "drop " d then (
          let lo, hi =
            match String.split_on_char '-' (String.trim (after "drop " d)) with
            | [ a ] -> (a, a)
            | [ a; b ] -> (a, b)
            | _ -> ("", "")
          in
          match (int_of_string_opt lo, int_of_string_opt hi) with
          | Some lo, Some hi -> c.dropped <- (c.member, (lo, hi)) :: c.dropped
          | _ ->
              Printf.eprintf "%s: `drop N` or `drop N-M` expected\n" where;
              exit 2)
        else if starts "options " d then c.options <- String.trim (after "options " d)
        else if starts "inputs from " d then c.inputs_from <- String.trim (after "inputs from " d)
        else if starts "inputs |" d then
          let t = after "inputs |" d in
          c.inputs <- c.inputs @ [ (if starts " " t then after " " t else t) ]
        else if starts "expect " d then c.expect <- after "expect " d
        else if starts "contains " d || starts "lacks " d then
          let wanted = starts "contains " d in
          let rest = after (if wanted then "contains " else "lacks ") d in
          match String.index_opt rest '|' with
          | None ->
              Printf.eprintf "%s: `PATH | TEXT` expected\n" where;
              exit 2
          | Some bar ->
              let t = String.sub rest (bar + 1) (String.length rest - bar - 1) in
              c.texts <-
                c.texts
                @ [ (wanted, String.trim (String.sub rest 0 bar), if starts " " t then after " " t else t) ]
        else if starts "note " d || d = "note" then ()
        else (
          Printf.eprintf "%s: unknown line of a case\n" where;
          exit 2)
      done;
      if c.base = "" || c.expect = "" then (
        Printf.eprintf "%s:%d: case %s needs `of` and `expect`\n" path c.at c.cname;
        exit 2);
      if c.inputs <> [] && c.inputs_from <> "" then (
        Printf.eprintf "%s:%d: case %s has both `inputs |` lines and `inputs from`\n" path c.at c.cname;
        exit 2);
      cases := c :: !cases)
    else (
      Printf.eprintf "%s: `listing` or `case` expected\n" where;
      exit 2)
  done;
  (bases, List.rev !cases)

(* The machine line with the number of [field] replaced by [value]. *)
let set_machine ~where line (field, value) =
  let key = field ^ ": " in
  let word c = match c with 'a' .. 'z' | '_' | '0' .. '9' -> true | _ -> false in
  let rec find i =
    if i + String.length key > String.length line then None
    else if String.sub line i (String.length key) = key && (i = 0 || not (word line.[i - 1])) then Some i
    else find (i + 1)
  in
  match find 0 with
  | None ->
      Printf.eprintf "%s: the machine line has no field %s\n" where field;
      exit 2
  | Some i ->
      let from = i + String.length key in
      let stop = ref from in
      while !stop < String.length line && match line.[!stop] with '0' .. '9' | '-' -> true | _ -> false do
        incr stop
      done;
      String.sub line 0 from ^ value ^ String.sub line !stop (String.length line - !stop)

let with_machine ~where machine lines =
  if machine = [] then lines
  else
    Array.map
      (fun l -> if starts "machine {" l then List.fold_left (set_machine ~where) l machine else l)
      lines

(* The lines of [member] of a case's listing with the case's changes in that member; every line
   number is a line of the member as written or committed.  The machine line, where the member
   has it, takes the case's machine values. *)
let edited ~where (c : case) member (lines : string array) =
  let own l = List.filter_map (fun (m, x) -> if m = member then Some x else None) l in
  let replaced = own c.replaced and dropped = own c.dropped and added = own c.added in
  let n = Array.length lines and b = Buffer.create 4096 in
  let line t =
    Buffer.add_string b t;
    Buffer.add_char b '\n'
  in
  let adds k = List.iter (fun (at, t) -> if at = k then line t) added in
  let inside k =
    if k < 1 || k > n then (
      Printf.eprintf "%s: line %d is outside the listing\n" where k;
      exit 2)
  in
  List.iter (fun (k, _) -> inside k) replaced;
  List.iter
    (fun (lo, hi) ->
      inside lo;
      inside hi)
    dropped;
  List.iter (fun (k, _) -> if k <> 0 then inside k) added;
  let lines = with_machine ~where c.machine lines in
  adds 0;
  Array.iteri
    (fun i t ->
      let k = i + 1 in
      (match List.assoc_opt k replaced with
      | Some t -> line t
      | None -> if not (List.exists (fun (lo, hi) -> lo <= k && k <= hi) dropped) then line t);
      adds k)
    lines;
  Buffer.contents b

let members (c : case) =
  List.sort_uniq compare (List.map fst c.replaced @ List.map fst c.dropped @ List.map fst c.added)

let split_lines text =
  let l = String.split_on_char '\n' text in
  let l = match List.rev l with "" :: rest -> List.rev rest | _ -> l in
  Array.of_list (List.map chomp l)

let rec remove path =
  if Sys.is_directory path then (
    Array.iter (fun f -> remove (Filename.concat path f)) (Sys.readdir path);
    Sys.rmdir path)
  else Sys.remove path

(* A committed stage folder under a case's changes: a copy of its files, the changed members
   rewritten.  The VM joins the copy as it joins the folder; nothing here reads `sources`. *)
let folder_copy ~where (c : case) dir target =
  (try remove target with Sys_error _ -> ());
  Sys.mkdir target 0o755;
  let files = Array.to_list (Sys.readdir dir) in
  List.iter
    (fun m ->
      if m = "" || m = "sources" || not (List.mem m files) then (
        Printf.eprintf "%s: a change of a stage folder names one of its files with `in` (%s)\n" where
          (if m = "" then "none named" else m);
        exit 2))
    (members c);
  let machine_seen = ref false in
  List.iter
    (fun f ->
      let text = read (Filename.concat dir f) in
      let lines = split_lines text in
      let has_machine = f <> "sources" && Array.exists (starts "machine {") lines in
      if has_machine then machine_seen := true;
      if List.mem f (members c) || (has_machine && c.machine <> []) then
        write (Filename.concat target f) (edited ~where c f lines)
      else write (Filename.concat target f) text)
    files;
  if c.machine <> [] && not !machine_seen then (
    Printf.eprintf "%s: no machine line to change in %s\n" where dir;
    exit 2)

let () =
  let actual_mode = Array.exists (( = ) "--actual") Sys.argv in
  let vm, fixtures, table, case_dir =
    match List.filter (( <> ) "--actual") (Array.to_list Sys.argv) with
    | [ _; vm; fixtures; table ] -> (vm, fixtures, table, None)
    | [ _; vm; fixtures; table; cases ] -> (vm, fixtures, table, Some cases)
    | _ ->
        prerr_endline "usage: vm_verdicts VM FIXTURES EXPECTED.tsv [CASES] [--actual]";
        exit 2
  in
  let rows =
    match List.filter (fun l -> String.trim l <> "") (String.split_on_char '\n' (read table)) with
    | _header :: rows -> rows
    | [] ->
        prerr_endline "empty table";
        exit 2
  in
  let out = Filename.temp_file "vm_verdicts" ".json"
  and err = Filename.temp_file "vm_verdicts" ".err"
  and copy = Filename.temp_file "vm_verdicts" ".sysprog"
  and inputs = Filename.temp_file "vm_verdicts" ".inputs" in
  let folder = copy ^ ".d" in
  let failures = ref 0 and ran = ref 0 in
  List.iteri
    (fun i row ->
      incr ran;
      let name, variant, options, expect =
        match String.split_on_char '\t' (chomp row) with
        | [ a; b; c; d ] -> (a, b, c, d)
        | _ ->
            Printf.eprintf "row %d: four tab-separated columns expected\n" (i + 2);
            exit 2
      in
      let label = Printf.sprintf "%s [%s%s]" name variant (if options = "-" then "" else " " ^ options) in
      let complain m =
        incr failures;
        Printf.printf "FAIL %s: %s\n" label m
      in
      let listing =
        match variant with
        | "plain" -> Filename.concat fixtures name
        | "hash-line" ->
            write copy ("# note\n" ^ read (Filename.concat fixtures name));
            copy
        | v ->
            Printf.eprintf "row %d: unknown variant %s\n" (i + 2) v;
            exit 2
      in
      check ~vm ~out ~err ~complain ~where:(Printf.sprintf "row %d" (i + 2)) listing options expect)
    rows;
  (match case_dir with
  | None -> ()
  | Some dir ->
      let files =
        List.sort compare
          (List.filter (fun f -> Filename.check_suffix f ".cases") (Array.to_list (Sys.readdir dir)))
      in
      List.iter
        (fun file ->
          let path = Filename.concat dir file in
          let bases, cases = read_cases path in
          List.iter
            (fun (c : case) ->
              incr ran;
              let where = Printf.sprintf "%s:%d" path c.at in
              let complain m =
                incr failures;
                Printf.printf "FAIL %s: %s: %s\n" file c.cname m
              in
              let changed = members c <> [] || c.machine <> [] in
              let one_file lines =
                if List.exists (( <> ) "") (members c) then (
                  Printf.eprintf "%s: `in` is for a stage folder\n" where;
                  exit 2);
                if c.machine <> [] && not (Array.exists (starts "machine {") lines) then (
                  Printf.eprintf "%s: no machine line to change\n" where;
                  exit 2);
                write copy (edited ~where c "" lines);
                copy
              in
              let listing =
                match Hashtbl.find_opt bases c.base with
                | None ->
                    Printf.eprintf "%s: no listing %s in this file\n" where c.base;
                    exit 2
                | Some (Inline lines) -> one_file lines
                | Some (Committed rel) ->
                    let source = Filename.concat (Lazy.force repository) rel in
                    if not (Sys.file_exists source) then (
                      Printf.eprintf "%s: %s is not in the repository\n" where rel;
                      exit 2);
                    if not changed then source
                    else if Sys.is_directory source then (
                      folder_copy ~where c source folder;
                      folder)
                    else one_file (split_lines (read source))
              in
              (* `--actual`: the `expect` line this VM gives the case, for a table that has to change *)
              let actual verdict =
                if actual_mode then
                  let get p = shown (field verdict (String.split_on_char '.' p)) in
                  let count r = get ("protocol_findings." ^ r ^ ".count") in
                  let line =
                    if get "status" = "ERROR" || get "status" = "INCONCLUSIVE" then
                      Printf.sprintf "status=%s code=%s line=%s" (get "status") (get "code") (get "line")
                    else
                      Printf.sprintf
                        "status=%s runtime_upper_bound_ns=%s peak_qubits_upper_bound=%s services=%s %s"
                        (get "status") (get "runtime_upper_bound_ns") (get "peak_qubits_upper_bound")
                        (String.concat ","
                           (List.map
                              (fun k -> get ("service_reservations." ^ k))
                              [
                                "max_parallel_gates";
                                "factories";
                                "decoders";
                                "classical_data_bandwidth";
                                "qubit_routing_bandwidth";
                                "ancilla_bandwidth";
                              ]))
                        (if List.for_all (fun r -> count r = "0") rules then "no-findings"
                         else
                           String.concat " "
                             (List.map
                                (fun r -> Printf.sprintf "protocol_findings.%s.count=%s" r (count r))
                                rules))
                  in
                  Printf.printf "ACTUAL %s:%d %s\n  expect %s\n" file c.at c.cname line
              in
              let extra =
                if c.inputs <> [] then (
                  write inputs (String.concat "\n" c.inputs ^ "\n");
                  [ "--inputs"; inputs ])
                else if c.inputs_from <> "" then (
                  let source = Filename.concat (Lazy.force repository) c.inputs_from in
                  if not (Sys.file_exists source) then (
                    Printf.eprintf "%s: %s is not in the repository\n" where c.inputs_from;
                    exit 2);
                  [ "--inputs"; source ])
                else []
              in
              check ~vm ~out ~err ~complain ~actual ~extra ~texts:c.texts ~where listing c.options c.expect)
            cases)
        files);
  List.iter (fun f -> try remove f with Sys_error _ -> ()) [ out; err; copy; folder; inputs ];
  Printf.printf "%d rows and cases, %d failures\n" !ran !failures;
  if !failures > 0 then exit 1
