(* A compiled machine point as one complete folder: install it, verify it, recover an interrupted
   install.  The executable is point_folder (point_folder.ml, beside this file).

   A point is one machine input and one execution input, the listing compiled for them, the
   compiler's report and the independent VM's verdict.  Two forms
   (docs/design/PROGRAM_STAGE_FOLDERS.md, "Machine points"):

     sensitivity point   <paper>/Resource/Sensitivity/<point>/
         NAME.machine          the machine input of this point
         inputs.ref.json       {"path": <execution inputs, from the repository root>, "md5": ...}
         NAME.<ext>/           the stage folder in the machine layout; its member NAME.machine is
                               byte-equal to the file above
         compile.report.json   the compiler's report; {"status": "REFUSED", "message": ...,
                               "machine_md5": ..., "point_md5": ...} for a refused compile, and then
                               the folder has no stage folder and no vm.json
         vm.json               the VM's standard output (paths in it made relative at install)

     compact point       a sensitivity point without its stage folder: the listing is regenerable
                         (the compile report names its compiler, options and md5); levels 1 and 2
                         check the verdict against the report's `listing_md5`, and level 3 needs the
                         listing compiled again

     paper point        <paper>/Resource/Reports/PaperPoint/
         machine.ref.json, inputs.ref.json, listing.ref.json   {"path", "md5"}: the authored machine
                               input, the execution inputs, and the stage folder at the paper root
         compile.report.json, vm.json                          as above

   The compile report names its inputs and its output as the staged compiler writes them
   (compiler/bin/qec_sys_staged.ml, `--report`): the top-level fields `machine_md5`, `point_md5`
   and `listing_md5`.

   What the checks prove.  Three levels, from weakest to strongest:

     1. Folder consistency ([check_point], also run by scripts/check_audit_layout.py through the
        command `facts`), computed by this tool from the files, never read from a JSON:
          - the folder holds exactly the entries above; neither it nor its stage folder nor a
            member is a link or junction, and none resolves outside the paper's folder; the stage
            folder is the split the shared rule gives for its own text, in the machine layout,
            without `#`;
          - the machine member is byte-equal to the machine input; every referenced file has its
            recorded md5;
          - every spec is the full generated block: a gadget spec holds exactly qubits, runtime,
            service_window and the six services, the program spec exactly qubits and runtime, all
            literals;
          - a spec names a gadget, the program or a maintenance contract, and a gadget with a spec
            is syntactically called (a chain of `call` statements from the program or from a
            maintenance contract's `round_body`).  Which gadgets are reached is NOT decided here:
            it is the VM's finding.
     2. Verdict consistency (same function): the stored vm.json carries the provenance block the VM
        writes ([provenance_values] below); its three md5s equal the md5 this tool computes of the
        joined listing, of the machine member and of the execution-inputs file; mode is "default",
        require_specs is true, bounds_only and loc_count_only are false; the VM source hashes equal
        the sha1 of the VM sources in the tree ([vm_sources]).  For RESOURCE_VALIDATED also:
        full_resource_validation true, inferred_gadget_specs empty, the VM's `machine` echo equal to
        the machine member field by field, the peak qubits and every service reservation within the
        machine member's values, and a gadget has a spec member exactly when the VM checked its
        contract (the keys of `contracts`; `unreached_gadgets` and the report's `unreached` are the
        rest).  No absolute path is stored.
        This level catches a verdict of another listing, machine, inputs, mode or VM source, and
        every careless edit.  It does NOT prove that a VM produced the file: someone who writes all
        the fields consistently by hand passes it.
     3. `verify --rerun VM_EXE`: the VM is first given a one-off listing holding a random number and
        must answer with that listing's md5 and with the source hashes of the tree (a program that
        replays a stored file fails here); then it is run on the folder (default mode,
        `--json --require-specs --machine M --inputs I`) and its JSON must equal the stored one
        apart from `cpu_seconds`, path strings and the memory variables of
        `provenance.environment`.  The run is given the caller's environment without its
        FORMALRV_* and V44_* variables, and with the variables the stored verdict records under
        `provenance.environment.other`, each at its recorded value: a verdict made with a mode
        variable of the VM is the verdict of a run with that variable, and the fresh verdict must
        record the same ones.  A variable recorded as `set` (its value held a path) is not given;
        a recorded name that is not a variable of the VM, a value that is not a plain word, or a
        test hook of the VM is refused before anything runs.  Only this level re-executes
        anything.  It is as strong as VM_EXE is the binary built from the tree's
        sources: the binary reports its own source hash, the tool cannot derive it; the tool prints
        the sha1 of the binary it ran.

   A verdict other than RESOURCE_VALIDATED (`ERROR <code>`, or `ERROR <code> after <limit>` when the
   VM lists a local work limit raised before the refusal, `INCONCLUSIVE <code>` for a run that a work
   limit ended, or `REFUSED` for a refused compile) is accepted only when the caller passes it as the
   recorded verdict (the index of the points states it).  `VM_FAILURE` (the VM failed, exit 4)
   is never a stored verdict.  Nothing is compiled; without --rerun no VM runs.  The tool never writes a verdict.

   Installing.  `install-paper` builds the new stage folder and the new point folder beside their
   targets (`.NAME.<ext>.installing/NAME.<ext>`, `.PaperPoint.installing`), checks them, writes the
   marker `.NAME.<ext>.installing/SWAPPING`, moves the old folders aside (`.NAME.<ext>.replaced`,
   `.PaperPoint.replaced`) and the new ones in, checks again, and only then removes the old ones.  A
   failure before the last check puts everything back.  A failure while removing the old folders
   leaves the new ones installed and is reported as `INSTALLED_WITH_LEFTOVER` (exit 3).  A run that
   was killed leaves dot-folders; the next `install-paper`, or `recover`, reads them: without the
   marker nothing was moved and the staging folders are removed; with the marker and both new
   folders in place and passing the check the install is completed (old folders removed); otherwise
   the old folders are moved back.  Each action is printed.

   exit status: 0 installed / verified / recovered; 1 refused, nothing changed; 3 installed, a
   leftover remains; 2 a command line this tool does not read.

   Text is read as bytes: a blank is one of the six the split rule knows (blank, tab, the two line
   ends, vertical tab, form feed), a digit an ASCII digit, and a byte above 127 is part of a name.
   JSON is read strictly ([Verdict_json]); a repeated key has its last value.  A suffix (`.machine`,
   `.sysprog`) is in lower case on every system.  VM_EXE is a program by the first bytes of its
   file, whatever its name.  On Windows the runtime expands `*` and `?` in a word of the command
   line that names files, as a shell does elsewhere: write `--option=VALUE` where a value may hold
   one. *)

open Verdict_json

let usage =
  "usage: point_folder install OUT_DIR --root DIR --name NAME --machine FILE --inputs FILE\n\
  \                            --compile-report FILE [--listing STAGE --vm-json FILE] [--accept-refusal]\n\
  \       point_folder install-paper OUT_DIR --root DIR --stage PAPER_ROOT/NAME.<ext> --machine FILE\n\
  \                            --inputs FILE --listing STAGE --compile-report FILE --vm-json FILE\n\
  \                            [--accept-refusal] [--replace]\n\
  \       point_folder verify DIR --root DIR [--paper] [--recorded VERDICT] [--rerun VM_EXE [--vm-arg ARG]...]\n\
  \       point_folder recover OUT_DIR --root DIR [--stage PAPER_ROOT/NAME.<ext>]\n\
  \       point_folder facts DIR --root DIR [--paper] [--recorded VERDICT] [--rerun VM_EXE [--vm-arg ARG]...]\n\
  \       point_folder index README\n\
  \   every command but `index` needs --root DIR: the repository the paths in *.ref.json are read\n\
  \   from and whose VM sources a stored verdict must come from\n\
  \   facts: the defects of levels 1 and 2 (with --rerun, of level 3) and what\n\
  \          scripts/check_audit_layout.py reads of a point, as one JSON object; exit 0\n\
  \   index: the recorded verdict of each point, from the first table of README with the columns\n\
  \          `point` and `verdict`, as one JSON object\n\
  \   exit status: 0 installed / verified / recovered; 1 refused, nothing changed; 3 installed, a\n\
  \   leftover remains; 2 a command line this tool does not read"

let report_name = "compile.report.json"
let verdict_name = "vm.json"
let inputs_ref = "inputs.ref.json"
let machine_ref = "machine.ref.json"
let listing_ref = "listing.ref.json"
let validated = "RESOURCE_VALIDATED"
let refused = "REFUSED"
let marker = "SWAPPING"
let machine_suffix = Program_source.machine_suffix
let stage_extensions = Program_source.suffixes

(* The block `"provenance"` the VM writes into its own JSON (always under --require-specs, also in
   a refusal).  Every field is required; the values a point needs are given here, the three md5s
   are recomputed.  --exact-footprints is recorded in provenance but not required: at paper size it
   ran over 7.5 h and 18 GB without a verdict (GE2021, 2026-10-07); a gadget's qubits contract is
   then checked against the VM's region bound, which is never below the per-instance footprint. *)
let provenance_values =
  [ "mode", Str "default"; "require_specs", Bool true; "bounds_only", Bool false; "loc_count_only", Bool false ]

(* Which VM ran: the sha1 the binary carries of each source file it was built from, against the
   tree's file. *)
let vm_sources = [ "vm_source_sha1", "ftq_vm/ocaml/resource_vm.ml"; "vm_symsum_sha1", "ftq_vm/ocaml/symsum.ml" ]

let services =
  [ "gates"; "factories"; "decoders"; "classical_data_bandwidth"; "qubit_routing_bandwidth"; "ancilla_bandwidth" ]

let gadget_spec = [ "qubits"; "runtime"; "service_window" ] @ services (* the generated block *)
let program_spec = [ "qubits"; "runtime" ]

(* VM figure -> the machine field that bounds it (`service_reservations` uses the machine's names) *)
let reservations =
  [ "max_parallel_gates"; "factories"; "decoders"; "classical_data_bandwidth"; "qubit_routing_bandwidth"
  ; "ancilla_bandwidth" ]

let scripts = [ ".py"; ".pyw"; ".bat"; ".cmd"; ".ps1"; ".sh" ]
let md5 (data : string) : string = Digest.to_hex (Digest.string data)
let sha1 = Sha1.hex

(* ── text ──────────────────────────────────────────────────────────────────────────────────── *)

let is_space = Program_source.is_space (* blank, tab, the two line ends, vertical tab, form feed: the split rule's *)
let is_digit c = c >= '0' && c <= '9'
let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_word c = is_letter c || is_digit c || Char.code c >= 128

let strip (s : string) : string =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < n && is_space s.[!i] do incr i done;
  while !j > !i && is_space s.[!j - 1] do decr j done;
  String.sub s !i (!j - !i)

let strip_chars (c : char) (s : string) : string =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < n && s.[!i] = c do incr i done;
  while !j > !i && s.[!j - 1] = c do decr j done;
  String.sub s !i (!j - !i)

let skip_space (s : string) (i : int) : int =
  let i = ref i in
  while !i < String.length s && is_space s.[!i] do incr i done;
  !i

let has_at (s : string) (i : int) (word : string) : bool =
  let k = String.length word in
  i >= 0 && i + k <= String.length s && (let ok = ref true in
                                         for d = 0 to k - 1 do if s.[i + d] <> word.[d] then ok := false done;
                                         !ok)

let find_from (s : string) (i : int) (c : char) : int option = if i >= String.length s then None else String.index_from_opt s i c

(* A string as Python prints it inside a list (the form the messages of this tool have always had). *)
let quoted (s : string) : string =
  let quote = if String.contains s '\'' && not (String.contains s '"') then '"' else '\'' in
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b quote;
  String.iter (fun c ->
      if c = quote || c = '\\' then (Buffer.add_char b '\\'; Buffer.add_char b c)
      else if c = '\n' then Buffer.add_string b "\\n"
      else if c = '\r' then Buffer.add_string b "\\r"
      else if c = '\t' then Buffer.add_string b "\\t"
      else if Char.code c < 0x20 || Char.code c = 0x7f then Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code c))
      else Buffer.add_char b c) s;
  Buffer.add_char b quote;
  Buffer.contents b

let quoted_list (items : string list) : string = "[" ^ String.concat ", " (List.map quoted items) ^ "]"
let rec take n = function x :: rest when n > 0 -> x :: take (n - 1) rest | _ -> []
let sorted_unique (l : string list) : string list = List.sort_uniq compare l

(* A natural number as its digits without leading zeros, so that two of any size compare. *)
let natural (digits : string) : string =
  let n = String.length digits in
  let i = ref 0 in
  while !i < n - 1 && digits.[!i] = '0' do incr i done;
  String.sub digits !i (n - !i)

let natural_compare (a : string) (b : string) : int =
  let c = compare (String.length a) (String.length b) in
  if c <> 0 then c else compare a b

(* ── JSON values ───────────────────────────────────────────────────────────────────────────── *)

(* The fields of an object as a reader of the file sees them: a repeated key has its last value. *)
let fields_of (fields : (string * json) list) : (string * json) list =
  let last = Hashtbl.create 16 and listed = Hashtbl.create 16 in
  List.iter (fun (k, v) -> Hashtbl.replace last k v) fields;
  List.filter_map
    (fun (k, _) -> if Hashtbl.mem listed k then None else (Hashtbl.replace listed k (); Some (k, Hashtbl.find last k)))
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
    match (match String.index_opt text 'e' with Some at -> Some at | None -> String.index_opt text 'E') with
    | Some at -> (String.sub text 0 at, String.sub text (at + 1) (n - at - 1))
    | None -> (text, "0") in
  let mantissa = if neg then String.sub mantissa 1 (String.length mantissa - 1) else mantissa in
  let before, after =
    match String.index_opt mantissa '.' with
    | Some at -> (String.sub mantissa 0 at, String.sub mantissa (at + 1) (String.length mantissa - at - 1))
    | None -> (mantissa, "") in
  if String.length exponent > 9 then None
  else
    match int_of_string_opt (if exponent <> "" && exponent.[0] = '+' then String.sub exponent 1 (String.length exponent - 1) else exponent) with
    | None -> None
    | Some exponent ->
      let digits = before ^ after in
      let first = ref 0 and last = ref (String.length digits) in
      while !first < !last && digits.[!first] = '0' do incr first done;
      while !last > !first && digits.[!last - 1] = '0' do decr last done;
      if !first = !last then Some (false, "", 0)
      else Some (neg, String.sub digits !first (!last - !first), exponent - String.length after + (String.length digits - !last))

let number_equal (x : string) (y : string) : bool =
  match number_value x, number_value y with Some a, Some b -> a = b | _ -> x = y

let rec json_equal (a : json) (b : json) : bool =
  match a, b with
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
    && List.for_all (fun (k, v) -> match Hashtbl.find_opt in_y k with Some w -> json_equal v w | None -> false) x
  | _ -> false

(* What a marker's field says: false for an absent one, null, false, a zero and an empty text,
   list or object; true for everything else. *)
let truthy : json option -> bool = function
  | None | Some Null | Some (Bool false) | Some (Str "") | Some (Arr []) | Some (Obj []) -> false
  | Some (Num text) -> (match number_value text with Some (_, "", _) -> false | _ -> true)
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
          (Printf.sprintf "\\u%04x\\u%04x" (0xD800 lor ((u - 0x10000) lsr 10)) (0xDC00 lor ((u - 0x10000) land 0x3FF)))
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
  | Num t as j -> (match whole j with Some w -> whole_text w | None -> t)
  | Str s -> json_string s
  | Arr l -> "[" ^ String.concat ", " (List.map json_line l) ^ "]"
  | Obj f -> "{" ^ String.concat ", " (List.map (fun (k, v) -> json_string k ^ ": " ^ json_line v) (fields_of f)) ^ "}"

let json_line_opt : json option -> string = function None -> "null" | Some j -> json_line j

(* Over several lines, two blanks a level: the form of everything this tool prints and writes. *)
let rec json_lines (indent : int) : json -> string = function
  | Arr (_ :: _ as l) ->
    let pad = String.make (indent + 2) ' ' in
    "[\n" ^ String.concat ",\n" (List.map (fun v -> pad ^ json_lines (indent + 2) v) l) ^ "\n" ^ String.make indent ' ' ^ "]"
  | Obj (_ :: _ as f) ->
    let pad = String.make (indent + 2) ' ' in
    "{\n"
    ^ String.concat ",\n" (List.map (fun (k, v) -> pad ^ json_string k ^ ": " ^ json_lines (indent + 2) v) f)
    ^ "\n" ^ String.make indent ' ' ^ "}"
  | j -> json_line j

let strings (l : string list) : json = Arr (List.map (fun s -> Str s) l)

(* A value inside a message: None for an absent one, a string bare at the top and quoted inside a
   list (the form the messages of this tool have always had). *)
let rec shown_inside : json -> string = function
  | Null -> "None"
  | Bool true -> "True"
  | Bool false -> "False"
  | Num t as j -> (match whole j with Some w -> whole_text w | None -> t)
  | Str s -> quoted s
  | Arr l -> "[" ^ String.concat ", " (List.map shown_inside l) ^ "]"
  | Obj f -> "{" ^ String.concat ", " (List.map (fun (k, v) -> quoted k ^ ": " ^ shown_inside v) (fields_of f)) ^ "}"

let shown_bare : json option -> string = function None -> "None" | Some (Str s) -> s | Some j -> shown_inside j
let shown_value : json option -> string = function None -> "None" | Some j -> shown_inside j

(* ── paths ─────────────────────────────────────────────────────────────────────────────────── *)

let is_sep c = c = '/' || (Sys.win32 && c = '\\')

(* `a/b`; on Windows with `\` when `a` is written with `\` alone (a `\\?\` path knows no other). *)
let ( // ) (a : string) (b : string) : string =
  if a = "" then b
  else if is_sep a.[String.length a - 1] then a ^ b
  else if Sys.win32 && String.contains a '\\' && not (String.contains a '/') then a ^ "\\" ^ b
  else a ^ "/" ^ b

let name (path : string) : string = Filename.basename path
let parent (path : string) : string = Filename.dirname path
let read = Verdict_json.read
let write = Verdict_json.write
let is_dir (path : string) : bool = try Sys.is_directory path with Sys_error _ -> false
let is_file (path : string) : bool = try (Unix.stat path).Unix.st_kind = Unix.S_REG with Unix.Unix_error _ -> false
let ends_with (suffix : string) (text : string) : bool = String.ends_with ~suffix text

(* How much of a path is its anchor: `/`, `D:/`, `D:` (a path from the working folder of drive D),
   `//server/share/`; nothing for a path from the working folder. *)
let anchor_length (path : string) : int =
  let n = String.length path in
  if Sys.win32 && n >= 2 && path.[1] = ':' then if n >= 3 && is_sep path.[2] then 3 else 2
  else if Sys.win32 && n >= 2 && is_sep path.[0] && is_sep path.[1] then begin
    let i = ref 2 and seen = ref 0 in
    while !i < n && !seen < 2 do
      if is_sep path.[!i] then incr seen;
      if !seen < 2 then incr i
    done;
    min n (!i + 1)
  end
  else if n >= 1 && is_sep path.[0] then 1
  else 0

let pieces_of (rest : string) : string list =
  List.filter (fun piece -> piece <> "" && piece <> ".")
    (String.split_on_char '/' (if Sys.win32 then String.map (fun c -> if c = '\\' then '/' else c) rest else rest))

(* A path as written, without its `.` steps, its doubled separators and its closing separator. *)
let plain (path : string) : string =
  let n = String.length path and anchor = anchor_length path in
  let kept = Buffer.create n in
  let i = ref anchor and first = ref true in
  Buffer.add_string kept (String.sub path 0 anchor);
  while !i < n do
    let separator = ref '/' in
    while !i < n && is_sep path.[!i] do separator := path.[!i]; incr i done;
    let start = !i in
    while !i < n && not (is_sep path.[!i]) do incr i done;
    let step = String.sub path start (!i - start) in
    if step <> "" && step <> "." then begin
      if not !first then Buffer.add_char kept !separator;
      Buffer.add_string kept step;
      first := false
    end
  done;
  if Buffer.length kept = 0 then "." else Buffer.contents kept

(* An absolute path as its anchor (`/`, `D:/`, `//server/share/`) and its steps, `.` dropped and
   `..` taken back. *)
let rec steps (path : string) : string * string list =
  let n = String.length path in
  if Sys.win32 && n >= 2 && path.[1] = ':' && not (n >= 3 && is_sep path.[2]) then begin
    (* `D:x`: from the working folder of the drive, which the system knows *)
    let drive = String.sub path 0 2 in
    let here = try Unix.realpath (drive ^ ".") with Unix.Unix_error _ -> drive ^ "/" in
    steps (here // String.sub path 2 (n - 2))
  end
  else begin
    let path = if Filename.is_relative path then Sys.getcwd () // path else path in
    let anchor = anchor_length path in
    let kept =
      List.fold_left
        (fun kept piece -> if piece = ".." then (match kept with _ :: above -> above | [] -> []) else piece :: kept)
        [] (pieces_of (String.sub path anchor (String.length path - anchor))) in
    (String.sub path 0 anchor, List.rev kept)
  end

let unsteps ((anchor, pieces) : string * string list) : string =
  if pieces = [] then (if anchor = "" then "." else anchor) else anchor // String.concat "/" pieces

let same_step (a : string) (b : string) : bool =
  if Sys.win32 then String.lowercase_ascii a = String.lowercase_ascii b else a = b

let same_anchor (a : string) (b : string) : bool =
  let flat s = String.map (fun c -> if c = '\\' then '/' else c) s in
  same_step (flat a) (flat b)

let same_path (a : string) (b : string) : bool =
  let anchor_a, steps_a = steps a and anchor_b, steps_b = steps b in
  same_anchor anchor_a anchor_b && List.length steps_a = List.length steps_b && List.for_all2 same_step steps_a steps_b

(* The steps of `path` below `above`, when it is strictly below. *)
let below (path : string) ~(above : string) : string list option =
  let anchor_p, steps_p = steps path and anchor_a, steps_a = steps above in
  let rec go p a = match p, a with
    | rest, [] -> if rest = [] then None else Some rest
    | x :: p, y :: a when same_step x y -> go p a
    | _ -> None in
  if same_anchor anchor_p anchor_a then go steps_p steps_a else None

(* The path with its links followed: the system's own answer for a path that exists; else as far as
   it exists, the rest as written. *)
let resolve (path : string) : string =
  match Unix.realpath path with
  | real -> real
  | exception Unix.Unix_error _ ->
    let anchor, pieces = steps path in
    let rec go kept rest =
      match (try Some (Unix.realpath (unsteps (anchor, List.rev kept))) with Unix.Unix_error _ -> None) with
      | Some real -> List.fold_left ( // ) real rest
      | None -> (match kept with last :: above -> go above (last :: rest) | [] -> unsteps (anchor, rest)) in
    go (List.rev pieces) []

(* On Windows a junction is a directory to lstat, and is known by where the system says the path
   leads: its last step leads into another folder, or to an entry of another name while the folder
   lists an entry that leads there too (the step written in another letter case, with a closing
   dot or by its short name is the entry itself).  A doubt is a link. *)
let leads_elsewhere (path : string) : bool =
  let step = name path in
  if step = ".." || step = "." || step = "" || anchor_length path = String.length path then false
  else
    match Unix.realpath path, Unix.realpath (parent path) with
    | exception Unix.Unix_error _ -> true
    | real, folder ->
      (not (same_path (parent real) folder))
      || (name real <> step
          && (match Sys.readdir folder with
              | exception Sys_error _ -> true
              | entries ->
                Array.exists
                  (fun entry -> entry <> name real && (try same_path (Unix.realpath (folder // entry)) real with Unix.Unix_error _ -> false))
                  entries))

(* A symbolic link, or (Windows) a junction. *)
let is_link (path : string) : bool =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_LNK; _ } -> true
  | _ -> Sys.win32 && leads_elsewhere (plain path)
  | exception Unix.Unix_error _ -> false

(* A folder that removing goes into: no link and no junction; on Windows one whose path leads
   exactly where it says. *)
let own_folder (path : string) : bool =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_DIR; _ } ->
    (not Sys.win32) || (try same_path (Unix.realpath path) (Unix.realpath (parent path) // name path) with Unix.Unix_error _ -> false)
  | _ | (exception Unix.Unix_error _) -> false

(* `.sysprog` of `X.sysprog`; nothing for a name that is only an extension. *)
let stage_extension (path : string) : string option =
  let base = name path in
  List.find_opt (fun ext -> String.length base > String.length ext && ends_with ext base) stage_extensions

let is_stage_folder (path : string) : bool = stage_extension path <> None && is_dir path

(* The paper's folder of a path below `<paper>/Resource/...` (by the names in the path). *)
let paper_folder (path : string) : string option =
  let anchor, pieces = steps path in
  let rec last_resource at found = function
    | [] -> found
    | piece :: rest -> last_resource (at + 1) (if same_step piece "Resource" then Some at else found) rest in
  Option.map (fun at -> unsteps (anchor, take at pieces)) (last_resource 0 None pieces)

(* No link or junction among `paths`, and each resolves below `home` (the paper's folder). *)
let containment_errors (paths : string list) (home : string option) : string list =
  let real_home = Option.map resolve home in
  List.filter_map
    (fun p ->
       if is_link p then Some (name p ^ ": is a link or junction; a point holds its own files")
       else
         match home, real_home with
         | Some home, Some real_home when below (resolve p) ~above:real_home = None ->
           Some (Printf.sprintf "%s: resolves outside the paper folder %s (%s)" (name p) (name home) (resolve p))
         | _ -> None)
    paths

(* ── the listing ───────────────────────────────────────────────────────────────────────────── *)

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
       if c = '(' || c = '[' || c = '{' then incr depth
       else if c = ')' || c = ']' || c = '}' then decr depth;
       if c = ',' && !depth = 0 then (out := String.sub body !start (i - !start) :: !out; start := i + 1))
    body;
  List.filter (fun f -> strip f <> "") (List.rev (String.sub body !start (String.length body - !start) :: !out))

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
    while !j < n && is_word field.[!j] do incr j done;
    let key = String.sub field i (!j - i) in
    let k = skip_space field !j in
    if k >= n || field.[k] <> ':' then None
    else begin
      let d = skip_space field (k + 1) in
      let e = ref d in
      while !e < n && is_digit field.[!e] do incr e done;
      let digits = String.sub field d (!e - d) in
      let rest = strip (String.sub field !e (n - !e)) in
      if digits = "" then None
      else if rest = "" then
        if String.length digits >= 2 then
          Some (key, (natural (String.sub digits 0 (String.length digits - 1)), String.sub digits (String.length digits - 1) 1))
        else None
      else if String.exists is_space rest then None
      else Some (key, (natural digits, rest))
    end
  end

(* The fields of the `machine { ... }` block that starts `machine_text`: key -> (value, unit), in
   the block's order.  [Not_a_machine] when the block is not a list of `key: <natural> <unit>`. *)
let machine_fields (machine_text : string) : (string * (string * string)) list =
  let first_line = match String.index_opt machine_text '\n' with Some j -> String.sub machine_text 0 j | None -> machine_text in
  match (if has_at machine_text 0 "machine" then braces first_line else None) with
  | None -> raise (Not_a_machine "no one-line `machine { ... }` block at the start")
  | Some body ->
    List.fold_left
      (fun found field ->
         match machine_field field with
         | Some (key, value) when not (List.mem_assoc key found) -> found @ [ (key, value) ]
         | _ -> raise (Not_a_machine (Printf.sprintf "machine field %s is not `key: <natural> <unit>`, or repeats" (quoted (strip field)))))
      [] (top_level_fields body)

(* What makes two machine inputs the same machine: the parsed fields and the remaining text without
   its blanks (so a reordered or re-spaced copy is the same machine); the bytes when it does not
   parse.  Two machines are the same exactly when this text is equal. *)
let machine_identity (machine : string) : string =
  match (if String.is_valid_utf_8 machine then Some (machine_fields machine) else None) with
  | Some fields ->
    let rest = match String.index_opt machine '\n' with Some j -> String.sub machine (j + 1) (String.length machine - j - 1) | None -> "" in
    let words = List.filter (( <> ) "") (String.split_on_char ' ' (String.map (fun c -> if is_space c then ' ' else c) rest)) in
    "fields\n"
    ^ String.concat "" (List.map (fun (k, (v, u)) -> Printf.sprintf "%s %s %s\n" k v u) (List.sort compare fields))
    ^ "rest\n"
    ^ String.concat "" (List.map (fun w -> w ^ "\n") words)
  | None | (exception Not_a_machine _) -> "bytes\n" ^ machine

(* Where the first line `<blanks>WORD` of `block` starts, with what follows the word. *)
let indented_word (block : string) (word : string) (from : int) : (int * int) option =
  let n = String.length block in
  let rec line start =
    if start >= n then None
    else begin
      let i = ref start in
      while !i < n && (block.[!i] = ' ' || block.[!i] = '\t') do incr i done;
      if !i > start && has_at block !i word then Some (start, !i + String.length word)
      else match find_from block start '\n' with Some j -> line (j + 1) | None -> None
    end in
  line from

(* (name, value text) of each field of the `resource { ... }` line of a spec block, in order;
   nothing without a closed one. *)
let spec_fields (block : string) : (string * string) list option =
  let rec resource from =
    match indented_word block "resource" from with
    | None -> None
    | Some (start, after) ->
      let open_at = skip_space block after in
      if open_at < String.length block && block.[open_at] = '{' then Some start
      else (match find_from block start '\n' with Some j -> resource (j + 1) | None -> None) in
  match resource 0 with
  | None -> None
  | Some start ->
    Option.map
      (List.map (fun f ->
           match String.index_opt f ':' with
           | Some at -> (strip (String.sub f 0 at), strip (String.sub f (at + 1) (String.length f - at - 1)))
           | None -> (strip f, "")))
      (Option.map top_level_fields (braces (String.sub block start (String.length block - start))))

(* `<digits> <blanks> <word>` *)
let is_literal (value : string) : bool =
  let n = String.length value in
  let d = ref 0 in
  while !d < n && is_digit value.[!d] do incr d done;
  let w = skip_space value !d in
  !d > 0 && w > !d && w < n && not (String.exists is_space (String.sub value w (n - w)))

(* `<digits> .. <digits> ns` *)
let is_window (value : string) : bool =
  let n = String.length value in
  let digits i = let j = ref i in while !j < n && is_digit value.[!j] do incr j done; !j in
  let a = digits 0 in
  let dots = skip_space value a in
  let b_from = skip_space value (dots + 2) in
  let b = digits b_from in
  let unit_at = skip_space value b in
  a > 0 && has_at value dots ".." && b > b_from && unit_at > b && has_at value unit_at "ns" && unit_at + 2 = n

(* A spec is the full generated block: exactly the fields `wanted`, each a literal (`wanted`
   absent: any closed resource block, for a maintenance contract). *)
let spec_shape_errors (spec : string) (block : string) (wanted : string list option) : string list =
  match spec_fields block, wanted with
  | None, _ -> [ Printf.sprintf "spec %s has no closed `resource { ... }` block" spec ]
  | Some _, None -> []
  | Some fields, Some wanted ->
    let names = List.map fst fields in
    let count f = List.length (List.filter (( = ) f) names) in
    let shape =
      if List.sort compare names <> List.sort compare wanted then
        [ Printf.sprintf "spec %s is not the generated block: lacks %s, has besides %s" spec
            (quoted_list (List.filter (fun f -> not (List.mem f names)) wanted))
            (quoted_list (sorted_unique (List.filter (fun f -> (not (List.mem f wanted)) || count f > 1) names))) ]
      else [] in
    shape
    @ List.filter_map
        (fun (field, value) ->
           if List.mem field wanted && not (if field = "service_window" then is_window value else is_literal value) then
             Some (Printf.sprintf "spec %s: %s is %s, not a literal" spec field (quoted value))
           else None)
        fields

(* A name as a `call` or a `round_body` gives it: up to a blank or one of ( [ : , *)
let name_at (text : string) (from : int) : (string * int) option =
  let n = String.length text in
  let j = ref from in
  while !j < n && not (is_space text.[!j] || text.[!j] = '(' || text.[!j] = '[' || text.[!j] = ':' || text.[!j] = ',') do incr j done;
  if !j > from then Some (String.sub text from (!j - from), !j) else None

(* The gadgets the block names in `call g(...)` and in the VM's inverse form `call uncompute
   g(...)`; a `call` that a word character, a quote or a dot precedes is none. *)
let call_names (block : string) : string list =
  let n = String.length block in
  let rec scan i found =
    if i + 4 > n then List.rev found
    else if has_at block i "call" && not (i > 0 && (is_word block.[i - 1] || block.[i - 1] = '\'' || block.[i - 1] = '.')) then begin
      let j = skip_space block (i + 4) in
      let callee =
        if j = i + 4 then None
        else
          let inverse =
            if has_at block j "uncompute" then
              let k = skip_space block (j + 9) in
              if k > j + 9 then name_at block k else None
            else None in
          (match inverse with Some _ -> inverse | None -> name_at block j) in
      match callee with Some (g, after) -> scan after (g :: found) | None -> scan (i + 1) found
    end
    else scan (i + 1) found in
  scan 0 []

(* The round call a maintenance contract is measured on: its lines `<blanks>round_body NAME`. *)
let round_bodies (block : string) : string list =
  let rec scan from found =
    match indented_word block "round_body" from with
    | None -> List.rev found
    | Some (start, after) ->
      let at = skip_space block after in
      let next = match find_from block start '\n' with Some j -> j + 1 | None -> String.length block in
      (match (if at > after then name_at block at else None) with
       | Some (g, _) -> scan next (g :: found)
       | None -> scan next found) in
  scan 0 []

type listing = {
  gadgets : string list;        (* in the listing's order *)
  with_spec : string list;      (* sorted *)
  without_spec : string list;   (* sorted *)
  called : string list;         (* sorted: the gadgets a chain of `call` statements reaches *)
}

(* Errors of a listing as a point's listing, and its facts.  `n_machine`: how many leading blocks
   are the machine member.  Everything is computed from the text. *)
let listing_facts (text : string) (n_machine : int) : string list * listing =
  let blocks = Program_source.blocks text in
  let kinds = List.map Program_source.head_kind blocks in
  let gadgets = List.filter_map (function Program_source.Gadget g -> Some g | _ -> None) kinds in
  let programs = "program" :: List.filter_map (function Program_source.Program (Some p) -> Some p | _ -> None) kinds in
  let specs = ref [] in           (* name -> block, in the order of first appearance; the last block of a name *)
  let calls = Hashtbl.create 64 in  (* a gadget -> the names its blocks call *)
  let program_calls = ref [] in
  let more table key names = Hashtbl.replace table key (names @ (try Hashtbl.find table key with Not_found -> [])) in
  List.iteri
    (fun at (block, kind) ->
       match kind with
       | Program_source.Spec spec when at >= n_machine ->
         specs := (if List.mem_assoc spec !specs then List.map (fun (k, b) -> if k = spec then (k, block) else (k, b)) !specs
                   else !specs @ [ (spec, block) ]);
         if String.starts_with ~prefix:"maintenance" spec then program_calls := round_bodies block @ !program_calls
       | Program_source.Gadget g | Program_source.Exit g -> more calls g (call_names block)
       | Program_source.Program _ -> program_calls := call_names block @ !program_calls
       | _ -> ())
    (List.combine blocks kinds);
  let specs = !specs in
  (* reached from the program: `via` gives the caller a name was first reached from (nothing: the program) *)
  let called = Hashtbl.create 64 and via = Hashtbl.create 64 in
  let todo = ref [ None ] in
  while !todo <> [] do
    let caller = List.hd !todo in
    todo := List.tl !todo;
    let callees = match caller with None -> !program_calls | Some g -> (try Hashtbl.find calls g with Not_found -> []) in
    List.iter
      (fun callee ->
         if not (Hashtbl.mem called callee) then begin
           Hashtbl.replace called callee ();
           Hashtbl.replace via callee caller;
           todo := Some callee :: !todo
         end)
      (sorted_unique callees)
  done;
  let rec chain g =
    match Hashtbl.find_opt via g with
    | Some (Some caller) -> g ^ " <- " ^ chain caller
    | Some None -> g ^ " <- <program>"
    | None -> g in
  let is_called g = Hashtbl.mem called g and has_spec g = List.mem_assoc g specs in
  let errors =
    List.map
      (fun callee -> Printf.sprintf "call of %s, which is no gadget of the listing (%s)" callee (chain callee))
      (List.filter (fun g -> not (List.mem g gadgets)) (sorted_unique (Hashtbl.fold (fun g () l -> g :: l) called [])))
    @ List.filter_map
        (fun g ->
           if has_spec g && not (is_called g) then
             Some (Printf.sprintf "spec %s: no `call` statement reaches the gadget, so no VM run can check the contract" g)
           else None)
        gadgets
    @ (if List.exists has_spec programs then [] else [ "the program has no spec" ])
    @ List.concat_map
        (fun (spec, block) ->
           if List.mem spec gadgets then spec_shape_errors spec block (Some gadget_spec)
           else if List.mem spec programs then spec_shape_errors spec block (Some program_spec)
           else if String.starts_with ~prefix:"maintenance" spec then spec_shape_errors spec block None
           else [ Printf.sprintf "spec %s names no gadget, no program and no maintenance contract" spec ])
        specs in
  ( errors,
    { gadgets;
      with_spec = List.sort compare (List.filter has_spec gadgets);
      without_spec = List.sort compare (List.filter (fun g -> not (has_spec g)) gadgets);
      called = List.sort compare (List.filter is_called gadgets) } )

type stage = {
  listing_md5 : string option;   (* of the joined text; nothing for an unreadable folder *)
  machine : string option;       (* the bytes of the machine member, in the machine layout *)
  listing : listing option;      (* when the shared split rule accepts the text *)
}

let unreadable = function
  | Program_source.Bad_stage m | Sys_error m -> Some m
  | Unix.Unix_error (e, f, a) -> Some (Printf.sprintf "%s %s: %s" f a (Unix.error_message e))
  | _ -> None

(* Errors of a stage folder as a point's listing, and its facts.  The folder is read through the
   shared reader (Artifact_io, Program_source). *)
let stage_facts (stage : string) : string list * stage =
  let read_stage () =
    try Ok (Artifact_io.read_file stage, Program_source.members stage) with e when unreadable e <> None -> Error (Option.get (unreadable e)) in
  match read_stage () with
  | Error m -> ([ "unreadable stage folder: " ^ m ], { listing_md5 = None; machine = None; listing = None })
  | Ok (text, _) when not (String.is_valid_utf_8 text) ->
    ([ "unreadable stage folder: the listing is not UTF-8" ], { listing_md5 = None; machine = None; listing = None })
  | Ok (text, names) ->
    let stem = Program_source.stem_of stage and ext = Program_source.suffix_of stage in
    let facts = { listing_md5 = Some (md5 text); machine = None; listing = None } in
    let errors =
      (match List.filter (fun n -> is_link (stage // n)) (names @ [ "sources" ]) with
       | [] -> []
       | linked -> [ "members that are links: " ^ quoted_list (take 5 linked) ])
      @ (if String.contains text '#' then [ "the listing holds a `#`" ] else []) in
    if Program_source.folder_layout stage <> Some Program_source.Machine then
      (errors @ [ Printf.sprintf "not in the machine layout: `sources` does not start with %s%s" stem machine_suffix ], facts)
    else begin
      let facts = { facts with machine = Some (Program_source.read_member (stage // List.hd names)) } in
      match Program_source.plan ~ext ~layout:Program_source.Machine text stem with
      | exception Program_source.Bad_stage m -> (errors @ [ "the shared split rule refuses the text: " ^ m ], facts)
      | runs ->
        let planned = List.map fst runs in
        let members =
          if planned <> names then begin
            let rec differs = function
              | a :: l, b :: r -> if a <> b then a else differs (l, r)
              | _ -> "the end" in
            [ Printf.sprintf "`sources` is not the member list of the shared split rule (differs at %s)" (differs (names, planned)) ]
          end
          else
            match List.filter (fun (n, body) -> Program_source.read_member (stage // n) <> body) runs with
            | [] -> []
            | moved -> [ "members do not hold the blocks the shared split rule gives them: " ^ quoted_list (take 5 (List.map fst moved)) ] in
        let header = Option.value (List.assoc_opt (stem ^ ext) runs) ~default:"" in
        let absorbed =
          List.filter_map (fun b -> match Program_source.head_kind b with Program_source.Spec s -> Some s | _ -> None)
            (Program_source.blocks header) in
        let absorbed =
          if absorbed = [] then []
          else [ "specs stand in the header member, not beside their gadgets: " ^ quoted_list (take 5 absorbed) ] in
        let n_machine = match runs with (_, first) :: _ -> List.length (Program_source.blocks first) | [] -> 0 in
        let more, listing = listing_facts text n_machine in
        (errors @ members @ absorbed @ more, { facts with listing = Some listing })
    end

(* ── the JSON files ────────────────────────────────────────────────────────────────────────── *)

(* The errors of a check, in the order they are found. *)
type errors = string list ref

let add (errors : errors) (message : string) : unit = errors := message :: !errors
let add_all (errors : errors) (messages : string list) : unit = List.iter (add errors) messages
let found (errors : errors) : string list = List.rev !errors

let read_object (path : string) (errors : errors) : (string * json) list =
  match (let text = read path in if String.is_valid_utf_8 text then parse_json text else raise (Bad "not UTF-8")) with
  | Obj fields -> fields
  | _ -> add errors (name path ^ ": not a JSON object"); []
  | exception (Bad m | Sys_error m) -> add errors (Printf.sprintf "%s: not a JSON object (%s)" (name path) m); []

(* `/x`, `\x`, `C:...`: a path that is not from the repository root. *)
let rooted (path : string) : bool =
  let n = String.length path in
  (n >= 1 && (path.[0] = '/' || path.[0] = '\\'))
  || (n >= 2 && path.[1] = ':' && ((path.[0] >= 'a' && path.[0] <= 'z') || (path.[0] >= 'A' && path.[0] <= 'Z')))

(* The path a `*.ref.json` names (below `root`), after checking the recorded md5 of a file. *)
let referenced (folder : string) (ref_name : string) (root : string) (errors : errors) : string option =
  let reference = read_object (folder // ref_name) errors in
  match get reference "path" with
  | Some (Str rel)
    when rel <> "" && (not (rooted rel)) && (not (List.mem ".." (String.split_on_char '/' rel))) && not (String.contains rel '\\') ->
    let target = plain (root // rel) in
    if not (Sys.file_exists target) then (add errors (Printf.sprintf "%s: %s does not exist" ref_name rel); None)
    else begin
      (if is_file target then
         let actual = md5 (read target) in
         if get reference "md5" <> Some (Str actual) then
           add errors (Printf.sprintf "%s: md5 of %s is %s, recorded %s" ref_name rel actual (shown_bare (get reference "md5"))));
      Some target
    end
  | _ -> add errors (ref_name ^ ": \"path\" must be a /-separated path from the repository root"); None

let vm_verdict (vm : (string * json) list) : string =
  match get vm "status" with
  | Some (Str ("ERROR" | "INCONCLUSIVE" as status)) ->
    status ^ " " ^ shown_bare (get vm "code")
    (* a refusal met after a local work limit was raised (`work_limits_raised`) says so *)
    ^ (match status, get vm "work_limits_raised" with
       | "ERROR", Some (Arr (Obj first :: _)) -> " after " ^ shown_bare (get first "code")
       | _ -> "")
  | status -> shown_bare status

(* `C:\x`, `C:/x`, `/x`, `\x` *)
let local_path (value : string) : bool =
  let n = String.length value in
  (n >= 1 && (value.[0] = '/' || value.[0] = '\\'))
  || (n >= 3 && value.[1] = ':' && (value.[2] = '/' || value.[2] = '\\')
      && ((value.[0] >= 'a' && value.[0] <= 'z') || (value.[0] >= 'A' && value.[0] <= 'Z')))

(* Where the JSON value holds a string that is an absolute local path. *)
let rec absolute_strings (value : json) (where : string) : string list =
  match value with
  | Str s -> if local_path s then [ where ] else []
  | Obj fields -> List.concat_map (fun (k, v) -> absolute_strings v (if where = "" then k else where ^ "." ^ k)) (fields_of fields)
  | Arr items -> List.concat (List.mapi (fun i v -> absolute_strings v (Printf.sprintf "%s[%d]" where i)) items)
  | _ -> []

(* The VM's JSON text with every string that is an absolute local path replaced by the file's name
   (the top-level `"source"` by `source`, the stage folder's name).  Every other byte is kept. *)
let without_local_paths (raw : string) (source : string) : string =
  match parse_json raw with
  | exception Bad _ -> raw
  | Obj fields ->
    let top_source = get fields "source" in
    let done_source = ref false in
    let n = String.length raw in
    let out = Buffer.create n in
    (* a string of the text: from a quote to the next quote that no backslash precedes *)
    let rec close i =
      if i >= n then None
      else if raw.[i] = '"' then Some i
      else if raw.[i] = '\\' then (if i + 1 < n && raw.[i + 1] <> '\n' then close (i + 2) else None)
      else close (i + 1) in
    let i = ref 0 in
    while !i < n do
      (match (if raw.[!i] = '"' then close (!i + 1) else None) with
       | Some last ->
         let token = String.sub raw !i (last - !i + 1) in
         (match parse_json token with
          | Str value when local_path value ->
            if top_source = Some (Str value) && not !done_source then (done_source := true; Buffer.add_string out (json_string source))
            else begin
              let cut = ref (String.length value) in
              while !cut > 0 && (value.[!cut - 1] = '/' || value.[!cut - 1] = '\\') do decr cut done;
              let from = ref !cut in
              while !from > 0 && not (value.[!from - 1] = '/' || value.[!from - 1] = '\\') do decr from done;
              Buffer.add_string out (json_string (String.sub value !from (!cut - !from)))
            end
          | _ | (exception Bad _) -> Buffer.add_string out token);
         i := last + 1
       | None -> Buffer.add_char out raw.[!i]; incr i)
    done;
    Buffer.contents out
  | _ -> raw

(* The variables a verdict records under `provenance.environment.other` (the variables the VM
   reads that are no memory setting), as the VM writes them: `NAME=VALUE`, or `NAME=set` for a value
   that held a path. *)
let recorded_variables (vm : (string * json) list) : string list =
  match get vm "provenance" with
  | Some (Obj block) ->
    (match get (fields_of block) "environment" with
     | Some (Obj environment) ->
       (match get (fields_of environment) "other" with
        | Some (Arr items) -> List.filter_map (function Str s -> Some s | _ -> None) items
        | _ -> [])
     | _ -> [])
  | _ -> []

(* A recorded variable as name and value: the text up to the first `=`, and the rest. *)
let binding_of (recorded : string) : string * string =
  match String.index_opt recorded '=' with
  | Some at -> (String.sub recorded 0 at, String.sub recorded (at + 1) (String.length recorded - at - 1))
  | None -> (recorded, "")

(* Recorded as set to a path: the VM writes `set` for such a value, and no rerun can be given it. *)
let held_a_path (recorded : string) : bool = snd (binding_of recorded) = "set"

(* A verdict as two runs are compared: without the CPU time, without path strings (the top-level
   `source`, and every text keyed `path`), and with `provenance.environment` reduced to the
   variables a rerun is given: those of `other` that carry a value.  The memory settings change no
   verdict, and a variable recorded as `set` held a path. *)
let comparable (vm : (string * json) list) : (string * json) list =
  let given = strings (List.filter (fun v -> not (held_a_path v)) (recorded_variables vm)) in
  let vm = List.map (fun (k, v) -> match k, v with
      | "provenance", Obj block ->
        k, Obj (List.filter (fun (k', _) -> k' <> "environment") (fields_of block) @ [ "environment", Obj [ "other", given ] ])
      | _ -> k, v) vm in
  let rec without_paths = function
    | Obj fields ->
      Obj
        (List.filter_map
           (fun (k, v) -> match k, v with "path", Str _ -> None | _ -> Some (k, without_paths v))
           (fields_of fields))
    | Arr items -> Arr (List.map without_paths items)
    | value -> value in
  match without_paths (Obj (List.filter (fun (k, _) -> k <> "cpu_seconds" && k <> "source") vm)) with Obj fields -> fields | _ -> []

(* sha1 of each VM source file of the tree `root`, keyed by the provenance field that must equal it. *)
let tree_vm_sources (root : string) : (string * string) list * string list =
  List.fold_left
    (fun (hashes, errors) (key, rel) ->
       match read (root // rel) with
       | bytes -> (hashes @ [ (key, sha1 bytes) ], errors)
       | exception Sys_error _ ->
         (hashes, errors @ [ Printf.sprintf "%s is missing below %s: the VM that ran cannot be compared with the tree" rel root ]))
    ([], []) vm_sources

let provenance_errors ?(what = verdict_name) (vm : (string * json) list) (root : string) ~(machine_md5 : string option)
    ~(inputs_md5 : string option) ~(listing_md5 : string option) : string list =
  match get vm "provenance" with
  | Some (Obj block) ->
    let lacks key = Printf.sprintf "%s: provenance lacks \"%s\"" what key in
    let in_tree, missing = tree_vm_sources root in
    List.filter_map
      (fun (key, want) ->
         match get block key, want with
         | None, _ -> Some (lacks key)
         | Some got, Some want when got <> Str want ->
           Some (Printf.sprintf "%s: provenance.%s is %s; computed from the folder: %s" what key (shown_bare (Some got)) want)
         | _ -> None)
      [ "listing_md5", listing_md5; "machine_md5", machine_md5; "inputs_md5", inputs_md5 ]
    @ List.filter_map
        (fun (key, want) ->
           match get block key with
           | None -> Some (lacks key)
           | Some got when got <> want ->
             Some (Printf.sprintf "%s: provenance.%s is %s, a point needs %s" what key (json_line got) (json_line want))
           | _ -> None)
        provenance_values
    @ List.map (fun m -> what ^ ": " ^ m) missing
    @ List.filter_map
        (fun (key, rel) ->
           match get block key, List.assoc_opt key in_tree with
           | None, _ -> Some (lacks key)
           | Some got, Some tree when got <> Str tree ->
             Some (Printf.sprintf "%s: provenance.%s is %s; %s of the tree is %s: the verdict is not from the VM of this tree"
                     what key (shown_bare (Some got)) rel tree)
           | _ -> None)
        vm_sources
  | _ -> [ what ^ ": no \"provenance\" block: not the output of a VM run with --require-specs" ]

(* What a RESOURCE_VALIDATED verdict must say besides its provenance. *)
let validated_errors (vm : (string * json) list) (member : string option) (stage_name : string) : string list =
  let errors = ref [] in
  if get vm "full_resource_validation" <> Some (Bool true) then add errors (verdict_name ^ ": \"full_resource_validation\" is not true");
  if get vm "inferred_gadget_specs" <> Some (Arr []) then
    add errors
      (Printf.sprintf "%s: \"inferred_gadget_specs\" is %s, not []: the VM made up a contract" verdict_name
         (json_line_opt (get vm "inferred_gadget_specs")));
  let want =
    match member with
    | None -> None
    | Some bytes when not (String.is_valid_utf_8 bytes) -> add errors (stage_name ^ ": machine member: not UTF-8"); None
    | Some bytes -> (try Some (machine_fields bytes) with Not_a_machine m -> add errors (Printf.sprintf "%s: machine member: %s" stage_name m); None) in
  let pair (value, unit) = Printf.sprintf "(%s, %s)" value (quoted unit) in
  (match get vm "machine", want with
   | Some (Obj echo), Some want ->
     let echo = fields_of echo in
     List.iter
       (fun key ->
          let got = List.assoc_opt key echo and member_has = List.assoc_opt key want in
          let equal =
            match got, member_has with
            | Some (Obj field), Some (value, unit) ->
              (match get field "value" with Some (Num echoed) -> number_equal echoed value | _ -> false)
              && get field "unit" = Some (Str unit)
            | (None | Some Null), None -> true
            | _ -> false in
          if not equal then
            add errors
              (Printf.sprintf "%s: machine echo %s is %s, the machine member has %s" verdict_name key
                 (match got with
                  | Some (Obj field) -> Printf.sprintf "(%s, %s)" (shown_value (get field "value")) (shown_value (get field "unit"))
                  | other -> shown_bare other)
                 (match member_has with Some field -> pair field | None -> "None")))
       (sorted_unique (List.map fst echo @ List.map fst want))
   | Some (Obj _), None -> ()
   | _ -> add errors (verdict_name ^ ": no \"machine\" echo"));
  (match want with
   | None -> ()
   | Some want ->
     (* a validated figure cannot exceed the machine it was validated on *)
     let reserved = match get vm "service_reservations" with Some (Obj fields) -> fields | _ -> [] in
     List.iter
       (fun (figure, got, key) ->
          match Option.bind got whole, List.assoc_opt key want with
          | None, _ -> add errors (Printf.sprintf "%s: \"%s\" is %s, not a number" verdict_name figure (json_line_opt got))
          | Some (false, digits), Some (limit, _) when natural_compare digits limit > 0 ->
            add errors
              (Printf.sprintf "%s: \"%s\" is %s, above the machine member's %s %s: not a validated run on this machine"
                 verdict_name figure digits key limit)
          | _ -> ())
       (("peak_qubits_upper_bound", get vm "peak_qubits_upper_bound", "qubits")
        :: List.filter_map
             (fun k -> if List.mem_assoc k want then Some ("service_reservations." ^ k, get reserved k, k) else None)
             reservations));
  found errors

(* The gadgets whose contract check ran in the VM run: the keys of `contracts` (the VM prints one
   entry per checked gadget, with its instance count). *)
let checked_gadgets (vm : (string * json) list) (errors : errors) : string list option =
  match get vm "contracts" with
  | Some (Obj contracts) ->
    Some
      (List.filter_map
         (fun (g, entry) ->
            match entry with
            | Obj fields when Option.bind (get fields "instances") whole = Some (false, "0") -> None
            | Obj fields when (match Option.bind (get fields "instances") whole with Some (negative, _) -> negative | None -> false) -> None
            | _ -> Some g)
         (fields_of contracts))
  | _ -> add errors (verdict_name ^ ": no \"contracts\" object (the gadgets whose contract the VM checked)"); None

(* The checks that tie one point's parts together.  `stage` absent: a refused compile, or with
   `compact` a compact point (a verdict without its listing).  `facts`: the stage's, when the caller
   has read them. *)
let check_parts ?(compact = false) ?(folder = "point") ~(machine : string) ~(inputs : string) ~(stage : string option)
    ?(facts : (string list * stage) option) ~(report : (string * json) list) ~(vm : (string * json) list)
    ~(recorded : string option) ~(root : string) () : string list =
  let errors = ref [] in
  let same key want =
    if get report key <> Some (Str want) then
      add errors (Printf.sprintf "%s \"%s\" is %s; computed from the folder: %s" report_name key (shown_bare (get report key)) want) in
  let machine_md5 = md5 machine and inputs_md5 = md5 inputs in
  (* What every stored verdict must satisfy, with or without its listing. *)
  let verdict_errors ~listing_md5 ~member =
    (match absolute_strings (Obj vm) "" with
     | [] -> ()
     | hidden -> add errors (Printf.sprintf "%s: absolute local path stored at %s" verdict_name (quoted_list (take 4 hidden))));
    add_all errors (provenance_errors vm root ~machine_md5:(Some (md5 member)) ~inputs_md5:(Some inputs_md5) ~listing_md5);
    let actual = vm_verdict vm in
    if actual <> validated && get vm "status" <> Some (Str "ERROR") && get vm "status" <> Some (Str "INCONCLUSIVE") then
      add errors (Printf.sprintf "%s: status %s is neither %s nor a refusal" verdict_name actual validated);
    actual in
  let actual =
    match stage with
    | None when not compact ->
      if get report "status" <> Some (Str refused) || (match get report "message" with Some (Str _) -> false | _ -> true) then
        add errors (report_name ^ ": a point without a listing needs \"status\": \"REFUSED\" and a \"message\"");
      same "machine_md5" machine_md5;
      same "point_md5" inputs_md5;
      refused
    | None ->
      (* a compact point: the verdict is kept, the listing is not; the report's md5 names the listing *)
      if get report "status" = Some (Str refused) then add errors (report_name ^ ": status REFUSED beside a verdict");
      same "machine_md5" machine_md5;
      same "point_md5" inputs_md5;
      let listing_md5 =
        match get report "listing_md5" with
        | Some (Str digest) -> Some digest
        | _ -> add errors (report_name ^ ": a point without its listing needs the listing's \"listing_md5\""); None in
      let actual = verdict_errors ~listing_md5 ~member:machine in
      if actual = validated then add_all errors (validated_errors vm (Some machine) (name folder));
      actual
    | Some stage ->
      let stage_errors, facts = match facts with Some read -> read | None -> stage_facts stage in
      add_all errors (List.map (fun e -> name stage ^ ": " ^ e) stage_errors);
      if get report "status" = Some (Str refused) then add errors (report_name ^ ": status REFUSED beside a listing");
      (match facts.machine with
       | Some member when member <> machine ->
         add errors
           (Printf.sprintf "%s: the machine member differs from the machine input (md5 %s against %s)" (name stage) (md5 member) machine_md5)
       | _ -> ());
      same "machine_md5" machine_md5;
      same "point_md5" inputs_md5;
      Option.iter (same "listing_md5") facts.listing_md5;
      let actual = verdict_errors ~listing_md5:facts.listing_md5 ~member:(Option.value facts.machine ~default:machine) in
      (match facts.listing with
       | None -> ()
       | Some listing ->
         let names_of = function
           | Some (Arr items) -> Some (List.sort compare (List.map (fun j -> shown_bare (Some j)) items))
           | _ -> None in
         let without = listing.without_spec in
         if names_of (get report "unreached") <> Some without then
           add errors
             (Printf.sprintf "%s \"unreached\" is %s; the gadgets without a spec member are %s" report_name
                (shown_bare (get report "unreached")) (quoted_list without));
         (match checked_gadgets vm errors with
          | None -> ()
          | Some checked ->
            let checked = sorted_unique checked in
            List.iter
              (fun g ->
                 if not (List.mem g listing.with_spec) then
                   add errors
                     (if List.mem g listing.gadgets then
                        Printf.sprintf "gadget %s: the VM checked its contract and the folder has no spec member for it" g
                      else Printf.sprintf "%s: \"contracts\" names %s, which is no gadget" verdict_name g))
              checked;
            List.iter
              (fun g ->
                 if not (List.mem g listing.called) then
                   add errors (Printf.sprintf "%s: \"contracts\" names %s, which no `call` statement of the listing reaches" verdict_name g))
              checked;
            if actual = validated then begin
              (* a refusal stops early: its `contracts` is what ran before it *)
              List.iter
                (fun g ->
                   if not (List.mem g checked) then
                     add errors
                       (Printf.sprintf
                          "spec %s: the VM did not check this contract (not in \"contracts\"): a gadget has a spec member exactly when the VM checked it"
                          g))
                (sorted_unique listing.with_spec);
              if names_of (get vm "unreached_gadgets") <> Some without then
                add errors
                  (Printf.sprintf "%s \"unreached_gadgets\" is %s; the gadgets without a spec member are %s" verdict_name
                     (shown_bare (get vm "unreached_gadgets")) (quoted_list without))
            end));
      if actual = validated then add_all errors (validated_errors vm facts.machine (name stage));
      actual in
  (match recorded with
   | None -> if actual <> validated then add errors (Printf.sprintf "verdict %s: not %s, and no recorded verdict accepts it" actual validated)
   | Some recorded -> if actual <> recorded then add errors (Printf.sprintf "verdict %s, recorded %s" actual recorded));
  found errors

type parts = {
  machine_path : string;
  inputs_path : string;
  stage_path : string option;                  (* nothing: a refused compile *)
  stage_read : (string list * stage) option;   (* the stage's facts, when finding the parts read them *)
}

(* The parts of a point folder; nothing when the entries are wrong (the error is added).
   `stage_at`: read the paper point's listing from this folder instead of the referenced one (an
   install checks the new listing before it is swapped in). *)
let point_parts ?(stage_at : string option) (folder : string) (root : string) (paper : bool) (errors : errors) : parts option =
  let home = paper_folder folder in
  let refuse message = add errors message; None in
  match containment_errors [ folder ] home with
  | _ :: _ as linked -> add_all errors linked; None
  | [] ->
    let present = List.sort compare (Array.to_list (Sys.readdir folder)) in
    let found_parts =
      if paper then begin
        let expected = List.sort compare [ machine_ref; inputs_ref; listing_ref; report_name; verdict_name ] in
        let linked = if present = expected then containment_errors (List.map (fun n -> folder // n) present) home else [] in
        if present <> expected then
          refuse (Printf.sprintf "entries %s; a paper point holds exactly %s" (quoted_list present) (quoted_list expected))
        else if linked <> [] then (add_all errors linked; None)
        else begin
          let machine_path = referenced folder machine_ref root errors in
          let reference = read_object (folder // listing_ref) (ref []) in
          let stage = match stage_at with Some _ -> stage_at | None -> referenced folder listing_ref root errors in
          let stage = match stage with Some s when not (is_stage_folder s) -> refuse (listing_ref ^ ": not a stage folder") | s -> s in
          match (match stage with Some s -> containment_errors [ s ] home | None -> []) with
          | _ :: _ as linked -> add_all errors linked; None
          | [] ->
            let stage_read = Option.map stage_facts stage in
            (match stage_read with
             | Some (_, facts) ->
               let recorded = get reference "md5" in
               let agree = match facts.listing_md5, recorded with
                 | Some got, Some (Str r) -> got = r
                 | None, (None | Some Null) -> true
                 | _ -> false in
               if not agree then
                 add errors
                   (Printf.sprintf "%s: md5 of the joined listing is %s, recorded %s" listing_ref
                      (Option.value facts.listing_md5 ~default:"None") (shown_bare recorded))
             | None -> ());
            (match machine_path, stage with
             | Some machine_path, Some _ ->
               if not (is_file machine_path) then refuse (machine_ref ^ ": not a file") else Some (machine_path, stage, stage_read)
             | _ -> None)
        end
      end
      else begin
        match List.filter (fun n -> ends_with machine_suffix n && is_file (folder // n)) present with
        | [ machine ] ->
          let stem = String.sub machine 0 (String.length machine - String.length machine_suffix) in
          let stages = List.filter (fun n -> is_stage_folder (folder // n) && Program_source.stem_of n = stem) present in
          let compiled = match stages with [ s ] -> Some (List.sort compare [ machine; inputs_ref; report_name; verdict_name; s ]) | _ -> None in
          let compact = List.sort compare [ machine; inputs_ref; report_name; verdict_name ] in
          if Some present <> compiled && present <> compact && present <> List.sort compare [ machine; inputs_ref; report_name ] then
            refuse
              (Printf.sprintf
                 "entries %s; a point holds exactly %s%s, %s, %s, and (unless the compile was refused) %s and at most one stage folder %s.<ext>"
                 (quoted_list present) stem machine_suffix inputs_ref report_name verdict_name stem)
          else begin
            match containment_errors (List.map (fun n -> folder // n) present) home with
            | _ :: _ as linked -> add_all errors linked; None
            | [] -> Some (folder // machine, (if Some present = compiled then Some (folder // List.hd stages) else None), None)
          end
        | _ -> refuse (Printf.sprintf "entries %s; a point holds exactly one NAME%s" (quoted_list present) machine_suffix)
      end in
    match found_parts with
    | None -> None
    | Some (machine_path, stage_path, stage_read) ->
      (match referenced folder inputs_ref root errors with
       | Some inputs_path when is_file inputs_path -> Some { machine_path; inputs_path; stage_path; stage_read }
       | _ -> refuse "the execution inputs must be a file")

(* Every defect of the point folder `folder` (none: complete and consistent; levels 1 and 2). *)
let check_point ?(recorded : string option) ?(paper = false) ?(stage_at : string option) ~(root : string) (folder : string) : string list =
  if not (is_dir folder) then [ folder ^ ": no such folder" ]
  else begin
    let errors = ref [] in
    match point_parts ?stage_at folder root paper errors with
    | None -> found errors
    | Some parts ->
      let report = read_object (folder // report_name) errors in
      let compact = parts.stage_path = None && is_file (folder // verdict_name) in
      let vm = if parts.stage_path = None && not compact then [] else read_object (folder // verdict_name) errors in
      found errors
      @ check_parts ~compact ~folder:(name folder) ~machine:(read parts.machine_path) ~inputs:(read parts.inputs_path)
          ~stage:parts.stage_path ?facts:parts.stage_read ~report ~vm ~recorded ~root ()
  end

(* The machine input of a point folder, or nothing when it cannot be found. *)
let point_machine ?(paper = false) (folder : string) (root : string) : string option =
  try
    if paper then (match get (read_object (folder // machine_ref) (ref [])) "path" with Some (Str rel) -> Some (read (root // rel)) | _ -> None)
    else
      match List.filter (fun n -> ends_with machine_suffix n && is_file (folder // n)) (Array.to_list (Sys.readdir folder)) with
      | [ machine ] -> Some (read (folder // machine))
      | _ -> None
  with Sys_error _ -> None

(* A sensitivity point stands under `<paper>/Resource/Sensitivity/`, beside an installed paper
   point (`<paper>/Resource/Reports/PaperPoint`), and its machine differs from the paper point's
   and from every other point's: a point that changes nothing is no sensitivity point. *)
let neighbour_errors ?(machine : string option) (folder : string) (root : string) : string list =
  let sensitivity = parent folder in
  if name sensitivity <> "Sensitivity" || name (parent sensitivity) <> "Resource" then
    [ folder ^ ": a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>" ]
  else begin
    let reports = parent sensitivity // "Reports" in
    let paper_point = reports // "PaperPoint" in
    if not (is_dir paper_point) then
      [ Printf.sprintf "no paper point (PaperPoint under %s): sensitivity points are variations of an installed paper point" reports ]
    else
      match (match machine with Some _ -> machine | None -> point_machine folder root) with
      | None -> []
      | Some machine ->
        let mine = machine_identity machine in
        let equals other = match other with Some bytes -> machine_identity bytes = mine | None -> false in
        (if equals (point_machine ~paper:true paper_point root) then [ "the machine equals the paper point's: the point changes nothing" ] else [])
        @ List.filter_map
            (fun sibling ->
               if is_dir (sensitivity // sibling) && sibling <> name folder && not (String.starts_with ~prefix:"." sibling)
                  && equals (point_machine (sensitivity // sibling) root)
               then Some ("the machine equals the machine of the point " ^ sibling)
               else None)
            (if is_dir sensitivity then List.sort compare (Array.to_list (Sys.readdir sensitivity)) else [])
  end

(* The recorded verdict of each point: the rows of the first Markdown table of `readme` whose
   header has the columns `point` and `verdict` (backquotes around a cell are dropped). *)
let index_verdicts (readme : string) : (string * string) list =
  if not (is_file readme) then []
  else begin
    let cells line = List.map (fun c -> strip (strip_chars '`' (strip c))) (String.split_on_char '|' (strip_chars '|' (strip line))) in
    let is_row line = let line = strip line in line <> "" && line.[0] = '|' in
    let place column head = let rec go i = function [] -> None | c :: rest -> if c = column then Some i else go (i + 1) rest in go 0 head in
    let rec table = function
      | [] -> []
      | line :: rest ->
        let head = if is_row line then List.map String.lowercase_ascii (cells line) else [] in
        (match place "point" head, place "verdict" head with
         | Some point, Some verdict ->
           let rec rows found = function
             | row :: more when is_row row ->
               let row = cells row in
               if List.length row = List.length head && not (String.for_all (fun c -> c = '-' || c = ':' || c = ' ') (List.hd row)) then begin
                 (* a point named twice keeps its place and has its last verdict *)
                 let name = List.nth row point and stated = List.nth row verdict in
                 rows
                   (if List.mem_assoc name found then List.map (fun (p, v) -> if p = name then (p, stated) else (p, v)) found
                    else found @ [ (name, stated) ])
                   more
               end
               else rows found more
             | _ -> found in
           rows [] rest
         | _ -> table rest) in
    table (String.split_on_char '\n' (read readme))
  end

(* ── running the VM again ──────────────────────────────────────────────────────────────────── *)

(* The caller's environment without the variables the VM reads (mode switches, limits, traces),
   and with `given`, the variables a stored verdict records (`replayed_variables`). *)
let vm_environment ?(given : string list = []) () : string array =
  Array.of_list
    (List.filter
       (fun binding ->
          let variable = String.uppercase_ascii binding in
          not (String.starts_with ~prefix:"FORMALRV_" variable || String.starts_with ~prefix:"V44_" variable))
       (Array.to_list (Unix.environment ()))
     @ given)

(* The variables of a stored verdict that a rerun gives the VM, and those it cannot give (recorded
   as `set`: the value held a path); or why the record is refused.  A name is a variable of the VM
   by its form (`FORMALRV_VM_` or `V44_`, then capitals, digits and `_`), so that nothing else of
   the run's environment is set from a stored file; the VM names the ones it reads in the verdict
   it prints, which is compared.  A value is a plain word.  A test hook of the VM
   (`FORMALRV_VM_TEST_`) makes no verdict to keep. *)
let replayed_variables (stored : (string * json) list) : (string list * string list, string) result =
  let plain c = match c with 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' | '.' | ',' | ':' | '+' | '-' -> true | _ -> false in
  let capital c = match c with 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false in
  let rec split given kept = function
    | [] -> Ok (List.rev given, List.rev kept)
    | recorded :: rest ->
      let variable, value = binding_of recorded in
      if not ((String.starts_with ~prefix:"FORMALRV_VM_" variable || String.starts_with ~prefix:"V44_" variable)
              && String.for_all capital variable) then
        Error (Printf.sprintf "%s records the variable %s, which is not a variable of the VM: nothing is run" verdict_name variable)
      else if String.starts_with ~prefix:"FORMALRV_VM_TEST_" variable then
        Error (Printf.sprintf "%s was made under the test hook %s: nothing is run" verdict_name variable)
      else if not (String.contains recorded '=') || not (String.for_all plain value) then
        Error (Printf.sprintf "%s records %s with a value that is not a plain word: nothing is run" verdict_name variable)
      else if value = "set" then split given (variable :: kept) rest
      else if List.exists (fun g -> fst (binding_of g) = variable) given then
        Error (Printf.sprintf "%s records the variable %s twice: nothing is run" verdict_name variable)
      else split (recorded :: given) kept rest in
  split [] [] (recorded_variables stored)

let fresh_folder (prefix : string) : string =
  let rec pick k =
    let path = Filename.get_temp_dir_name () // Printf.sprintf "%s%d_%d" prefix (Unix.getpid ()) k in
    match Unix.mkdir path 0o700 with () -> path | exception Unix.Unix_error (Unix.EEXIST, _, _) -> pick (k + 1) in
  pick 0

(* Remove a folder, read-only files included.  Only a folder of its own is gone into; a link or a
   junction is removed itself, never what it leads to. *)
let rec remove_entry (path : string) : unit =
  let writable operation =
    try operation path
    with Unix.Unix_error _ ->
      (try Unix.chmod path 0o700 with Unix.Unix_error _ -> ());
      Artifact_io.retry (fun () -> operation path) in
  if own_folder path then begin
    Array.iter (fun n -> remove_entry (path // n)) (Sys.readdir path);
    writable Unix.rmdir
  end
  else if is_dir path then (try Unix.rmdir path with Unix.Unix_error _ -> Unix.unlink path)
  else writable Unix.unlink

(* Remove a folder; the error text when something of it remains. *)
let remove_folder (path : string) : string option =
  if not (Sys.file_exists path || is_link path) then None
  else if is_link path then Some (path ^ ": is a link or junction; it is not removed")
  else if not (is_dir path) then Some (path ^ ": not a folder")
  else
    match remove_entry path with
    | () -> None
    | exception e -> (match unreadable e with Some m -> Some (path ^ ": " ^ m) | None -> raise e)

let move (src : string) (dst : string) : unit = Artifact_io.retry (fun () -> Unix.rename src dst)

(* The one place an install or a recovery removes a folder, and the one place it moves one (a test
   replaces them to make a removal or a move fail). *)
let remove_gate : (string -> string option) ref = ref remove_folder
let rename_gate : (string -> string -> unit) ref = ref move
let remove_tree (path : string) : string option = !remove_gate path
let rename (src : string) (dst : string) : unit = !rename_gate src dst

type vm_run = { answer : (string * json) list option; exit_code : int; printed : string }

(* Run the VM on a listing given by its name in `cwd`: default mode, the printed contracts required,
   with the variables `given` and none other of the VM's.
   An executable that cannot be started has answered nothing (exit status 126, the system's words). *)
let ask_vm ?(given : string list = []) (exe : string) ~(cwd : string) (listing : string) ~(machine : string) ~(inputs : string) (vm_args : string list) : vm_run =
  let exe = resolve exe in
  let scratch = fresh_folder "point_folder_run_" in
  Fun.protect
    ~finally:(fun () -> ignore (remove_folder scratch))
    (fun () ->
       let out_path = scratch // "stdout" and err_path = scratch // "stderr" in
       let create path = Unix.openfile path [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
       let nothing = Unix.openfile Filename.null [ Unix.O_RDONLY ] 0 in
       let out = create out_path and err = create err_path in
       let here = Sys.getcwd () in
       let started =
         Fun.protect
           ~finally:(fun () -> Unix.chdir here; List.iter Unix.close [ nothing; out; err ])
           (fun () ->
              try
                Unix.chdir cwd;
                Ok
                  (Unix.create_process_env exe
                     (Array.of_list ([ exe; listing; "--json"; "--require-specs"; "--machine"; machine; "--inputs"; inputs ] @ vm_args))
                     (vm_environment ~given ()) nothing out err)
              with Unix.Unix_error (e, f, a) -> Error (Printf.sprintf "%s %s: %s" f a (Unix.error_message e))) in
       match started with
       | Error message -> { answer = None; exit_code = 126; printed = message }
       | Ok pid ->
         let exit_code = match snd (Unix.waitpid [] pid) with Unix.WEXITED n -> n | Unix.WSIGNALED s | Unix.WSTOPPED s -> -s in
         let printed = read out_path in
         let answer =
           match (if String.is_valid_utf_8 printed then parse_json printed else Null) with
           | Obj fields -> Some fields
           | _ | (exception Bad _) -> None in
         { answer; exit_code; printed = printed ^ read err_path })

(* Is `exe` a VM, and the VM of this tree?  It is given a listing it has never seen (a random number
   in the machine block) and must report that listing's md5, default mode, and the tree's source
   hashes.  A program that prints a stored verdict cannot answer. *)
let challenge (exe : string) (root : string) : string list =
  let folder = fresh_folder "point_folder_challenge_" in
  Fun.protect
    ~finally:(fun () -> ignore (remove_folder folder))
    (fun () ->
       let state = Random.State.make_self_init () in
       let number = 1_000_000_000 + Random.State.int state 1_000_000_000 in
       let machine = Printf.sprintf "machine { qubits: %d total }\n" number in
       let text = machine ^ "program:\n  skip\n" in
       write (folder // "c.sysprog") text;
       write (folder // "c.machine") machine;
       write (folder // "c.inputs") "";
       let run = ask_vm exe ~cwd:folder "c.sysprog" ~machine:(folder // "c.machine") ~inputs:(folder // "c.inputs") [] in
       match run.answer with
       | None -> [ Printf.sprintf "the executable printed no JSON object for a fresh listing (exit %d): not the VM" run.exit_code ]
       | Some answer ->
         provenance_errors ~what:"answer of the executable to a fresh listing" answer root ~machine_md5:(Some (md5 machine))
           ~inputs_md5:(Some (md5 "")) ~listing_md5:(Some (md5 text)))

(* A program the system runs itself, by the first bytes of the file (PE, ELF, Mach-O): a script is
   none, under any name. *)
let is_program (path : string) : bool =
  match read path with
  | bytes ->
    List.exists (fun magic -> String.length bytes >= String.length magic && String.sub bytes 0 (String.length magic) = magic)
      [ "MZ"; "\x7fELF"; "\xfe\xed\xfa\xce"; "\xfe\xed\xfa\xcf"; "\xce\xfa\xed\xfe"; "\xcf\xfa\xed\xfe"; "\xca\xfe\xba\xbe" ]
  | exception Sys_error _ -> false

(* Run the VM on the point and compare its JSON with the stored verdict (level 3): the errors, and
   what was run. *)
let rerun ?(paper = false) ?(vm_args : string list = []) ~(root : string) (folder : string) (vm_exe : string) : string list * (string * json) list =
  let errors = ref [] in
  match point_parts folder root paper errors with
  | Some { machine_path; inputs_path; stage_path = Some stage; _ } ->
    if not (is_file vm_exe) then ([ vm_exe ^ ": no such VM executable" ], [])
    else if List.mem (String.lowercase_ascii (Filename.extension vm_exe)) scripts || not (is_program vm_exe) then
      ([ Printf.sprintf "%s: a script is not the VM; give the binary built from %s" vm_exe (List.assoc "vm_source_sha1" vm_sources) ], [])
    else begin
      let stored_verdict = read_object (folder // verdict_name) errors in
      let refused, (given, not_given) = match replayed_variables stored_verdict with
        | Ok lists -> (false, lists)
        | Error why -> add errors why; (true, ([], [])) in
      let info =
        [ "vm_binary_sha1", Str (sha1 (read vm_exe))
        ; "vm_arguments", strings ([ name stage; "--json"; "--require-specs"; "--machine"; name machine_path; "--inputs"; name inputs_path ] @ vm_args)
        ; "vm_variables", strings given
        ; "vm_variables_not_given", strings not_given ] in
      if not refused then add_all errors (challenge vm_exe root);
      if !errors <> [] then (found errors, info)
      else begin
        let stage = resolve stage in
        let run = ask_vm ~given vm_exe ~cwd:(parent stage) (name stage) ~machine:(resolve machine_path) ~inputs:(resolve inputs_path) vm_args in
        let info = info @ [ "vm_exit", Num (string_of_int run.exit_code) ] in
        match run.answer with
        | None ->
          let shown = if String.length run.printed > 300 then String.sub run.printed 0 300 else run.printed in
          ([ Printf.sprintf "the VM printed no JSON object (exit %d): %s" run.exit_code shown ], info)
        | Some fresh ->
          let stored = comparable stored_verdict and fresh = comparable fresh in
          (* a field that one verdict lacks and the other holds as null is no named difference, and
             still the two are not equal *)
          let differ k = match get stored k, get fresh k with
            | Some a, Some b -> not (json_equal a b)
            | (None | Some Null), (None | Some Null) -> false
            | _ -> true in
          (match json_equal (Obj stored) (Obj fresh), List.filter differ (sorted_unique (List.map fst stored @ List.map fst fresh)) with
           | true, _ -> ()
           | false, keys ->
             let short j = let t = json_line_opt j in if String.length t > 80 then String.sub t 0 80 else t in
             add errors
               (Printf.sprintf "%s is not what the VM prints now (%d fields differ: %s)" verdict_name (List.length keys)
                  (String.concat "; "
                     (List.map (fun k -> Printf.sprintf "%s: stored %s, fresh %s" k (short (get stored k)) (short (get fresh k))) (take 4 keys)))));
          (found errors, info)
      end
    end
  | _ -> (found errors @ [ "nothing to run: the point has no listing" ], [])

(* ── installing ────────────────────────────────────────────────────────────────────────────── *)

(* An install that must not happen; nothing was changed. *)
exception Refused of string

(* What a command printed and its exit status. *)
type outcome = { code : int; out : string; err : string }

(* The failures an install or a recovery reports and survives. *)
let failure : exn -> string option = function
  | Refused m -> Some m
  | e -> unreadable e

let reference (path : string) (root : string) (digest : string) : string =
  match below (resolve path) ~above:(resolve root) with
  | Some pieces -> json_lines 0 (Obj [ "path", Str (String.concat "/" pieces); "md5", Str digest ]) ^ "\n"
  | None -> raise (Refused (Printf.sprintf "%s: not below the repository root %s" path root))

let stage_names = String.concat "|" stage_extensions

(* Write `text` as the stage folder `stage` in the machine layout (the shared writer, so the split
   rule and the join check are the shared ones). *)
let write_stage (stage : string) (text : string) : unit = Artifact_io.write_file ~layout:Program_source.Machine stage text

let listing_text (listing : string) : string =
  if stage_extension listing = None then raise (Refused (Printf.sprintf "%s: a listing is a program stage NAME%s" listing stage_names));
  let text = Artifact_io.read_file listing in
  if not (String.is_valid_utf_8 text) then raise (Refused (listing ^ ": the listing is not UTF-8"));
  text

let beside (target : string) (tag : string) : string = parent target // Printf.sprintf ".%s.%s" (name target) tag

(* Create the folder `path`; the topmost folder this creates is returned, so that a failed install
   removes even the parents it made. *)
let make_folder (path : string) : string =
  let rec top p = if Sys.file_exists (parent p) || parent p = p then p else top (parent p) in
  let rec make p = if not (Sys.file_exists p) then (make (parent p); Unix.mkdir p 0o755) in
  let made = top path in
  if Sys.file_exists path then raise (Refused (path ^ ": exists")) else make path;
  made

let stated_verdict (vm_file : string option) : string =
  match vm_file with None -> refused | Some path -> vm_verdict (read_object path (ref []))

let vm_text (vm_json : string) (source : string) : string =
  let raw = read vm_json in
  if not (String.is_valid_utf_8 raw) then raise (Refused (vm_json ^ ": not UTF-8"));
  without_local_paths raw source

(* An interrupted `install` of a sensitivity point: it makes one move, so its staging folder was
   never installed and is removed. *)
let recover_point (out : string) : string list =
  let staged = beside out "installing" in
  if not (Sys.file_exists staged) then []
  else
    match remove_tree staged with
    | Some failed -> raise (Refused ("leftover of an interrupted install could not be removed: " ^ failed))
    | None -> [ Printf.sprintf "removed %s (an interrupted install; nothing had been installed)" (name staged) ]

(* Finish or undo an interrupted `install-paper`, from the dot-folders it left (installing above).
   The actions taken, for the caller to print; [Refused] when the state is not one an interrupted
   run leaves. *)
let recover_paper (out : string) (stage : string) (root : string) : string list =
  let new_home = beside stage "installing" and new_point = beside out "installing" in
  let old_stage = beside stage "replaced" and old_point = beside out "replaced" in
  if not (List.exists Sys.file_exists [ new_home; new_point; old_stage; old_point ]) then []
  else begin
    let actions = ref [] in
    let remove path why =
      if Sys.file_exists path then begin
        (match remove_tree path with
         | Some failed ->
           raise (Refused (Printf.sprintf "recovery stopped, %s could not be removed: %s; done so far: %s" why failed (quoted_list (List.rev !actions))))
         | None -> ());
        actions := Printf.sprintf "removed %s (%s)" (name path) why :: !actions
      end in
    let back old target =
      rename old target;
      actions := Printf.sprintf "moved %s back to %s" (name old) (name target) :: !actions in
    let marker_file = new_home // marker in
    if not (is_file marker_file) then begin
      if Sys.file_exists old_stage || Sys.file_exists old_point then
        raise
          (Refused
             (Printf.sprintf "%s exists without the marker %s: not a state an interrupted install leaves; inspect it"
                (if Sys.file_exists old_stage then old_stage else old_point) marker_file));
      remove new_home "staged listing; the swap had not begun";
      remove new_point "staged point folder; the swap had not begun"
    end
    else begin
      let plan = read_object marker_file (ref []) in
      let had key = truthy (get plan key) in
      let waiting = Sys.file_exists (new_home // name stage) in
      if (not waiting) && (not (Sys.file_exists new_point)) && is_dir stage && is_dir out then begin
        (match check_point ~recorded:(stated_verdict (Some (out // verdict_name))) ~paper:true ~root out with
         | first :: _ ->
           raise
             (Refused
                (Printf.sprintf
                   "both new folders are in place but the point does not pass its check (%s); the replaced folders are %s and %s; nothing was changed"
                   first (name old_stage) (name old_point)))
         | [] -> ());
        actions := [ "the swap was complete and the installed point passes its check: completing the install" ];
        remove old_stage "the replaced listing";
        remove old_point "the replaced point folder";
        remove new_home "empty staging folder"
      end
      else begin
        actions := [ "the swap was interrupted: rolling back to the folders that were installed before" ];
        if had "had_old_point" then begin
          if Sys.file_exists old_point then (remove out "the new point folder"; back old_point out)
        end
        else if Sys.file_exists out && not (Sys.file_exists new_point) then remove out "the new point folder; there was none before";
        if had "had_old_stage" then begin
          if Sys.file_exists old_stage then (remove stage "the new listing"; back old_stage stage)
        end
        else if Sys.file_exists stage && not waiting then remove stage "the new listing; there was none before";
        remove new_point "staged point folder";
        remove new_home "staged listing"
      end
    end;
    List.rev !actions
  end

let evidence_stored = "consistency of the stored files (levels 1 and 2); run `verify --rerun VM_EXE` for the VM itself"

let finish ?(leftovers : string list = []) (out : string) (verdict : string) (recovered : string list) : outcome =
  let is_validated = verdict = validated in
  let status = (if is_validated then "INSTALLED" else "INSTALLED_NOT_VALIDATED") ^ if leftovers <> [] then "_WITH_LEFTOVER" else "" in
  { code = (if leftovers <> [] then 3 else 0);
    out =
      json_lines 0
        (Obj
           ([ "status", Str status; "folder", Str out; "verdict", Str verdict; "evidence", Str evidence_stored ]
            @ (if recovered <> [] then [ "recovered_first", strings recovered ] else [])
            @ if leftovers <> [] then [ "leftover", strings leftovers ] else []))
      ^ "\n";
    err =
      (if is_validated then ""
       else Printf.sprintf "NOT VALIDATED: %s holds the verdict %s; record it in the index of the points\n" out verdict)
      ^
      if leftovers = [] then ""
      else
        Printf.sprintf "INSTALLED, WITH LEFTOVER: the new folders are in place; remove by hand or run `recover`: %s\n" (quoted_list leftovers) }

let not_installed (errors : string list) (recovered : string list) : outcome =
  { code = 1;
    out = "";
    err =
      json_lines 0
        (Obj ([ "status", Str "NOT_INSTALLED"; "errors", strings errors ] @ if recovered <> [] then [ "recovered_first", strings recovered ] else []))
      ^ "\n" }

type sources = {
  machine : string;
  inputs : string;
  compile_report : string;
  listing : string option;   (* with `vm_json`, or neither: a refused compile *)
  vm_json : string option;
  accept_refusal : bool;
}

let given (option : string option) : string option = match option with Some "" -> None | given -> given

(* Install a sensitivity point: `out` is <paper>/Resource/Sensitivity/<point>, `point` names its
   machine file and its stage folder. *)
let install ~(root : string) ~(point : string) (sources : sources) (out : string) : outcome =
  let made = ref [] and recovered = ref [] and verdict = ref "" in
  let errors =
    try
      let listing = given sources.listing and vm_json = given sources.vm_json in
      if (listing = None) <> (vm_json = None) then raise (Refused "give --listing and --vm-json together (a refused compile has neither)");
      if point = "" || point = "." || point = ".." || String.exists (fun c -> c = '/' || c = '\\' || c = ':') point then
        raise (Refused (Printf.sprintf "--name %s: the name of the point's machine file and stage folder, not a path" point));
      recovered := recover_point out;
      if Sys.file_exists out then raise (Refused (out ^ " exists: a point folder is installed once; remove it to reinstall"));
      verdict := stated_verdict vm_json;
      if !verdict <> validated && not sources.accept_refusal then
        raise
          (Refused
             (Printf.sprintf
                "the verdict is %s, not %s: a refused point is installed only with --accept-refusal, and is then recorded as refused in the index of the points"
                !verdict validated));
      let machine = read sources.machine in
      (match neighbour_errors ~machine out root with [] -> () | near -> raise (Refused (String.concat "\n" near)));
      let staged = beside out "installing" in
      made := [ make_folder staged ];
      write (staged // (point ^ machine_suffix)) machine;
      write (staged // inputs_ref) (reference sources.inputs root (md5 (read sources.inputs)));
      write (staged // report_name) (read sources.compile_report);
      (match listing, vm_json with
       | Some listing, Some vm_json ->
         let text = listing_text listing in
         let stage = staged // (point ^ Program_source.suffix_of listing) in
         write_stage stage text;
         write (staged // verdict_name) (vm_text vm_json (name stage))
       | _ -> ());
      let errors = check_point ~recorded:!verdict ~root staged in
      if errors = [] then rename staged out;
      errors
    with e when failure e <> None -> String.split_on_char '\n' (Option.get (failure e)) in
  List.iter (fun path -> if Sys.file_exists path && (errors <> [] || ends_with ".installing" path) then ignore (remove_tree path)) !made;
  if errors <> [] then not_installed errors !recovered else finish out !verdict !recovered

(* Install the paper point `out` (<paper>/Resource/Reports/PaperPoint) and its listing `stage` (at
   the paper root) together.  Atomic up to the last check (installing above). *)
let install_paper ~(root : string) ~(stage : string) ?(replace = false) (sources : sources) (out : string) : outcome =
  let made = ref [] and moved = ref [] and recovered = ref [] and verdict = ref "" in
  let new_home = beside stage "installing" and new_point = beside out "installing" in
  let old_stage = beside stage "replaced" and old_point = beside out "replaced" in
  let kept = ref false in
  let errors =
    try
      if stage_extension stage = None then raise (Refused (Printf.sprintf "%s: a stage folder is named NAME%s" stage stage_names));
      recovered := recover_paper out stage root;
      if Sys.file_exists stage && ((not (is_stage_folder stage)) || is_link stage) then
        raise (Refused (stage ^ ": exists and is not a stage folder of its own"));
      if Sys.file_exists out && not replace then raise (Refused (out ^ " exists: give --replace to install a new paper point over it"));
      let machine = read sources.machine and inputs = read sources.inputs in
      let listing, vm_json =
        match given sources.listing, given sources.vm_json with
        | Some listing, Some vm_json -> (listing, vm_json)
        | _ -> raise (Refused "a paper point needs --listing and --vm-json") in
      let text = listing_text listing in
      verdict := stated_verdict (Some vm_json);
      if !verdict <> validated && not sources.accept_refusal then
        raise (Refused (Printf.sprintf "the verdict is %s, not %s: a refused paper point is installed only with --accept-refusal" !verdict validated));
      let references =
        [ machine_ref, reference sources.machine root (md5 machine)
        ; inputs_ref, reference sources.inputs root (md5 inputs)
        ; listing_ref, reference stage root (md5 text) ] in
      let new_stage = new_home // name stage in
      made := [ make_folder new_home ];
      write_stage new_stage text;
      made := !made @ [ make_folder new_point ];
      List.iter (fun (file, data) -> write (new_point // file) data) references;
      write (new_point // report_name) (read sources.compile_report);
      write (new_point // verdict_name) (vm_text vm_json (name stage));
      (match check_point ~recorded:!verdict ~paper:true ~stage_at:new_stage ~root new_point with
       | [] -> ()
       | errors -> raise (Refused (String.concat "\n" errors)));
      write (new_home // marker)
        (json_line (Obj [ "had_old_stage", Bool (Sys.file_exists stage); "had_old_point", Bool (Sys.file_exists out) ]));
      List.iter
        (fun (target, old, fresh) ->
           if Sys.file_exists target then (rename target old; moved := (old, target) :: !moved);
           rename fresh target;
           moved := (target, fresh) :: !moved)
        [ (stage, old_stage, new_stage); (out, old_point, new_point) ];
      (match check_point ~recorded:!verdict ~paper:true ~root out with [] -> [] | errors -> raise (Refused (String.concat "\n" errors)))
    with e when failure e <> None ->
      let errors = String.split_on_char '\n' (Option.get (failure e)) in
      (* put everything back, the last move first; if that fails the dot-folders and the marker stay
         for `recover` *)
      (try List.iter (fun (now, was) -> if Sys.file_exists now then move now was) !moved; errors
       with e when failure e <> None ->
         kept := true;
         errors
         @ [ Printf.sprintf "the folders could not be put back (%s): the staging folders and the marker are kept; run `recover`"
               (Option.get (failure e)) ]) in
  if errors <> [] then begin
    if not !kept then List.iter (fun path -> ignore (remove_tree path)) !made;
    not_installed errors !recovered
  end
  else begin
    (* The new folders are installed and checked.  What follows only tidies up and never undoes the install. *)
    let leftovers = List.filter_map remove_tree [ old_stage; old_point ] in
    (* the marker stays with a leftover, so that `recover` can finish the tidying *)
    let leftovers = if leftovers = [] then List.filter_map remove_tree [ new_home ] else leftovers in
    finish ~leftovers out !verdict !recovered
  end

let recover ~(root : string) ?(stage : string option) (out : string) : outcome =
  match (match given stage with Some stage -> recover_paper out stage root | None -> recover_point out) with
  | actions ->
    { code = 0;
      out = json_lines 0 (Obj [ "status", Str (if actions <> [] then "RECOVERED" else "NOTHING_TO_RECOVER"); "actions", strings actions ]) ^ "\n";
      err = "" }
  | exception e when failure e <> None ->
    { code = 1;
      out = "";
      err = json_lines 0 (Obj [ "status", Str "NOT_RECOVERED"; "errors", strings (String.split_on_char '\n' (Option.get (failure e))) ]) ^ "\n" }

let evidence_levels = "consistency of the stored files (levels 1 and 2): does not show that a VM wrote vm.json"

(* The defects a check finds; a file or folder the system does not let it read is one. *)
let read_through (check : unit -> 'a) (unread : string list -> 'a) : 'a =
  try check () with e when unreadable e <> None -> unread [ "the point could not be read: " ^ Option.get (unreadable e) ]

let verify ~(root : string) ?(paper = false) ?(recorded : string option) ?(vm_exe : string option) ?(vm_args : string list = []) (folder : string) : outcome =
  let errors =
    read_through
      (fun () -> check_point ?recorded ~paper ~root folder @ if (not paper) && is_dir folder then neighbour_errors folder root else [])
      (fun unread -> unread) in
  let errors, info, evidence =
    match given vm_exe with
    | Some vm_exe when errors = [] ->
      let more, info = read_through (fun () -> rerun ~paper ~vm_args ~root folder vm_exe) (fun unread -> (unread, [])) in
      ( more, info,
        if more = [] then "the VM was run again and printed the stored verdict (level 3)" else "the VM run did NOT reproduce the stored verdict" )
    | _ -> (errors, [], evidence_levels) in
  { code = (if errors = [] then 0 else 1);
    out =
      json_lines 0
        (Obj
           ([ "status", Str (if errors = [] then "PASS" else "FAIL")
            ; "folder", Str folder
            ; "verdict", Str (match given recorded with Some verdict -> verdict | None -> validated)
            ; "evidence", Str evidence ]
            @ info
            @ [ "errors", strings errors ]))
      ^ "\n";
    err = "" }

(* What scripts/check_audit_layout.py reads of one point: the defects of levels 1 and 2 (no
   neighbour rule: the script compares the points of a paper itself), with `vm_exe` and no defect
   those of level 3, whether a verdict is stored, the machine's identity ([machine_identity], as its
   md5) and, for a paper point, the path its listing reference names. *)
let facts ~(root : string) ?(paper = false) ?(recorded : string option) ?(vm_exe : string option) ?(vm_args : string list = []) (folder : string) : outcome =
  let errors = read_through (fun () -> check_point ?recorded ~paper ~root folder) (fun unread -> unread) in
  let stored = is_file (folder // verdict_name) in
  let listed = paper || (is_dir folder && Array.exists (fun n -> is_stage_folder (folder // n)) (Sys.readdir folder)) in
  let run_again = stored && listed && errors = [] && given vm_exe <> None in
  let errors =
    if run_again then read_through (fun () -> fst (rerun ~paper ~vm_args ~root folder (Option.get vm_exe))) (fun unread -> unread)
    else errors in
  let or_null = function Some text -> Str text | None -> Null in
  { code = 0;
    out =
      json_lines 0
        (Obj
           [ "folder", Str folder
           ; "errors", strings errors
           ; "verdict_stored", Bool stored
           ; "rerun", Bool run_again
           ; "machine_identity", or_null (Option.map (fun machine -> md5 (machine_identity machine)) (point_machine ~paper folder root))
           ; "listing",
             or_null
               (match (if paper then get (read_object (folder // listing_ref) (ref [])) "path" else None) with
                | Some (Str path) -> Some path
                | _ -> None) ])
      ^ "\n";
    err = "" }

let index (readme : string) : outcome =
  { code = 0; out = json_lines 0 (Obj (List.map (fun (point, verdict) -> (point, Str verdict)) (index_verdicts readme))) ^ "\n"; err = "" }

(* ── the command line ──────────────────────────────────────────────────────────────────────── *)

exception Usage of string

type arguments = { positional : string list; values : (string * string) list; switches : string list }

(* `--option VALUE`, `--option=VALUE`, `--switch`, and the other words in order. *)
let arguments ~(valued : string list) ~(switches : string list) (words : string list) : arguments =
  let rec go parsed = function
    | [] -> { parsed with positional = List.rev parsed.positional; values = List.rev parsed.values }
    | word :: rest when String.length word > 2 && String.sub word 0 2 = "--" ->
      let option, inline =
        match String.index_opt word '=' with
        | Some at -> (String.sub word 0 at, Some (String.sub word (at + 1) (String.length word - at - 1)))
        | None -> (word, None) in
      if List.mem option switches && inline = None then go { parsed with switches = option :: parsed.switches } rest
      else if List.mem option valued then
        match inline, rest with
        | Some value, _ -> go { parsed with values = (option, value) :: parsed.values } rest
        | None, value :: rest -> go { parsed with values = (option, value) :: parsed.values } rest
        | None, [] -> raise (Usage (Printf.sprintf "argument %s: expected one argument" option))
      else raise (Usage ("unrecognized arguments: " ^ word))
    | word :: rest -> go { parsed with positional = word :: parsed.positional } rest in
  go { positional = []; values = []; switches = [] } words

let command (words : string list) : outcome =
  let one (parsed : arguments) what = match parsed.positional with [ path ] -> plain path | _ -> raise (Usage ("give one " ^ what)) in
  let value (parsed : arguments) option = List.fold_left (fun found (o, v) -> if o = option then Some v else found) None parsed.values in
  let required parsed option = match value parsed option with Some v -> v | None -> raise (Usage ("the following arguments are required: " ^ option)) in
  let switch (parsed : arguments) option = List.mem option parsed.switches in
  (* (no default: a point is judged against the repository the caller names, never against the one that
     happens to hold it) *)
  let root parsed = required parsed "--root" in
  let vm_args (parsed : arguments) = List.filter_map (fun (o, v) -> if o = "--vm-arg" then Some v else None) parsed.values in
  let sources parsed =
    { machine = required parsed "--machine"; inputs = required parsed "--inputs"; compile_report = required parsed "--compile-report"
    ; listing = value parsed "--listing"; vm_json = value parsed "--vm-json"; accept_refusal = switch parsed "--accept-refusal" } in
  try
    match words with
    | _ when List.mem "--help" words || List.mem "-h" words -> { code = 0; out = usage ^ "\n"; err = "" }
    | "install" :: rest ->
      let parsed =
        arguments ~valued:[ "--machine"; "--inputs"; "--compile-report"; "--listing"; "--vm-json"; "--name"; "--root" ]
          ~switches:[ "--accept-refusal" ] rest in
      let out = one parsed "OUT_DIR" in
      install ~root:(root parsed) ~point:(required parsed "--name") (sources parsed) out
    | "install-paper" :: rest ->
      let parsed =
        arguments ~valued:[ "--machine"; "--inputs"; "--compile-report"; "--listing"; "--vm-json"; "--stage"; "--root" ]
          ~switches:[ "--accept-refusal"; "--replace" ] rest in
      let out = one parsed "OUT_DIR" in
      ignore (required parsed "--listing", required parsed "--vm-json");
      install_paper ~root:(root parsed) ~stage:(plain (required parsed "--stage")) ~replace:(switch parsed "--replace") (sources parsed) out
    | ("verify" | "facts" as command) :: rest ->
      let parsed = arguments ~valued:[ "--recorded"; "--rerun"; "--vm-arg"; "--root" ] ~switches:[ "--paper" ] rest in
      let folder = one parsed "DIR" in
      (if command = "verify" then verify else facts)
        ~root:(root parsed) ~paper:(switch parsed "--paper") ?recorded:(value parsed "--recorded") ?vm_exe:(value parsed "--rerun")
        ~vm_args:(vm_args parsed) folder
    | "recover" :: rest ->
      let parsed = arguments ~valued:[ "--stage"; "--root" ] ~switches:[] rest in
      let out = one parsed "OUT_DIR" in
      recover ~root:(root parsed) ?stage:(Option.map plain (given (value parsed "--stage"))) out
    | "index" :: rest -> index (one (arguments ~valued:[] ~switches:[] rest) "README")
    | _ -> raise (Usage "give a command: install, install-paper, verify, recover, facts or index")
  with
  | Usage message -> { code = 2; out = ""; err = Printf.sprintf "%s\npoint_folder: %s\n" usage message }
  | e when failure e <> None -> { code = 1; out = ""; err = Printf.sprintf "point_folder: %s\n" (Option.get (failure e)) }

(* The whole executable: run the command, print what it printed (the same bytes on every system),
   give its exit status. *)
let main (argv : string array) : int =
  let outcome = command (List.tl (Array.to_list argv)) in
  set_binary_mode_out stdout true;
  set_binary_mode_out stderr true;
  print_string outcome.out;
  prerr_string outcome.err;
  outcome.code
