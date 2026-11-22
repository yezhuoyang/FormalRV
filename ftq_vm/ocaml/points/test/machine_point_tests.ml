(* Tests of the point-folder tool (../machine_point.ml, ../point_folder.ml).

   usage: machine_point_tests POINT_FOLDER VM RESOURCE_VM.ML SYMSUM.ML REPLAYING_PROGRAM

   The test builds a repository in a temporary folder (a lakefile.toml, the two VM sources, papers
   under FormalRV/Audit), compiles nothing, and takes every verdict from the built VM: a listing of
   two gadgets on a small machine, validated under `--require-specs --machine --inputs`.  Points are
   installed with the tool itself; a failing fixture is an installed point with one thing changed,
   and the test states every defect the check must then find, in order.

   1. the readers and writers of text the tool has of its own (SHA-1, JSON, the patterns);
   2. levels 1 and 2: a passing sensitivity point, paper point and refused compile, and for every
      check a point that fails it;
   3. installing: clean installs, refused installs that change nothing, a move that fails, a run
      killed at every step and recovered, a leftover;
   4. level 3: the VM run again, a program that replays a stored verdict, a stored verdict that the
      VM does not print;
   5. the executable: its exit statuses, `facts` and `index`. *)
open Verdict_json
module P = Machine_point

let ( // ) = P.( // )
let absolute path = if Filename.is_relative path then Sys.getcwd () // path else path
let tool = absolute Sys.argv.(1)
let vm = absolute Sys.argv.(2)
let vm_source = absolute Sys.argv.(3)
let symsum_source = absolute Sys.argv.(4)
let replaying = absolute Sys.argv.(5)

(* ── the harness ───────────────────────────────────────────────────────────────────────────── *)

let checks = ref 0
let failures = ref 0
let fail label detail = incr failures; Printf.printf "FAIL %s\n%s%!" label detail
let expect label ok = incr checks; if not ok then fail label ""
let shown lines = String.concat "" (List.map (fun line -> "      " ^ line ^ "\n") lines)

let expect_lines label ~want got =
  incr checks;
  if want <> got then fail label (Printf.sprintf "    want\n%s    got\n%s" (shown want) (shown got))

let expect_text label ~want got =
  incr checks;
  if want <> got then fail label (Printf.sprintf "    want %S\n    got  %S\n" want got)

let rec make_folders path =
  if not (Sys.file_exists path) then begin
    make_folders (Filename.dirname path);
    Unix.mkdir path 0o755
  end

let put path text = make_folders (Filename.dirname path); write path text

let rec copy src dst =
  if Sys.is_directory src then (make_folders dst; Array.iter (fun n -> copy (src // n) (dst // n)) (Sys.readdir src))
  else put dst (read src)

let remove path = if Sys.file_exists path || P.is_link path then P.remove_entry path

let find text part =
  let n = String.length text and k = String.length part in
  let rec at i = if i + k > n then None else if String.sub text i k = part then Some i else at (i + 1) in
  at 0

let contains text part = find text part <> None

(* `text` with its one `old` replaced. *)
let replace ~old ~by text =
  match find text old with
  | Some at ->
    let rest = String.sub text (at + String.length old) (String.length text - at - String.length old) in
    if contains rest old then failwith ("more than one: " ^ old);
    String.sub text 0 at ^ by ^ rest
  | None -> failwith ("not in the text: " ^ old)

(* Every entry below `path` with what it holds. *)
let rec snapshot ?(under = "") path =
  List.concat_map
    (fun n ->
       let entry = path // n and rel = if under = "" then n else under ^ "/" ^ n in
       if P.is_link entry then [ (rel, "link") ]
       else if Sys.is_directory entry then (rel ^ "/", "folder") :: snapshot ~under:rel entry
       else [ (rel, P.md5 (read entry)) ])
    (List.sort compare (Array.to_list (Sys.readdir path)))

let dot_entries path = List.filter (fun n -> n.[0] = '.') (Array.to_list (Sys.readdir path))

(* A directory link: a junction on Windows (no privilege needed), a symbolic link elsewhere. *)
let link ~target path =
  if Sys.win32 then begin
    let native p = String.map (fun c -> if c = '/' then '\\' else c) p in
    if Sys.command (Printf.sprintf "mklink /J \"%s\" \"%s\" >NUL" (native path) (native target)) <> 0 then failwith ("mklink " ^ path)
  end
  else Unix.symlink target path

let fields path = match parse_json (read path) with Obj fields -> fields | _ -> failwith (path ^ ": not an object")

let set key value fields =
  if List.mem_assoc key fields then List.map (fun (k, v) -> if k = key then (k, value) else (k, v)) fields else fields @ [ (key, value) ]

let drop key fields = List.filter (fun (k, _) -> k <> key) fields
let inside key fields = match List.assoc_opt key fields with Some (Obj inner) -> inner | _ -> []
let set_in outer key value fields = set outer (Obj (set key value (inside outer fields))) fields
let drop_in outer key fields = set outer (Obj (drop key (inside outer fields))) fields
let edit_json path change = write path (P.json_lines 0 (Obj (change (fields path))) ^ "\n")
let edit path change = write path (change (read path))
let text_of fields key = match P.get fields key with Some (Str text) -> text | _ -> "<no " ^ key ^ ">"
let list_of fields key = match P.get fields key with Some (Arr items) -> List.map (function Str s -> s | _ -> "<not a string>") items | _ -> [ "<no " ^ key ^ ">" ]
let printed (outcome : P.outcome) = match parse_json (if outcome.P.out <> "" then outcome.P.out else outcome.P.err) with Obj f -> f | _ -> []

(* ── the repository ────────────────────────────────────────────────────────────────────────── *)

let root = P.fresh_folder "machine_point_tests_"

let () =
  put (root // "lakefile.toml") "";
  put (root // "ftq_vm/ocaml/resource_vm.ml") (read vm_source);
  put (root // "ftq_vm/ocaml/symsum.ml") (read symsum_source)

let from_root path = match P.below path ~above:root with Some steps -> String.concat "/" steps | None -> failwith (path ^ ": not in the repository")

let machine_line qubits =
  Printf.sprintf
    "machine { qubits: %s, factories: 2 total, max_parallel_gates: 4 total, decoders: 4 total, classical_data_bandwidth: 64 bits/us, \
     qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 10 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, \
     reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }\n"
    qubits

let factory =
  "spec factory:\n\
  \  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, \
   classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }\n"

let machine_text qubits = machine_line (qubits ^ " total") ^ factory
let registers = "[data: 2, ancilla: 4, c: 4, syndrome: 4]"
let maintenance = "maintenance none\n"

let spec_of gadget =
  Printf.sprintf
    "spec %s:\n\
    \  resource { qubits: 1 total, runtime: 100 ns, service_window: 0 .. 100 ns, gates: 1 total, factories: 0 total, decoders: 0 total, \
     classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\n"
    gadget

let gadget name = Printf.sprintf "gadget %s%s(q) spans 100 ns:\n  @0 ns  H  data[q]\n" name registers
let spec_program = "spec program:\n  resource { qubits: 16 total, runtime: 100000 ns }\n"
let program = Printf.sprintf "program%s:\n  @0 ns  call g(0)\n" registers
let body = maintenance ^ spec_of "g" ^ gadget "g" ^ gadget "idle" ^ spec_program ^ program
let listing qubits = machine_text qubits ^ body

let report_text ~machine ~inputs ~listing ~unreached =
  P.json_line
    (Obj
       [ "options", P.strings [ "derive-contracts" ]; "maintenance", Str "background"; "qec_md5", Str (P.md5 "the .qec")
       ; "machine_md5", Str (P.md5 machine); "point_md5", Str (P.md5 inputs); "budgets_md5", Null
       ; "listing_md5", Str (P.md5 listing); "program", Obj [ "qubits", Num "16"; "runtime", Num "100000" ]
       ; "unreached", P.strings unreached ])
  ^ "\n"

type compiled = { machine_file : string; listing_file : string; report_file : string; vm_file : string }

(* What a compile and a VM run leave: the machine input, the listing as one file, the compiler's
   report and the VM's standard output.  The VM is given absolute paths, as a run from another
   folder gives them.  One run per (machine, listing, inputs). *)
let compiles : (string, compiled) Hashtbl.t = Hashtbl.create 8

let compile ?(unreached = [ "idle" ]) ~machine ~listing inputs_file =
  let key = P.md5 (String.concat "\000" (machine :: listing :: read inputs_file :: unreached)) in
  match Hashtbl.find_opt compiles key with
  | Some compiled -> compiled
  | None ->
    let folder = root // "scratch" // Printf.sprintf "compile%d" (Hashtbl.length compiles) in
    let compiled =
      { machine_file = folder // "T.machine"; listing_file = folder // "T.sysprog"; report_file = folder // "compile.report.json"
      ; vm_file = folder // "vm.raw.json" } in
    put compiled.machine_file machine;
    put compiled.listing_file listing;
    put compiled.report_file (report_text ~machine ~inputs:(read inputs_file) ~listing ~unreached);
    ignore
      (Sys.command
         (Filename.quote_command vm ~stdout:compiled.vm_file
            [ compiled.listing_file; "--json"; "--require-specs"; "--machine"; compiled.machine_file; "--inputs"; inputs_file ]));
    Hashtbl.replace compiles key compiled;
    compiled

type paper = { home : string; name : string; stage : string; point : string; sensitivity : string; machine_input : string; inputs_file : string }

let papers = ref 0

(* A paper folder with its authored machine input (16 qubits) and its execution inputs. *)
let new_paper () =
  incr papers;
  let name = Printf.sprintf "Paper%d" !papers in
  let home = root // "FormalRV" // "Audit" // name in
  let paper =
    { home; name; stage = home // (name ^ ".sysprog"); point = home // "Resource" // "Reports" // "PaperPoint"
    ; sensitivity = home // "Resource" // "Sensitivity"; machine_input = home // "Resource" // "Inputs" // (name ^ ".machine")
    ; inputs_file = home // "Resource" // "Inputs" // "execution.inputs" } in
  put paper.machine_input (machine_text "16");
  put paper.inputs_file "";
  paper

let sources ?(accept_refusal = false) ~machine (compiled : compiled) inputs_file =
  { P.machine; inputs = inputs_file; compile_report = compiled.report_file; listing = Some compiled.listing_file
  ; vm_json = Some compiled.vm_file; accept_refusal }

let paper_sources ?(listing = listing "16") paper =
  sources ~machine:paper.machine_input (compile ~machine:(machine_text "16") ~listing paper.inputs_file) paper.inputs_file

let point_sources ?(qubits = "20") paper =
  let compiled = compile ~machine:(machine_text qubits) ~listing:(listing qubits) paper.inputs_file in
  sources ~machine:compiled.machine_file compiled paper.inputs_file

let installed label (outcome : P.outcome) =
  if outcome.P.code <> 0 then failwith (Printf.sprintf "%s: not installed (%d)\n%s%s" label outcome.P.code outcome.P.out outcome.P.err)

let with_paper_point () =
  let paper = new_paper () in
  installed "paper point" (P.install_paper ~root ~stage:paper.stage (paper_sources paper) paper.point);
  paper

(* A point as the checks of levels 1 and 2 see it. *)
type world = { paper : paper; folder : string; stage : string; machine : string; verdict : string; report : string }

type form = Sensitivity | Paper | Refused

let refused_report ~machine ~inputs =
  P.json_line
    (Obj [ "status", Str "REFUSED"; "message", Str "the program does not fit the machine"; "machine_md5", Str (P.md5 machine); "point_md5", Str (P.md5 inputs) ])
  ^ "\n"

let world form =
  let paper = with_paper_point () in
  match form with
  | Paper ->
    { paper; folder = paper.point; stage = paper.stage; machine = paper.machine_input; verdict = paper.point // "vm.json"
    ; report = paper.point // "compile.report.json" }
  | Sensitivity ->
    let folder = paper.sensitivity // "Q20" in
    installed "sensitivity point" (P.install ~root ~point:"T" (point_sources paper) folder);
    { paper; folder; stage = folder // "T.sysprog"; machine = folder // "T.machine"; verdict = folder // "vm.json"; report = folder // "compile.report.json" }
  | Refused ->
    let folder = paper.sensitivity // "Q3" in
    let machine = paper.home // "Resource" // "Inputs" // "small.machine" and report = paper.home // "Resource" // "Inputs" // "refused.json" in
    put machine (machine_text "3");
    put report (refused_report ~machine:(machine_text "3") ~inputs:"");
    installed "refused compile"
      (P.install ~root ~point:"T"
         { P.machine; inputs = paper.inputs_file; compile_report = report; listing = None; vm_json = None; accept_refusal = true }
         folder);
    remove machine;
    remove report;
    { paper; folder; stage = folder // "T.sysprog"; machine = folder // "T.machine"; verdict = folder // "vm.json"; report = folder // "compile.report.json" }

(* The md5 of the stage's text, written where the folder states it. *)
let restate w =
  let digest = Str (P.md5 (Artifact_io.read_file w.stage)) in
  edit_json w.report (set "listing_md5" digest);
  edit_json w.verdict (set_in "provenance" "listing_md5" digest);
  if Sys.file_exists (w.folder // "listing.ref.json") then edit_json (w.folder // "listing.ref.json") (set "md5" digest)

(* The stage folder written again for `text` by the shared writer. *)
let relist w text =
  remove w.stage;
  Artifact_io.write_file ~layout:Program_source.Machine w.stage text;
  restate w

let base = listing "20"
let md5_file path = P.md5 (read path)
let listing_md5 w = P.md5 (Artifact_io.read_file w.stage)
let tree_sha1 file = P.sha1 (read (root // "ftq_vm/ocaml" // file))
let not_checked g = Printf.sprintf "spec %s: the VM did not check this contract (not in \"contracts\"): a gadget has a spec member exactly when the VM checked it" g
let no_reach g = Printf.sprintf "vm.json: \"contracts\" names %s, which no `call` statement of the listing reaches" g
let not_validated verdict = Printf.sprintf "verdict %s: not RESOURCE_VALIDATED, and no recorded verdict accepts it" verdict
let not_from_root file = Printf.sprintf "%s: \"path\" must be a /-separated path from the repository root" file
let entries_of_a_point = "a point holds exactly T.machine, inputs.ref.json, compile.report.json, and (unless the compile was refused) vm.json and at most one stage folder T.<ext>"

(* One point with one thing changed: the defects the check must find, all of them and in order. *)
let case ?recorded label form change want =
  let w = world form in
  change w;
  expect_lines label ~want:(want w) (P.check_point ?recorded ~paper:(form = Paper) ~root w.folder)

let unchanged _ = ()
let none _ = []

(* ── 1. text ───────────────────────────────────────────────────────────────────────────────── *)

let text_tests () =
  List.iter
    (fun (text, digest) -> expect_text ("sha1 of " ^ String.escaped (if String.length text > 20 then String.sub text 0 20 else text)) ~want:digest (P.sha1 text))
    [ "", "da39a3ee5e6b4b0d3255bfef95601890afd80709"
    ; "abc", "a9993e364706816aba3e25717850c26c9cd0d89d"
    ; "The quick brown fox jumps over the lazy dog", "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12"
    ; "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "84983e441c3bd26ebaae4aa1f95129e5e54670f1"
    ; String.make 1_000_000 'a', "34aa973cd4c4daa4f61eeb2bdbad27316534016f" ];
  expect_text "md5 of nothing" ~want:"d41d8cd98f00b204e9800998ecf8427e" (P.md5 "");
  expect_text "md5 of abc" ~want:"900150983cd24fb0d6963f7d28e17f72" (P.md5 "abc");
  (* the JSON reader: what a strict reader takes and refuses *)
  List.iter
    (fun text -> expect ("JSON taken: " ^ text) (match parse_json text with _ -> true | exception Bad _ -> false))
    [ "{}"; " [1, -2, 3.5, 1e9, 2E-3, 0, -0] \n"; {|{"a": {"b": [true, false, null]}}|}; {|"\u00e9\ud83d\ude00\n\/\\\""|}; "12345678901234567890123456789" ];
  List.iter
    (fun text -> expect ("JSON refused: " ^ text) (match parse_json text with _ -> false | exception Bad _ -> true))
    [ ""; "{"; "[1,]"; "{\"a\":1,}"; "01"; "1."; ".5"; "+1"; "1e"; "NaN"; "Infinity"; "'a'"; {|"\q"|}; "\"a\nb\""; {|"\u12"|}; {|"\u12g4"|}; "{} x"
    ; "{\"a\" 1}"; "tru"; "\xef\xbb\xbf{}"; {|"g\ud800"|}; {|"\udc00g"|}; {|"\ud800A"|}; String.make 501 '[' ^ String.make 501 ']' ];
  expect "JSON: nested as deep as the reader goes" (match parse_json (String.make 500 '[' ^ String.make 500 ']') with Arr _ -> true | _ -> false);
  expect "JSON: an escape is the character" (parse_json {|"\u00e9\ud83d\ude00"|} = Str "\xc3\xa9\xf0\x9f\x98\x80");
  expect "JSON: an object of many fields is read in the time of its size"
    (let fields = List.init 200_000 (fun i -> (Printf.sprintf "k%d" (i mod 150_000), Num (string_of_int i))) in
     let read = P.fields_of fields in
     List.length read = 150_000 && List.hd read = ("k0", Num "150000") && P.json_equal (Obj fields) (Obj (List.rev read)));
  expect "what a marker's field says"
    (List.for_all (fun j -> P.truthy (Some j)) [ Bool true; Num "1"; Num "-0.5"; Str "false"; Arr [ Null ]; Obj [ "a", Null ] ]
     && not (List.exists P.truthy [ None; Some Null; Some (Bool false); Some (Num "0"); Some (Num "-0.0"); Some (Num "0e7"); Some (Str ""); Some (Arr []); Some (Obj []) ]));
  expect "JSON: a repeated key has its last value" (P.get (match parse_json {|{"a": 1, "b": 2, "a": 3}|} with Obj f -> f | _ -> []) "a" = Some (Num "3"));
  expect "JSON: 1 and 1.0 are different figures" (P.whole (Num "1") = Some (false, "1") && P.whole (Num "1.0") = None && P.whole (Bool true) = None);
  expect "JSON: -0 is 0, 007 is 7" (P.whole (Num "-0") = Some (false, "0") && P.natural "007" = "7" && P.natural "000" = "0");
  List.iter
    (fun (x, y) -> expect (Printf.sprintf "one value: %s and %s" x y) (P.number_equal x y))
    [ "4", "4.0"; "4", "40e-1"; "4", "0.4E+1"; "400", "4e2"; "0", "-0.0"; "0", "0e5"; "-1.50", "-15e-1"; "12345678901234567890", "12345678901234567890.0" ];
  List.iter
    (fun (x, y) -> expect (Printf.sprintf "two values: %s and %s" x y) (not (P.number_equal x y)))
    [ "4", "4.5"; "4", "-4"; "4", "40"; "4", "4.00000000000000000001"; "1e400", "1e401"; "4", "4e9999999999" ];
  expect "numbers of any size compare" (P.natural_compare "100000000000000000000000000000" "99999999999999999999" > 0 && P.natural_compare "9" "10" < 0);
  expect_text "JSON on one line" ~want:{|{"a": [1, "x\n\u00e9", null, true], "b": {}}|}
    (P.json_line (Obj [ "a", Arr [ Num "1"; Str "x\n\xc3\xa9"; Null; Bool true ]; "b", Obj [] ]));
  expect_text "JSON over lines" ~want:"{\n  \"a\": [\n    1,\n    \"x\"\n  ],\n  \"b\": [],\n  \"c\": {\n    \"d\": null\n  }\n}"
    (P.json_lines 0 (Obj [ "a", Arr [ Num "1"; Str "x" ]; "b", Arr []; "c", Obj [ "d", Null ] ]));
  expect_text "a list in a message" ~want:"['a', \"it's\", 'b\\\\c']" (P.quoted_list [ "a"; "it's"; "b\\c" ]);
  (* a machine block *)
  expect "machine fields"
    (P.machine_fields "machine { qubits: 16 total, rate: 007 bits/us,gate_ns:5ns }\nspec factory:\n"
     = [ "qubits", ("16", "total"); "rate", ("7", "bits/us"); "gate_ns", ("5", "ns") ]);
  expect "a machine field without a unit reads its last digit as the unit" (P.machine_field " qubits: 16 " = Some ("qubits", ("1", "6")));
  List.iter
    (fun field -> expect ("no machine field: " ^ field) (P.machine_field field = None))
    [ "qubits: 5"; "qubits 5 total"; "qubits: total"; "qubits: 5 total extra"; "5: 5 total"; ""; "qubits: -5 total" ];
  List.iter
    (fun text -> expect ("no machine block: " ^ String.escaped text) (match P.machine_fields text with _ -> false | exception P.Not_a_machine _ -> true))
    [ "program:\n"; "machine {\n qubits: 1 total }\n"; "machine { qubits: 1 total, qubits: 2 total }\n"; "machine { qubits: 1 }\n" ];
  expect "the same machine, its fields in another order and its blanks moved"
    (P.machine_identity "machine { a: 1 x, b: 02 y }\nspec factory:\n  resource { q: 1 total }\n"
     = P.machine_identity "machine {b: 2 y,   a: 1 x}\nspec factory:\n\tresource { q: 1 total }\n\n");
  expect "another machine" (P.machine_identity "machine { a: 1 x }\n" <> P.machine_identity "machine { a: 2 x }\n");
  expect "another factory contract is another machine"
    (P.machine_identity "machine { a: 1 x }\nspec factory:\n  resource { q: 1 total }\n" <> P.machine_identity "machine { a: 1 x }\nspec factory:\n  resource { q: 2 total }\n");
  expect "a machine that does not parse is its bytes" (P.machine_identity "machine { a }\n" <> P.machine_identity "machine { a }\n\n");
  (* calls *)
  expect_lines "the names called"
    ~want:[ "g"; "h"; "k"; "uncompute"; "call" ]
    (P.call_names "  @0 ns  call g(0)\n  call uncompute h[1]\n  recall x(0)\n  x.call y(0)\n  call\n    k: 1\n  call uncompute(2)\n  call uncompute\n  call  m, call(n)\n  f'call z(0)\n");
  expect_lines "the round call of a maintenance contract" ~want:[ "round"; "other" ]
    (P.round_bodies "spec maintenance:\n  round_body round(0)\nround_body none\n\tround_body  other\n  round_bodyx z\n  round_body\n");
  expect "a spec's fields"
    (P.spec_fields "spec g:\n  requires x\n  resource { qubits: 1 total, window: f(1, 2) .. 3 ns, bare }\n" = Some [ "qubits", "1 total"; "window", "f(1, 2) .. 3 ns"; "bare", "" ]);
  expect "a spec without a closed block" (P.spec_fields "spec g:\n  resource { qubits: 1 total\n" = None && P.spec_fields "spec g:\nresource { }\n" = None);
  List.iter (fun value -> expect ("a literal: " ^ value) (P.is_literal value)) [ "1 total"; "100   ns"; "0 bits/us" ];
  List.iter (fun value -> expect ("no literal: " ^ value) (not (P.is_literal value))) [ "1"; "n total"; "1 total extra"; "1total"; ""; " 1 total" ];
  List.iter (fun value -> expect ("a window: " ^ value) (P.is_window value)) [ "0 .. 100 ns"; "0..100 ns"; "5 ..7   ns" ];
  List.iter (fun value -> expect ("no window: " ^ value) (not (P.is_window value))) [ "0 .. 100"; "0 . 100 ns"; "0 .. n ns"; "0 .. 100ns"; "0 .. 100 ns x"; ".. 1 ns" ];
  (* paths *)
  expect "the paper of a path"
    (match P.paper_folder (root // "A" // "Resource" // "X" // "Resource" // "p") with
     | Some paper -> P.same_path paper (root // "A" // "Resource" // "X")
     | None -> false);
  expect "a path in no paper" (P.paper_folder (root // "A" // "Sensitivity" // "p") = None);
  expect "the step Resource in the letter case the system reads" ((P.paper_folder (root // "A" // "resource" // "p") <> None) = Sys.win32);
  expect "a stage name" (P.stage_extension "a/b/X.sysprog" = Some ".sysprog" && P.stage_extension "a/.sysprog" = None && P.stage_extension "a/X.machine" = None);
  expect "a stage name is in lower case on every system" (P.stage_extension "a/X.SYSPROG" = None && P.stage_extension "X.Qec" = None);
  expect_lines "a path as written, without its idle steps"
    ~want:[ "a/b/c"; "/a/b"; "."; "a/../b"; "x" ]
    (List.map P.plain [ "a/./b//c/"; "/a/b/."; "./"; "a/../b/"; "./x" ]);
  expect "below" (P.below (root // "a" // "b") ~above:root = Some [ "a"; "b" ] && P.below root ~above:root = None && P.below root ~above:(root // "a") = None);
  (* removing a folder removes a link in it, not what the link leads to *)
  let outside = root // "scratch" // "linked" and holder = root // "scratch" // "holder" in
  put (outside // "kept.txt") "kept";
  put (holder // "own.txt") "own";
  Unix.chmod (holder // "own.txt") 0o444;
  link ~target:outside (holder // "link");
  expect "a link is a link, a folder is none" (P.is_link (holder // "link") && not (P.is_link holder) && not (P.is_link (root // "scratch" // "nothing")));
  expect "a link itself is not removed as a folder" (P.remove_folder (holder // "link") <> None && Sys.file_exists (holder // "link" // "kept.txt"));
  expect "a folder is removed, a read-only file and a link in it included" (P.remove_folder holder = None && not (Sys.file_exists holder));
  expect "what a removed link led to is kept" (read (outside // "kept.txt") = "kept");
  expect "nothing to remove" (P.remove_folder holder = None && P.remove_folder (outside // "kept.txt") <> None);
  expect "the paths the VM's JSON may not hold"
    (List.for_all P.local_path [ "/x"; "\\x"; "C:\\x"; "c:/x" ] && not (List.exists P.local_path [ "x/y"; "T.sysprog"; "C:x"; ""; "1:/x" ]));
  expect_text "local paths taken out of the VM's text, every other byte kept"
    ~want:"{\"source\":\"T.sysprog\" ,\n \"a\":[\"m.machine\",\"x/y\",\"c.sysprog\"],\"m.machine\":1, \"b\":\"C:x\",\"n\":1.50}"
    (P.without_local_paths
       "{\"source\":\"D:\\\\w\\\\c.sysprog\" ,\n \"a\":[\"/w/m.machine\",\"x/y\",\"D:\\\\w\\\\c.sysprog\"],\"/k/m.machine/\":1, \"b\":\"C:x\",\"n\":1.50}"
       "T.sysprog");
  expect_text "what is no JSON object is left as it is" ~want:"[\"/x\"]" (P.without_local_paths "[\"/x\"]" "T.sysprog");
  (* the index of the points *)
  let readme = root // "scratch" // "README.md" in
  put readme
    "# Points\n\n| a | b |\n|---|---|\n| 1 | 2 |\n\ntext\n\n  | Point | machine | Verdict |\n  |:--|---|--:|\n  | `Q20` | 20 qubits | `RESOURCE_VALIDATED` |\r\n\
     | Q3 | 3 qubits | REFUSED |\n| short | row |\n|  | empty first cell | x |\n| Q20 | again | ERROR CAPACITY |\n\n| point | verdict |\n| later | table |\n";
  expect "the index of the points" (P.index_verdicts readme = [ "Q20", "ERROR CAPACITY"; "Q3", "REFUSED" ]);
  expect "no index" (P.index_verdicts (root // "scratch" // "none.md") = []);
  (* the listing's facts *)
  let errors, facts = P.listing_facts (listing "20") 2 in
  expect_lines "the base listing has no defect" ~want:[] errors;
  expect "the base listing's gadgets"
    (facts.P.gadgets = [ "g"; "idle" ] && facts.P.with_spec = [ "g" ] && facts.P.without_spec = [ "idle" ] && facts.P.called = [ "g" ]);
  let errors, facts =
    P.listing_facts
      (machine_text "20" ^ "spec maintenance:\n  round_body round\n  resource { qubits: 1 total }\n" ^ spec_of "round" ^ gadget "round" ^ spec_of "g"
       ^ Printf.sprintf "gadget g%s(q) spans 100 ns:\n  @0 ns  call uncompute inner(q)\n" registers
       ^ gadget "inner" ^ spec_program ^ program)
      2 in
  expect_lines "a maintenance contract's round and a chain of calls reach gadgets" ~want:[] errors;
  expect "reached through round_body and through a call in a gadget" (facts.P.called = [ "g"; "inner"; "round" ] && facts.P.without_spec = [ "inner" ]);
  let errors, _ = P.listing_facts (machine_text "20" ^ spec_of "g" ^ Printf.sprintf "gadget g%s(q) spans 100 ns:\n  @0 ns  call <program>(q)\n" registers ^ spec_program ^ program) 2 in
  expect_lines "a call of a name that is no gadget, with the chain that reaches it" ~want:[ "call of <program>, which is no gadget of the listing (<program> <- g <- <program>)" ] errors

(* ── 2. levels 1 and 2 ─────────────────────────────────────────────────────────────────────── *)

let level_tests () =
  let stage = "T.sysprog: " in
  (* passing points *)
  case "a sensitivity point" Sensitivity unchanged none;
  case "a paper point" Paper unchanged none;
  case "a refused compile, recorded" ~recorded:"REFUSED" Refused unchanged none;
  case "a refused compile, not recorded" Refused unchanged (fun _ -> [ not_validated "REFUSED" ]);
  case "a refused compile, recorded as something else" ~recorded:"ERROR CAPACITY" Refused unchanged (fun _ -> [ "verdict REFUSED, recorded ERROR CAPACITY" ]);
  case "a refusal of the VM, recorded" ~recorded:"ERROR CAPACITY" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f)))
    none;
  case "a refusal of the VM, not recorded" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f)))
    (fun _ -> [ not_validated "ERROR CAPACITY" ]);
  case "a validated point recorded as refused" ~recorded:"ERROR CAPACITY" Sensitivity unchanged (fun _ -> [ "verdict RESOURCE_VALIDATED, recorded ERROR CAPACITY" ]);
  case "a run a work limit ended, recorded" ~recorded:"INCONCLUSIVE STRUCTURE_LIMIT" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "STRUCTURE_LIMIT") (set "status" (Str "INCONCLUSIVE") f)))
    none;
  case "a run a work limit ended, not recorded" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "STRUCTURE_LIMIT") (set "status" (Str "INCONCLUSIVE") f)))
    (fun _ -> [ not_validated "INCONCLUSIVE STRUCTURE_LIMIT" ]);
  case "a refusal after a local work limit, recorded" ~recorded:"ERROR CAPACITY after SUM_TERMS_LIMIT" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "work_limits_raised" (Arr [ Obj [ "code", Str "SUM_TERMS_LIMIT"; "line", Num "5" ] ])
                                              (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f))))
    none;
  case "a refusal after a local work limit, recorded as a plain refusal" ~recorded:"ERROR CAPACITY" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "work_limits_raised" (Arr [ Obj [ "code", Str "SUM_TERMS_LIMIT"; "line", Num "5" ] ])
                                              (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f))))
    (fun _ -> [ "verdict ERROR CAPACITY after SUM_TERMS_LIMIT, recorded ERROR CAPACITY" ]);
  case "a failure of the VM is no stored verdict" ~recorded:"VM_FAILURE" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "SPILL_IO") (set "status" (Str "VM_FAILURE") f)))
    (fun _ -> [ "vm.json: status VM_FAILURE is neither RESOURCE_VALIDATED nor a refusal" ]);
  expect "a rerun is compared without the memory variables of provenance.environment"
    (P.comparable [ "status", Str "RESOURCE_VALIDATED"; "provenance", Obj [ "mode", Str "default"; "environment", Obj [ "memory", Arr [] ] ] ]
     = P.comparable [ "status", Str "RESOURCE_VALIDATED"; "provenance", Obj [ "mode", Str "default"; "environment", Obj [ "memory", Arr [ Str "TMPDIR=set" ] ] ] ]);
  (let recording others = [ "provenance", Obj [ "mode", Str "default"; "environment", Obj [ "memory", Arr [ Str "OCAMLRUNPARAM=s=8M" ]; "other", P.strings others ] ] ] in
   expect "and with the other variables that carry a value"
     (P.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5" ]) <> P.comparable (recording [ "FORMALRV_VM_SUM_TERMS=6" ])
      && P.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5" ]) <> P.comparable (recording [])
      && P.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5"; "FORMALRV_VM_MEASURE=set" ]) = P.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5" ])
      && P.comparable (recording []) = P.comparable [ "provenance", Obj [ "mode", Str "default" ] ]));
  (* the folder *)
  expect_lines "no such folder" ~want:[ (root // "nowhere") ^ ": no such folder" ] (P.check_point ~root (root // "nowhere"));
  (let w = world Sensitivity in
   link ~target:w.folder (w.paper.sensitivity // "L20");
   expect_lines "the point folder is a link" ~want:[ "L20: is a link or junction; a point holds its own files" ]
     (P.check_point ~root (w.paper.sensitivity // "L20"));
   let other = new_paper () in
   make_folders (other.home // "Resource");
   link ~target:w.paper.sensitivity other.sensitivity;
   expect_lines "the point folder resolves outside its paper"
     ~want:[ Printf.sprintf "Q20: resolves outside the paper folder %s (%s)" other.name (P.resolve w.folder) ]
     (P.check_point ~root (other.sensitivity // "Q20")));
  case "two machine files" Sensitivity
    (fun w -> put (w.folder // "U.machine") "machine { qubits: 1 total }\n")
    (fun _ -> [ "entries ['T.machine', 'T.sysprog', 'U.machine', 'compile.report.json', 'inputs.ref.json', 'vm.json']; a point holds exactly one NAME.machine" ]);
  case "no machine file" Sensitivity
    (fun w -> remove w.machine)
    (fun _ -> [ "entries ['T.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; a point holds exactly one NAME.machine" ]);
  case "a file that is no part of a point" Sensitivity
    (fun w -> put (w.folder // "notes.txt") "a note")
    (fun _ -> [ "entries ['T.machine', 'T.sysprog', 'compile.report.json', 'inputs.ref.json', 'notes.txt', 'vm.json']; " ^ entries_of_a_point ]);
  case "a listing without a verdict" Sensitivity
    (fun w -> remove w.verdict)
    (fun _ -> [ "entries ['T.machine', 'T.sysprog', 'compile.report.json', 'inputs.ref.json']; " ^ entries_of_a_point ]);
  case "a compact point (a verdict without its listing)" Sensitivity (fun w -> remove w.stage) none;
  case "a compact point whose report names another listing" Sensitivity
    (fun w -> remove w.stage; edit_json w.report (set "listing_md5" (Str (P.md5 "another"))))
    (fun w -> [ Printf.sprintf "vm.json: provenance.listing_md5 is %s; computed from the folder: %s" (text_of (inside "provenance" (fields w.verdict)) "listing_md5") (P.md5 "another") ]);
  case "a compact point without the listing's md5" Sensitivity
    (fun w -> remove w.stage; edit_json w.report (drop "listing_md5"))
    (fun _ -> [ "compile.report.json: a point without its listing needs the listing's \"listing_md5\"" ]);
  case "a compact point whose report is a refusal" Sensitivity
    (fun w -> remove w.stage; edit_json w.report (set "status" (Str "REFUSED")))
    (fun _ -> [ "compile.report.json: status REFUSED beside a verdict" ]);
  case "two stage folders" Sensitivity
    (fun w -> copy w.stage (w.folder // "T.qec"))
    (fun _ -> [ "entries ['T.machine', 'T.qec', 'T.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; " ^ entries_of_a_point ]);
  case "a stage folder of another name" Sensitivity
    (fun w -> Unix.rename w.stage (w.folder // "U.sysprog"))
    (fun _ -> [ "entries ['T.machine', 'U.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; " ^ entries_of_a_point ]);
  case "a machine file named in capitals" Sensitivity
    (fun w -> Unix.rename w.machine (w.folder // "T.MACHINE"))
    (fun _ -> [ "entries ['T.MACHINE', 'T.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; a point holds exactly one NAME.machine" ]);
  case "a stage folder named in capitals" Sensitivity
    (fun w -> Unix.rename w.stage (w.folder // "T.SYSPROG"))
    (fun _ -> [ "entries ['T.SYSPROG', 'T.machine', 'compile.report.json', 'inputs.ref.json', 'vm.json']; " ^ entries_of_a_point ]);
  if Sys.win32 then begin
    (* a path from the working folder of a drive (`D:Sensitivity/Q20`) is the same folder, with the same checks *)
    let w = world Sensitivity in
    let here = Sys.getcwd () in
    Sys.chdir (w.paper.home // "Resource");
    let drive = String.sub (Sys.getcwd ()) 0 2 in
    let folder = drive ^ "Sensitivity/Q20" in
    let plain_check = P.check_point ~root folder in
    let kept = w.paper.home // "Resource" // "Kept" // "T.sysprog" in
    copy w.stage kept;
    remove w.stage;
    link ~target:kept w.stage;
    let linked_check = P.check_point ~root folder in
    let staging = drive ^ "Sensitivity/.Q9.installing" in
    make_folders (w.paper.sensitivity // ".Q9.installing");
    link ~target:kept (w.paper.sensitivity // ".Q9.installing" // "junction");
    let removed = P.remove_folder staging in
    Sys.chdir here;
    expect_lines "a point named from the working folder of its drive" ~want:[] plain_check;
    expect_lines "a link in a point named from the working folder of its drive" ~want:[ "T.sysprog: is a link or junction; a point holds its own files" ] linked_check;
    expect "a staging folder named from the working folder of its drive is removed, what its junction leads to is kept"
      (removed = None && (not (Sys.file_exists (w.paper.sensitivity // ".Q9.installing"))) && Sys.file_exists (kept // "sources"))
  end;
  case "the stage folder is a link" Sensitivity
    (fun w ->
       let kept = w.paper.home // "Resource" // "Kept" // "T.sysprog" in
       copy w.stage kept;
       remove w.stage;
       link ~target:kept w.stage)
    (fun _ -> [ "T.sysprog: is a link or junction; a point holds its own files" ]);
  (* the references *)
  List.iter
    (fun (label, path) ->
       case ("the inputs reference names " ^ label) Sensitivity
         (fun w -> edit_json (w.folder // "inputs.ref.json") (set "path" path))
         (fun _ -> [ not_from_root "inputs.ref.json"; "the execution inputs must be a file" ]))
    [ "a path from the system root", Str "/etc/passwd"; "a path with a drive", Str "C:/x/execution.inputs"; "a path that climbs", Str "FormalRV/../../x"
    ; "a path with backslashes", Str "FormalRV\\Audit"; "nothing", Str ""; "a number", Num "5" ];
  case "the inputs reference has no path" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (drop "path"))
    (fun _ -> [ not_from_root "inputs.ref.json"; "the execution inputs must be a file" ]);
  case "the inputs reference names a file that is not there" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (set "path" (Str "FormalRV/none.inputs")))
    (fun _ -> [ "inputs.ref.json: FormalRV/none.inputs does not exist"; "the execution inputs must be a file" ]);
  case "the inputs reference names a folder" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (set "path" (Str "FormalRV/Audit")))
    (fun _ -> [ "the execution inputs must be a file" ]);
  case "the inputs have another md5 than recorded" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (set "md5" (Str "0")))
    (fun w -> [ Printf.sprintf "inputs.ref.json: md5 of %s is d41d8cd98f00b204e9800998ecf8427e, recorded 0" (from_root w.paper.inputs_file) ]);
  case "the inputs changed after the install" Sensitivity
    (fun w -> write w.paper.inputs_file "n=1\n")
    (fun w ->
       let now = md5_file w.paper.inputs_file and before = "d41d8cd98f00b204e9800998ecf8427e" in
       [ Printf.sprintf "inputs.ref.json: md5 of %s is %s, recorded %s" (from_root w.paper.inputs_file) now before
       ; Printf.sprintf "compile.report.json \"point_md5\" is %s; computed from the folder: %s" before now
       ; Printf.sprintf "vm.json: provenance.inputs_md5 is %s; computed from the folder: %s" before now ]);
  case "the inputs reference is no JSON" Sensitivity
    (fun w -> write (w.folder // "inputs.ref.json") "{")
    (fun _ -> [ "inputs.ref.json: not a JSON object (expected \" at 1)"; not_from_root "inputs.ref.json"; "the execution inputs must be a file" ]);
  case "the inputs reference is no UTF-8" Sensitivity
    (fun w -> write (w.folder // "inputs.ref.json") "{\"path\": \"\xff\"}")
    (fun _ -> [ "inputs.ref.json: not a JSON object (not UTF-8)"; not_from_root "inputs.ref.json"; "the execution inputs must be a file" ]);
  case "the compile report is no JSON object" Sensitivity
    (fun w -> write w.report "[]")
    (fun w ->
       [ "compile.report.json: not a JSON object"
       ; "compile.report.json \"machine_md5\" is None; computed from the folder: " ^ md5_file w.machine
       ; "compile.report.json \"point_md5\" is None; computed from the folder: d41d8cd98f00b204e9800998ecf8427e"
       ; "compile.report.json \"listing_md5\" is None; computed from the folder: " ^ listing_md5 w
       ; "compile.report.json \"unreached\" is None; the gadgets without a spec member are ['idle']" ]);
  case "the verdict is no JSON" Sensitivity
    (fun w -> write w.verdict "not JSON")
    (fun _ ->
       [ "vm.json: not a JSON object (unexpected text at 0)"
       ; "vm.json: no \"provenance\" block: not the output of a VM run with --require-specs"
       ; "vm.json: status None is neither RESOURCE_VALIDATED nor a refusal"
       ; "vm.json: no \"contracts\" object (the gadgets whose contract the VM checked)"
       ; not_validated "None" ]);
  case "a paper point with another entry" Paper
    (fun w -> put (w.folder // "extra.txt") "x")
    (fun _ ->
       [ "entries ['compile.report.json', 'extra.txt', 'inputs.ref.json', 'listing.ref.json', 'machine.ref.json', 'vm.json']; a paper point holds exactly \
          ['compile.report.json', 'inputs.ref.json', 'listing.ref.json', 'machine.ref.json', 'vm.json']" ]);
  case "the paper's machine has another md5 than recorded" Paper
    (fun w -> edit_json (w.folder // "machine.ref.json") (set "md5" (Str "0")))
    (fun w -> [ Printf.sprintf "machine.ref.json: md5 of %s is %s, recorded 0" (from_root w.machine) (md5_file w.machine) ]);
  case "the machine reference names a folder" Paper
    (fun w -> edit_json (w.folder // "machine.ref.json") (set "path" (Str "FormalRV/Audit")))
    (fun _ -> [ "machine.ref.json: not a file" ]);
  case "the listing reference names a folder that is no stage" Paper
    (fun w -> edit_json (w.folder // "listing.ref.json") (set "path" (Str "FormalRV/Audit")))
    (fun _ -> [ "listing.ref.json: not a stage folder" ]);
  case "the listing has another md5 than recorded" Paper
    (fun w -> edit_json (w.folder // "listing.ref.json") (set "md5" (Str "0")))
    (fun w -> [ Printf.sprintf "listing.ref.json: md5 of the joined listing is %s, recorded 0" (listing_md5 w) ]);
  (let other = with_paper_point () in
   case "the listing reference names the listing of another paper" Paper
     (fun w -> edit_json (w.folder // "listing.ref.json") (set "path" (Str (from_root other.stage))))
     (fun w -> [ Printf.sprintf "%s.sysprog: resolves outside the paper folder %s (%s)" other.name w.paper.name (P.resolve other.stage) ]));
  case "a listing reference with a closing separator" Paper
    (fun w -> edit_json (w.folder // "listing.ref.json") (set "path" (Str (from_root w.stage ^ "/"))))
    none;
  if not Sys.win32 then
    case "a file of the paper point is a link" Paper
      (fun w ->
         let kept = w.paper.home // "Resource" // "Kept" // "vm.json" in
         copy w.verdict kept;
         remove w.verdict;
         Unix.symlink kept w.verdict)
      (fun _ -> [ "vm.json: is a link or junction; a point holds its own files" ]);
  case "the paper's listing is a link" Paper
    (fun w ->
       let kept = w.paper.home // "Resource" // "Kept" // Filename.basename w.stage in
       copy w.stage kept;
       remove w.stage;
       link ~target:kept w.stage)
    (fun w -> [ Filename.basename w.stage ^ ": is a link or junction; a point holds its own files" ]);
  (* the stage folder *)
  case "a member is missing" Sensitivity
    (fun w -> remove (w.stage // "g.sysprog"))
    (fun w -> [ Printf.sprintf "%sunreadable stage folder: %s: missing [g.sysprog], not in sources []" stage w.stage ]);
  case "a listing that is no UTF-8" Sensitivity
    (fun w -> edit (w.stage // "main.sysprog") (fun text -> text ^ "  @200 ns  note \xff\n"))
    (fun _ -> [ stage ^ "unreadable stage folder: the listing is not UTF-8" ]);
  case "a file that `sources` does not list" Sensitivity
    (fun w -> put (w.stage // "extra.sysprog") "")
    (fun w -> [ Printf.sprintf "%sunreadable stage folder: %s: missing [], not in sources [extra.sysprog]" stage w.stage ]);
  if not Sys.win32 then
    case "a member is a link" Sensitivity
      (fun w ->
         let kept = w.paper.home // "Resource" // "Kept" // "g.sysprog" in
         copy (w.stage // "g.sysprog") kept;
         remove (w.stage // "g.sysprog");
         Unix.symlink kept (w.stage // "g.sysprog"))
      (fun _ -> [ stage ^ "members that are links: ['g.sysprog']" ]);
  case "a comment in the listing" Sensitivity
    (fun w -> edit (w.stage // "main.sysprog") (fun text -> text ^ "# a note\n"); restate w)
    (fun _ ->
       [ stage ^ "the listing holds a `#`"
       ; stage ^ "the shared split rule refuses the text: layout machine: the text holds a `#`; a stage in this layout has no comments" ]);
  case "a stage folder in the plain layout" Sensitivity
    (fun w -> remove w.stage; Program_source.write_folder w.stage base)
    (fun _ -> [ stage ^ "not in the machine layout: `sources` does not start with T.machine" ]);
  case "a text the split rule refuses" Sensitivity
    (fun w ->
       write (w.stage // "T.sysprog") "";
       edit (w.stage // "main.sysprog") (fun text -> text ^ maintenance);
       restate w)
    (fun _ -> [ stage ^ "the shared split rule refuses the text: layout machine: spec g directly after the machine block names a gadget or the program" ]);
  case "two members in one file" Sensitivity
    (fun w ->
       edit (w.stage // "g.sysprog") (fun text -> read (w.stage // "g.spec.sysprog") ^ text);
       remove (w.stage // "g.spec.sysprog");
       edit (w.stage // "sources") (replace ~old:"g.spec.sysprog\n" ~by:""))
    (fun _ -> [ stage ^ "`sources` is not the member list of the shared split rule (differs at g.sysprog)" ]);
  case "a line in the neighbouring member" Sensitivity
    (fun w ->
       let head = Printf.sprintf "gadget g%s(q) spans 100 ns:\n" registers in
       edit (w.stage // "g.sysprog") (replace ~old:head ~by:"");
       edit (w.stage // "g.spec.sysprog") (fun text -> text ^ head))
    (fun _ -> [ stage ^ "members do not hold the blocks the shared split rule gives them: ['g.spec.sysprog', 'g.sysprog']" ]);
  case "a gadget's spec among the header's declarations" Sensitivity
    (fun w -> relist w (replace ~old:(spec_of "g") ~by:(spec_of "g" ^ "define K = 1\n") base))
    (fun _ -> [ stage ^ "specs stand in the header member, not beside their gadgets: ['g']" ]);
  (* the listing *)
  case "a call of a gadget the listing does not have" Sensitivity
    (fun w -> relist w (base ^ "  @100 ns  call h(0)\n"))
    (fun _ -> [ stage ^ "call of h, which is no gadget of the listing (h <- <program>)" ]);
  let with_spec_of_idle w =
    relist w (replace ~old:(gadget "idle") ~by:(spec_of "idle" ^ gadget "idle") base);
    edit_json w.report (set "unreached" (Arr []));
    edit_json w.verdict (set "unreached_gadgets" (Arr [])) in
  case "a spec of a gadget no call reaches" Sensitivity with_spec_of_idle
    (fun _ -> [ stage ^ "spec idle: no `call` statement reaches the gadget, so no VM run can check the contract"; not_checked "idle" ]);
  case "a contract the VM checked of a gadget no call reaches" Sensitivity
    (fun w -> with_spec_of_idle w; edit_json w.verdict (set_in "contracts" "idle" (Obj [ "instances", Num "1" ])))
    (fun _ -> [ stage ^ "spec idle: no `call` statement reaches the gadget, so no VM run can check the contract"; no_reach "idle" ]);
  case "a program without a spec" Sensitivity
    (fun w -> relist w (replace ~old:spec_program ~by:"" base))
    (fun _ -> [ stage ^ "the program has no spec" ]);
  case "a gadget spec without its service window" Sensitivity
    (fun w -> relist w (replace ~old:" service_window: 0 .. 100 ns," ~by:"" base))
    (fun _ -> [ stage ^ "spec g is not the generated block: lacks ['service_window'], has besides []" ]);
  case "a gadget spec with a field of its own and a field twice" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100 ns," ~by:"runtime: 100 ns, extra: 1 total, gates: 2 total," base))
    (fun _ -> [ stage ^ "spec g is not the generated block: lacks [], has besides ['extra', 'gates']" ]);
  case "a program spec with a service" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100000 ns }" ~by:"runtime: 100000 ns, gates: 1 total }" base))
    (fun _ -> [ stage ^ "spec program is not the generated block: lacks [], has besides ['gates']" ]);
  case "a spec field that is no literal" Sensitivity
    (fun w -> relist w (replace ~old:"spec g:\n  resource { qubits: 1 total" ~by:"spec g:\n  resource { qubits: n total" base))
    (fun _ -> [ stage ^ "spec g: qubits is 'n total', not a literal" ]);
  case "a service window without its unit" Sensitivity
    (fun w -> relist w (replace ~old:"service_window: 0 .. 100 ns," ~by:"service_window: 0 .. 100," base))
    (fun _ -> [ stage ^ "spec g: service_window is '0 .. 100', not a literal" ]);
  case "a program spec field without its unit" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100000 ns }" ~by:"runtime: 100000 }" base))
    (fun _ -> [ stage ^ "spec program: runtime is '100000', not a literal" ]);
  case "a spec whose block does not close" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100000 ns }" ~by:"runtime: 100000 ns" base))
    (fun _ -> [ stage ^ "spec program has no closed `resource { ... }` block" ]);
  case "a spec of nothing" Sensitivity
    (fun w -> relist w (replace ~old:spec_program ~by:("spec nothing:\n  resource { qubits: 1 total }\n" ^ spec_program) base))
    (fun _ -> [ stage ^ "spec nothing names no gadget, no program and no maintenance contract" ]);
  (* the compile report *)
  case "a refusal without its message" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (drop "message"))
    (fun _ -> [ "compile.report.json: a point without a listing needs \"status\": \"REFUSED\" and a \"message\"" ]);
  case "a report without a status beside no listing" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (drop "status"))
    (fun _ -> [ "compile.report.json: a point without a listing needs \"status\": \"REFUSED\" and a \"message\"" ]);
  case "a refusal for another machine" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (set "machine_md5" (Str "0")))
    (fun w -> [ "compile.report.json \"machine_md5\" is 0; computed from the folder: " ^ md5_file w.machine ]);
  case "a refusal for other inputs" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (set "point_md5" (Str "0")))
    (fun _ -> [ "compile.report.json \"point_md5\" is 0; computed from the folder: d41d8cd98f00b204e9800998ecf8427e" ]);
  case "a report of another machine" Sensitivity
    (fun w -> edit_json w.report (set "machine_md5" (Str "0")))
    (fun w -> [ "compile.report.json \"machine_md5\" is 0; computed from the folder: " ^ md5_file w.machine ]);
  case "a report of other inputs" Sensitivity
    (fun w -> edit_json w.report (set "point_md5" Null))
    (fun _ -> [ "compile.report.json \"point_md5\" is None; computed from the folder: d41d8cd98f00b204e9800998ecf8427e" ]);
  case "a report of another listing" Paper
    (fun w -> edit_json w.report (set "listing_md5" (Str "0")))
    (fun w -> [ "compile.report.json \"listing_md5\" is 0; computed from the folder: " ^ listing_md5 w ]);
  case "a report that states its md5s in a block `md5`, which no compiler writes" Sensitivity
    (fun w ->
       edit_json w.report (fun f ->
           let old = Obj [ "machine", Option.get (P.get f "machine_md5"); "point", Option.get (P.get f "point_md5"); "listing", Option.get (P.get f "listing_md5") ] in
           set "md5" old (drop "machine_md5" (drop "point_md5" (drop "listing_md5" f)))))
    (fun w ->
       [ "compile.report.json \"machine_md5\" is None; computed from the folder: " ^ md5_file w.machine
       ; "compile.report.json \"point_md5\" is None; computed from the folder: d41d8cd98f00b204e9800998ecf8427e"
       ; "compile.report.json \"listing_md5\" is None; computed from the folder: " ^ listing_md5 w ]);
  case "a refusal beside a listing" Sensitivity
    (fun w -> edit_json w.report (set "status" (Str "REFUSED")))
    (fun _ -> [ "compile.report.json: status REFUSED beside a listing" ]);
  case "a report with other unreached gadgets" Sensitivity
    (fun w -> edit_json w.report (set "unreached" (Arr [])))
    (fun _ -> [ "compile.report.json \"unreached\" is []; the gadgets without a spec member are ['idle']" ]);
  case "a report whose unreached gadgets are no list" Sensitivity
    (fun w -> edit_json w.report (set "unreached" (Str "idle")))
    (fun _ -> [ "compile.report.json \"unreached\" is idle; the gadgets without a spec member are ['idle']" ]);
  case "a machine input that is not the listing's machine member" Sensitivity
    (fun w ->
       write w.machine (machine_text "21");
       edit_json w.report (set "machine_md5" (Str (P.md5 (machine_text "21")))))
    (fun _ ->
       [ Printf.sprintf "%sthe machine member differs from the machine input (md5 %s against %s)" stage (P.md5 (machine_text "20")) (P.md5 (machine_text "21")) ]);
  (* the verdict *)
  case "an absolute path in the verdict" Sensitivity
    (fun w -> edit_json w.verdict (set "source" (Str "/work/T.sysprog")))
    (fun _ -> [ "vm.json: absolute local path stored at ['source']" ]);
  case "absolute paths deeper in the verdict" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "universally_bounded_tables" (Arr [ Str "x"; Str "\\\\host\\x" ]) (set_in "machine_input" "path" (Str "C:\\work\\T.machine") f)))
    (fun _ -> [ "vm.json: absolute local path stored at ['universally_bounded_tables[1]', 'machine_input.path']" ]);
  case "a verdict without provenance" Sensitivity
    (fun w -> edit_json w.verdict (drop "provenance"))
    (fun _ -> [ "vm.json: no \"provenance\" block: not the output of a VM run with --require-specs" ]);
  List.iter
    (fun key ->
       case ("provenance without " ^ key) Sensitivity
         (fun w -> edit_json w.verdict (drop_in "provenance" key))
         (fun _ -> [ Printf.sprintf "vm.json: provenance lacks \"%s\"" key ]))
    [ "listing_md5"; "machine_md5"; "inputs_md5"; "mode"; "require_specs"; "bounds_only"; "loc_count_only"; "vm_source_sha1"; "vm_symsum_sha1" ];
  List.iter
    (fun (key, computed) ->
       case ("a verdict of another " ^ key) Sensitivity
         (fun w -> edit_json w.verdict (set_in "provenance" key (Str "0")))
         (fun w -> [ Printf.sprintf "vm.json: provenance.%s is 0; computed from the folder: %s" key (computed w) ]))
    [ "listing_md5", listing_md5; "machine_md5", (fun w -> md5_file w.machine); "inputs_md5", (fun _ -> "d41d8cd98f00b204e9800998ecf8427e") ];
  List.iter
    (fun (key, value, said) ->
       case (Printf.sprintf "a verdict taken with %s %s" key said) Sensitivity
         (fun w -> edit_json w.verdict (set_in "provenance" key value))
         (fun _ ->
            [ Printf.sprintf "vm.json: provenance.%s is %s, a point needs %s" key said (P.json_line (List.assoc key P.provenance_values)) ]))
    [ "mode", Str "memory-tails", "\"memory-tails\""; "require_specs", Bool false, "false"; "require_specs", Num "1", "1"
    ; "bounds_only", Bool true, "true"; "loc_count_only", Bool true, "true"; "loc_count_only", Null, "null" ];
  List.iter
    (fun (key, file) ->
       case ("a verdict of a VM built from another " ^ file) Sensitivity
         (fun w -> edit_json w.verdict (set_in "provenance" key (Str "0")))
         (fun _ ->
            [ Printf.sprintf "vm.json: provenance.%s is 0; ftq_vm/ocaml/%s of the tree is %s: the verdict is not from the VM of this tree" key file (tree_sha1 file) ]))
    [ "vm_source_sha1", "resource_vm.ml"; "vm_symsum_sha1", "symsum.ml" ];
  (let w = world Sensitivity in
   let source = root // "ftq_vm/ocaml/symsum.ml" in
   Unix.rename source (source ^ ".away");
   let got = P.check_point ~root w.folder in
   Unix.rename (source ^ ".away") source;
   expect_lines "a tree without a VM source"
     ~want:[ Printf.sprintf "vm.json: ftq_vm/ocaml/symsum.ml is missing below %s: the VM that ran cannot be compared with the tree" root ]
     got);
  case "a status that is no verdict of a point" Sensitivity
    (fun w -> edit_json w.verdict (set "status" (Str "RESOURCE_BOUND")))
    (fun _ -> [ "vm.json: status RESOURCE_BOUND is neither RESOURCE_VALIDATED nor a refusal"; not_validated "RESOURCE_BOUND" ]);
  case "a status that is no verdict of a point, recorded" ~recorded:"RESOURCE_BOUND" Sensitivity
    (fun w -> edit_json w.verdict (set "status" (Str "RESOURCE_BOUND")))
    (fun _ -> [ "vm.json: status RESOURCE_BOUND is neither RESOURCE_VALIDATED nor a refusal" ]);
  case "a verdict without its contracts" Sensitivity
    (fun w -> edit_json w.verdict (drop "contracts"))
    (fun _ -> [ "vm.json: no \"contracts\" object (the gadgets whose contract the VM checked)" ]);
  case "a contract the VM checked without a spec member" Sensitivity
    (fun w ->
       relist w (base ^ "  @100 ns  call idle(1)\n");
       edit_json w.verdict (set_in "contracts" "idle" (Obj [ "instances", Num "1" ])))
    (fun _ -> [ "gadget idle: the VM checked its contract and the folder has no spec member for it" ]);
  case "a contract of no gadget" Sensitivity
    (fun w -> edit_json w.verdict (set_in "contracts" "zz" (Obj [ "instances", Num "2" ])))
    (fun _ -> [ "vm.json: \"contracts\" names zz, which is no gadget"; no_reach "zz" ]);
  case "a spec member the VM did not check" Sensitivity
    (fun w -> edit_json w.verdict (set "contracts" (Obj [])))
    (fun _ -> [ not_checked "g" ]);
  case "a contract with no instance is not checked" Sensitivity
    (fun w -> edit_json w.verdict (set_in "contracts" "g" (Obj [ "instances", Num "0" ])))
    (fun _ -> [ not_checked "g" ]);
  case "a refusal of the VM stops early: its contracts need not be all" ~recorded:"ERROR CAPACITY" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "contracts" (Obj []) (drop "unreached_gadgets" (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f)))))
    none;
  case "a verdict with other unreached gadgets" Sensitivity
    (fun w -> edit_json w.verdict (set "unreached_gadgets" (Arr [ Str "idle"; Str "g" ])))
    (fun _ -> [ "vm.json \"unreached_gadgets\" is ['idle', 'g']; the gadgets without a spec member are ['idle']" ]);
  case "a verdict without its unreached gadgets" Sensitivity
    (fun w -> edit_json w.verdict (drop "unreached_gadgets"))
    (fun _ -> [ "vm.json \"unreached_gadgets\" is None; the gadgets without a spec member are ['idle']" ]);
  (* a validated verdict *)
  case "a validation that is not full" Sensitivity
    (fun w -> edit_json w.verdict (set "full_resource_validation" (Bool false)))
    (fun _ -> [ "vm.json: \"full_resource_validation\" is not true" ]);
  case "a contract the VM made up" Sensitivity
    (fun w -> edit_json w.verdict (set "inferred_gadget_specs" (Arr [ Str "g" ])))
    (fun _ -> [ "vm.json: \"inferred_gadget_specs\" is [\"g\"], not []: the VM made up a contract" ]);
  case "a verdict that does not say which contracts it made up" Sensitivity
    (fun w -> edit_json w.verdict (drop "inferred_gadget_specs"))
    (fun _ -> [ "vm.json: \"inferred_gadget_specs\" is null, not []: the VM made up a contract" ]);
  case "a machine member that is no list of fields" Sensitivity
    (fun w ->
       let machine = machine_line "5" ^ factory in
       write w.machine machine;
       relist w (machine ^ body);
       edit_json w.report (set "machine_md5" (Str (P.md5 machine)));
       edit_json w.verdict (set_in "provenance" "machine_md5" (Str (P.md5 machine))))
    (fun _ -> [ stage ^ "machine member: machine field 'qubits: 5' is not `key: <natural> <unit>`, or repeats" ]);
  case "a verdict without the machine it ran on" Sensitivity
    (fun w -> edit_json w.verdict (drop "machine"))
    (fun _ -> [ "vm.json: no \"machine\" echo" ]);
  List.iter
    (fun (label, change, said) ->
       case ("a machine echo with " ^ label) Sensitivity (fun w -> edit_json w.verdict change) (fun _ -> [ "vm.json: machine echo " ^ said ]))
    [ "another value", set_in "machine" "decoders" (Obj [ "value", Num "5"; "unit", Str "total" ]), "decoders is (5, 'total'), the machine member has (4, 'total')"
    ; "another unit", set_in "machine" "decoders" (Obj [ "value", Num "4"; "unit", Str "ns" ]), "decoders is (4, 'ns'), the machine member has (4, 'total')"
    ; "a field less", drop_in "machine" "decoders", "decoders is None, the machine member has (4, 'total')"
    ; "a field more", set_in "machine" "extra" (Obj [ "value", Num "1"; "unit", Str "x" ]), "extra is (1, 'x'), the machine member has None"
    ; "a bare number", set_in "machine" "decoders" (Num "4"), "decoders is 4, the machine member has (4, 'total')"
    ; "a value beside the member's", set_in "machine" "decoders" (Obj [ "value", Num "4.5"; "unit", Str "total" ]), "decoders is (4.5, 'total'), the machine member has (4, 'total')"
    ; "a text", set_in "machine" "decoders" (Str "four"), "decoders is four, the machine member has (4, 'total')"
    ; "a truth value", set_in "machine" "decoders" (Obj [ "value", Bool true; "unit", Str "total" ]), "decoders is (True, 'total'), the machine member has (4, 'total')"
    ; "a value without its unit", set_in "machine" "decoders" (Obj [ "value", Num "4" ]), "decoders is (4, None), the machine member has (4, 'total')" ];
  List.iter
    (fun (label, change, said) ->
       case ("a figure that is " ^ label) Sensitivity (fun w -> edit_json w.verdict change) (fun _ -> [ "vm.json: " ^ said ]))
    [ "a text", set "peak_qubits_upper_bound" (Str "x"), "\"peak_qubits_upper_bound\" is \"x\", not a number"
    ; "no whole number", set "peak_qubits_upper_bound" (Num "2.0"), "\"peak_qubits_upper_bound\" is 2.0, not a number"
    ; "a truth value", set "peak_qubits_upper_bound" (Bool true), "\"peak_qubits_upper_bound\" is true, not a number"
    ; "missing", drop_in "service_reservations" "decoders", "\"service_reservations.decoders\" is null, not a number"
    ; "above the machine's qubits", set "peak_qubits_upper_bound" (Num "21"),
      "\"peak_qubits_upper_bound\" is 21, above the machine member's qubits 20: not a validated run on this machine"
    ; "far above the machine's qubits", set "peak_qubits_upper_bound" (Num "100000000000000000000000000000"),
      "\"peak_qubits_upper_bound\" is 100000000000000000000000000000, above the machine member's qubits 20: not a validated run on this machine"
    ; "above the machine's factories", set_in "service_reservations" "factories" (Num "3"),
      "\"service_reservations.factories\" is 3, above the machine member's factories 2: not a validated run on this machine"
    ; "above the machine's parallel gates", set_in "service_reservations" "max_parallel_gates" (Num "5"),
      "\"service_reservations.max_parallel_gates\" is 5, above the machine member's max_parallel_gates 4: not a validated run on this machine" ];
  case "figures at the machine's values" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "peak_qubits_upper_bound" (Num "20") (set_in "service_reservations" "factories" (Num "2") f)))
    none;
  case "a machine echo that writes the member's value another way" Sensitivity
    (fun w -> edit_json w.verdict (set_in "machine" "decoders" (Obj [ "value", Num "40e-1"; "unit", Str "total" ])))
    none;
  (* the neighbours of a sensitivity point: `verify` *)
  let verify_errors ?recorded folder = list_of (printed (P.verify ~root ?recorded folder)) "errors" in
  (let w = world Sensitivity in
   expect_lines "verify: a sensitivity point beside its paper point" ~want:[] (verify_errors w.folder);
   installed "a second point" (P.install ~root ~point:"T" (point_sources ~qubits:"24" w.paper) (w.paper.sensitivity // "Q24"));
   expect_lines "verify: two points of two machines" ~want:[] (verify_errors w.folder);
   let elsewhere = w.paper.home // "Resource" // "Elsewhere" // "Q20" in
   copy w.folder elsewhere;
   expect_lines "verify: a point that is not under Sensitivity" ~want:[ elsewhere ^ ": a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>" ]
     (verify_errors elsewhere);
   copy w.folder (w.paper.sensitivity // "Twin");
   expect_lines "verify: two points of one machine" ~want:[ "the machine equals the machine of the point Twin" ] (verify_errors w.folder);
   remove (w.paper.sensitivity // "Twin");
   copy w.folder (w.paper.sensitivity // ".Twin.installing");
   expect_lines "verify: a staging folder is no point" ~want:[] (verify_errors w.folder);
   remove (w.paper.sensitivity // ".Twin.installing");
   (* the paper point's machine, re-spaced, as this point's: its listing and verdict are the paper's *)
   let same = replace ~old:"machine { qubits: 16 total, factories: 2 total," ~by:"machine {  factories: 2 total,qubits: 016 total," (machine_text "16") in
   expect "the paper point's machine in another order" (P.machine_identity same = P.machine_identity (machine_text "16"));
   expect_lines "the neighbour rule on the paper point's machine" ~want:[ "the machine equals the paper point's: the point changes nothing" ]
     (P.neighbour_errors ~machine:same w.folder root);
   Unix.rename w.paper.point (w.paper.point ^ ".away");
   expect_lines "verify: a sensitivity point without a paper point"
     ~want:[ Printf.sprintf "no paper point (PaperPoint under %s): sensitivity points are variations of an installed paper point" (w.paper.home // "Resource" // "Reports") ]
     (verify_errors w.folder);
   Unix.rename (w.paper.point ^ ".away") w.paper.point)

(* ── 3. installing ─────────────────────────────────────────────────────────────────────────── *)

exception Killed

(* The `count`-th move, or removal, does what `at` says instead. *)
let at_move count action = let seen = ref 0 in P.rename_gate := fun src dst -> incr seen; if !seen = count then action src dst else P.move src dst
let open_gates () = P.rename_gate := P.move
let kill _ _ = raise Killed
let break _ dst = raise (Unix.Unix_error (Unix.EXDEV, "rename", dst))
let killed run = match run () with _ -> open_gates (); false | exception Killed -> open_gates (); true
let status (outcome : P.outcome) = text_of (printed outcome) "status"
let second_listing = replace ~old:"runtime: 100000 ns }" ~by:"runtime: 200000 ns }" (listing "16")

let install_tests () =
  (* clean installs *)
  let paper = new_paper () in
  let first = P.install_paper ~root ~stage:paper.stage (paper_sources paper) paper.point in
  expect "a paper point is installed" (first.P.code = 0 && first.P.err = "");
  expect_text "what an install prints"
    ~want:
      (Printf.sprintf
         "{\n  \"status\": \"INSTALLED\",\n  \"folder\": %s,\n  \"verdict\": \"RESOURCE_VALIDATED\",\n  \"evidence\": \"consistency of the stored files (levels 1 and 2); run `verify --rerun VM_EXE` for the VM itself\"\n}\n"
         (P.json_string paper.point))
    first.P.out;
  expect_lines "the entries of a paper point" ~want:[ "compile.report.json"; "inputs.ref.json"; "listing.ref.json"; "machine.ref.json"; "vm.json" ]
    (List.sort compare (Array.to_list (Sys.readdir paper.point)));
  expect_lines "the listing at the paper root, in the machine layout"
    ~want:[ paper.name ^ ".machine"; paper.name ^ ".sysprog"; "g.spec.sysprog"; "g.sysprog"; "idle.sysprog"; "main.spec.sysprog"; "main.sysprog" ]
    (Program_source.members paper.stage);
  expect_text "the listing is the compiled text" ~want:(listing "16") (Artifact_io.read_file paper.stage);
  expect "nothing is left beside the installed folders" (dot_entries paper.home = [] && dot_entries (Filename.dirname paper.point) = []);
  expect_text "a reference file"
    ~want:(Printf.sprintf "{\n  \"path\": \"FormalRV/Audit/%s/%s.sysprog\",\n  \"md5\": \"%s\"\n}\n" paper.name paper.name (P.md5 (listing "16")))
    (read (paper.point // "listing.ref.json"));
  let raw = read (compile ~machine:(machine_text "16") ~listing:(listing "16") paper.inputs_file).vm_file in
  let stored = fields (paper.point // "vm.json") in
  expect "the VM was given absolute paths" (P.absolute_strings (parse_json raw) "" = [ "source"; "machine_input.path" ]);
  expect "the stored verdict names the stage folder and no local path"
    (text_of stored "source" = paper.name ^ ".sysprog" && text_of (inside "machine_input" stored) "path" = "T.machine" && P.absolute_strings (Obj stored) "" = []);
  expect "the stored verdict is the VM's text but for those paths"
    (String.length raw > String.length (read (paper.point // "vm.json")) && P.json_equal (Obj (P.comparable stored)) (Obj (P.comparable (match parse_json raw with Obj f -> f | _ -> []))));
  let point = paper.sensitivity // "Q20" in
  let second = P.install ~root ~point:"T" (point_sources paper) point in
  expect "a sensitivity point is installed" (second.P.code = 0 && status second = "INSTALLED" && dot_entries paper.sensitivity = []);
  expect_lines "the entries of a sensitivity point" ~want:[ "T.machine"; "T.sysprog"; "compile.report.json"; "inputs.ref.json"; "vm.json" ]
    (List.sort compare (Array.to_list (Sys.readdir point)));
  expect "the installed points pass" ((P.verify ~root point).P.code = 0 && (P.verify ~root ~paper:true paper.point).P.code = 0);
  (* refused installs change nothing *)
  let refused label ?(folder = paper.home) want run =
    let before = snapshot folder in
    let outcome : P.outcome = run () in
    expect (label ^ ": exit 1, on the error channel") (outcome.P.code = 1 && outcome.P.out = "" && status outcome = "NOT_INSTALLED");
    expect_lines (label ^ ": the errors") ~want (list_of (printed outcome) "errors");
    expect (label ^ ": nothing changed") (snapshot folder = before) in
  let fresh = paper.sensitivity // "Q24" in
  let good = point_sources ~qubits:"24" paper in
  refused "a listing without a verdict" [ "give --listing and --vm-json together (a refused compile has neither)" ]
    (fun () -> P.install ~root ~point:"T" { good with P.vm_json = None } fresh);
  refused "a point that is installed" [ point ^ " exists: a point folder is installed once; remove it to reinstall" ]
    (fun () -> P.install ~root ~point:"T" good point);
  let refusal = root // "scratch" // "refusal.vm.json" in
  write refusal (P.json_line (Obj (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") (fields (Option.get good.P.vm_json))))));
  refused "a refusal of the VM without --accept-refusal"
    [ "the verdict is ERROR CAPACITY, not RESOURCE_VALIDATED: a refused point is installed only with --accept-refusal, and is then recorded as refused in the index of the points" ]
    (fun () -> P.install ~root ~point:"T" { good with P.vm_json = Some refusal } fresh);
  refused "a refused compile without --accept-refusal"
    [ "the verdict is REFUSED, not RESOURCE_VALIDATED: a refused point is installed only with --accept-refusal, and is then recorded as refused in the index of the points" ]
    (fun () -> P.install ~root ~point:"T" { good with P.listing = None; vm_json = None } fresh);
  refused "a verdict file that is not there"
    [ "the verdict is None, not RESOURCE_VALIDATED: a refused point is installed only with --accept-refusal, and is then recorded as refused in the index of the points" ]
    (fun () -> P.install ~root ~point:"T" { good with P.vm_json = Some (root // "scratch" // "none.json") } fresh);
  refused "the paper point's machine" [ "the machine equals the paper point's: the point changes nothing" ]
    (fun () -> P.install ~root ~point:"T" (point_sources ~qubits:"16" paper) fresh);
  refused "the machine of another point" [ "the machine equals the machine of the point Q20" ]
    (fun () -> P.install ~root ~point:"T" (point_sources ~qubits:"20" paper) fresh);
  let astray = paper.home // "Resource" // "Points" // "Q24" in
  refused "a name that is a path" [ "--name ../Q20/T: the name of the point's machine file and stage folder, not a path" ]
    (fun () -> P.install ~root ~point:"../Q20/T" good fresh);
  refused "a point that is not under Sensitivity" [ astray ^ ": a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>" ]
    (fun () -> P.install ~root ~point:"T" good astray);
  (let bare = new_paper () in
   refused "a sensitivity point before the paper point" ~folder:bare.home
     [ Printf.sprintf "no paper point (PaperPoint under %s): sensitivity points are variations of an installed paper point" (bare.home // "Resource" // "Reports") ]
     (fun () -> P.install ~root ~point:"T" (point_sources bare) (bare.sensitivity // "Q20")));
  let wrong_report = root // "scratch" // "wrong.report.json" in
  write wrong_report (P.json_line (Obj (set "listing_md5" (Str "0") (fields good.P.compile_report))));
  refused "a report of another listing"
    [ "compile.report.json \"listing_md5\" is 0; computed from the folder: " ^ P.md5 (listing "24") ]
    (fun () -> P.install ~root ~point:"T" { good with P.compile_report = wrong_report } fresh);
  let outside = Filename.get_temp_dir_name () // Printf.sprintf "machine_point_tests_%d.inputs" (Unix.getpid ()) in
  write outside "";
  refused "inputs outside the repository" [ Printf.sprintf "%s: not below the repository root %s" outside root ]
    (fun () -> P.install ~root ~point:"T" { good with P.inputs = outside } fresh);
  Sys.remove outside;
  refused "a listing that is no program stage" [ good.P.compile_report ^ ": a listing is a program stage NAME.prog|.qppm|.qec|.sysprog" ]
    (fun () -> P.install ~root ~point:"T" { good with P.listing = Some good.P.compile_report } fresh);
  let commented = root // "scratch" // "commented.sysprog" in
  write commented (listing "24" ^ "# a note\n");
  refused "a listing with a comment" [ "layout machine: the text holds a `#`; a stage in this layout has no comments" ]
    (fun () -> P.install ~root ~point:"T" { good with P.listing = Some commented } fresh);
  refused "a paper point over an installed one, without --replace" [ paper.point ^ " exists: give --replace to install a new paper point over it" ]
    (fun () -> P.install_paper ~root ~stage:paper.stage (paper_sources paper) paper.point);
  refused "a stage that is no program stage" [ paper.home // "X.txt: a stage folder is named NAME.prog|.qppm|.qec|.sysprog" ]
    (fun () -> P.install_paper ~root ~stage:(paper.home // "X.txt") ~replace:true (paper_sources paper) paper.point);
  refused "a refused paper point without --accept-refusal" [ "the verdict is ERROR CAPACITY, not RESOURCE_VALIDATED: a refused paper point is installed only with --accept-refusal" ]
    (fun () -> P.install_paper ~root ~stage:paper.stage ~replace:true { (paper_sources paper) with P.vm_json = Some refusal } paper.point);
  refused "a paper point whose verdict is of another machine"
    [ "vm.json: provenance.listing_md5 is " ^ P.md5 (listing "24") ^ "; computed from the folder: " ^ P.md5 (listing "16")
    ; "vm.json: provenance.machine_md5 is " ^ P.md5 (machine_text "24") ^ "; computed from the folder: " ^ P.md5 (machine_text "16")
    ; "vm.json: machine echo qubits is (24, 'total'), the machine member has (16, 'total')" ]
    (fun () -> P.install_paper ~root ~stage:paper.stage ~replace:true { (paper_sources paper) with P.vm_json = good.P.vm_json } paper.point);
  (let other = new_paper () in
   put other.stage "a file";
   refused "a stage that is a file" ~folder:other.home [ other.stage ^ ": exists and is not a stage folder of its own" ]
     (fun () -> P.install_paper ~root ~stage:other.stage (paper_sources other) other.point));
  (* a refusal is installed when it is accepted, and passes when it is recorded *)
  let accepted = P.install ~root ~point:"T" { good with P.vm_json = Some refusal; accept_refusal = true } fresh in
  expect "a refusal of the VM, accepted" (accepted.P.code = 0 && status accepted = "INSTALLED_NOT_VALIDATED" && text_of (printed accepted) "verdict" = "ERROR CAPACITY");
  expect_text "an accepted refusal is announced" ~want:(Printf.sprintf "NOT VALIDATED: %s holds the verdict ERROR CAPACITY; record it in the index of the points\n" fresh) accepted.P.err;
  expect "an accepted refusal passes when it is recorded, and only then"
    ((P.verify ~root ~recorded:"ERROR CAPACITY" fresh).P.code = 0 && (P.verify ~root fresh).P.code = 1);
  (let w = world Refused in
   expect_lines "the entries of a refused compile" ~want:[ "T.machine"; "compile.report.json"; "inputs.ref.json" ] (List.sort compare (Array.to_list (Sys.readdir w.folder)));
   expect "a refused compile passes when it is recorded, and only then" ((P.verify ~root ~recorded:"REFUSED" w.folder).P.code = 0 && (P.verify ~root w.folder).P.code = 1));
  (* a paper point replaced *)
  let replaced = P.install_paper ~root ~stage:paper.stage ~replace:true (paper_sources ~listing:second_listing paper) paper.point in
  expect "a paper point is replaced" (replaced.P.code = 0 && status replaced = "INSTALLED");
  expect_text "the listing is the new one" ~want:second_listing (Artifact_io.read_file paper.stage);
  expect "nothing is left beside the replaced folders" (dot_entries paper.home = [] && dot_entries (Filename.dirname paper.point) = []);
  expect "the replaced point passes" ((P.verify ~root ~paper:true paper.point).P.code = 0);
  (* a move that fails: everything is put back *)
  let stage_name = paper.name ^ ".sysprog" in
  let first_listing = paper_sources paper in
  List.iter
    (fun count ->
       let before = snapshot paper.home in
       at_move count break;
       let outcome = P.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point in
       open_gates ();
       expect (Printf.sprintf "move %d of a replacement fails: not installed" count) (outcome.P.code = 1 && status outcome = "NOT_INSTALLED");
       expect (Printf.sprintf "move %d of a replacement fails: everything is put back" count) (snapshot paper.home = before))
    [ 1; 2; 3; 4 ];
  List.iter
    (fun count ->
       let fresh_paper = new_paper () in
       let before = snapshot fresh_paper.home in
       at_move count break;
       let outcome = P.install_paper ~root ~stage:fresh_paper.stage (paper_sources fresh_paper) fresh_paper.point in
       open_gates ();
       expect (Printf.sprintf "move %d of a first install fails: not installed, nothing left" count) (outcome.P.code = 1 && snapshot fresh_paper.home = before))
    [ 1; 2 ];
  (let before = snapshot paper.home in
   at_move 4 (fun src dst -> P.move src dst; write (dst // "vm.json") "{}");
   let outcome = P.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point in
   open_gates ();
   expect "the check after the swap fails: not installed"
     (outcome.P.code = 1 && List.mem "vm.json: no \"provenance\" block: not the output of a VM run with --require-specs" (list_of (printed outcome) "errors"));
   expect "the check after the swap fails: everything is put back" (snapshot paper.home = before));
  (let before = snapshot paper.sensitivity in
   at_move 1 break;
   let outcome = P.install ~root ~point:"T" (point_sources ~qubits:"28" paper) (paper.sensitivity // "Q28") in
   open_gates ();
   expect "the move of a sensitivity point fails: not installed, nothing left" (outcome.P.code = 1 && snapshot paper.sensitivity = before));
  (* a run killed at every step, and recovered *)
  let rolling_back = "the swap was interrupted: rolling back to the folders that were installed before" in
  let staged_point = "removed .PaperPoint.installing (staged point folder)" in
  let staged_listing = Printf.sprintf "removed .%s.installing (staged listing)" stage_name in
  let listing_back = [ Printf.sprintf "removed %s (the new listing)" stage_name; Printf.sprintf "moved .%s.replaced back to %s" stage_name stage_name ] in
  List.iter
    (fun (count, actions) ->
       let before = snapshot paper.home in
       at_move count kill;
       expect (Printf.sprintf "a replacement killed at move %d" count)
         (killed (fun () -> P.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point));
       expect (Printf.sprintf "killed at move %d: dot-folders are left" count) (snapshot paper.home <> before);
       let recovered = P.recover ~root ~stage:paper.stage paper.point in
       expect (Printf.sprintf "killed at move %d: recovered" count) (recovered.P.code = 0 && status recovered = "RECOVERED");
       expect_lines (Printf.sprintf "killed at move %d: what the recovery did" count) ~want:actions (list_of (printed recovered) "actions");
       expect (Printf.sprintf "killed at move %d: the folders installed before are back" count) (snapshot paper.home = before))
    [ 1, [ rolling_back; staged_point; staged_listing ]
    ; 2, [ rolling_back; Printf.sprintf "moved .%s.replaced back to %s" stage_name stage_name; staged_point; staged_listing ]
    ; 3, (rolling_back :: listing_back) @ [ staged_point; staged_listing ]
    ; 4, (rolling_back :: "moved .PaperPoint.replaced back to PaperPoint" :: listing_back) @ [ staged_point; staged_listing ] ];
  List.iter
    (fun (count, actions) ->
       let fresh_paper = new_paper () in
       let before = snapshot fresh_paper.home in
       at_move count kill;
       expect (Printf.sprintf "a first install killed at move %d" count)
         (killed (fun () -> P.install_paper ~root ~stage:fresh_paper.stage (paper_sources fresh_paper) fresh_paper.point));
       let recovered = P.recover ~root ~stage:fresh_paper.stage fresh_paper.point in
       expect_lines (Printf.sprintf "a first install killed at move %d: what the recovery did" count) ~want:(actions fresh_paper) (list_of (printed recovered) "actions");
       (* but the folder Reports, which the killed run made for the point *)
       expect (Printf.sprintf "a first install killed at move %d: nothing is left" count)
         (List.filter (fun entry -> entry <> ("Resource/Reports/", "folder")) (snapshot fresh_paper.home) = before))
    [ 1, (fun p -> [ rolling_back; staged_point; Printf.sprintf "removed .%s.sysprog.installing (staged listing)" p.name ])
    ; 2, (fun p ->
          [ rolling_back; Printf.sprintf "removed %s.sysprog (the new listing; there was none before)" p.name; staged_point
          ; Printf.sprintf "removed .%s.sysprog.installing (staged listing)" p.name ]) ];
  (* killed after the swap: the install is completed *)
  let home_dots () = List.sort compare (dot_entries paper.home @ dot_entries (Filename.dirname paper.point)) in
  let all_dots = List.sort compare [ ".PaperPoint.replaced"; "." ^ stage_name ^ ".installing"; "." ^ stage_name ^ ".replaced" ] in
  P.remove_gate := (fun _ -> raise Killed);
  let was_killed = match P.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point with _ -> false | exception Killed -> true in
  P.remove_gate := P.remove_folder;
  expect "a replacement killed after the swap" was_killed;
  expect_lines "killed after the swap: the marker and the replaced folders are left" ~want:all_dots (home_dots ());
  expect "killed after the swap: the marker" (Sys.file_exists (paper.home // ("." ^ stage_name ^ ".installing") // "SWAPPING"));
  let completed = P.recover ~root ~stage:paper.stage paper.point in
  expect_lines "killed after the swap: what the recovery did"
    ~want:
      [ "the swap was complete and the installed point passes its check: completing the install"
      ; Printf.sprintf "removed .%s.replaced (the replaced listing)" stage_name
      ; "removed .PaperPoint.replaced (the replaced point folder)"
      ; Printf.sprintf "removed .%s.installing (empty staging folder)" stage_name ]
    (list_of (printed completed) "actions");
  expect_text "killed after the swap: the new listing is installed" ~want:(listing "16") (Artifact_io.read_file paper.stage);
  expect "killed after the swap: nothing is left, and the point passes" (home_dots () = [] && (P.verify ~root ~paper:true paper.point).P.code = 0);
  expect_text "nothing to recover" ~want:"{\n  \"status\": \"NOTHING_TO_RECOVER\",\n  \"actions\": []\n}\n" (P.recover ~root ~stage:paper.stage paper.point).P.out;
  (* the next install recovers first *)
  at_move 3 kill;
  expect "a replacement killed at move 3" (killed (fun () -> P.install_paper ~root ~stage:paper.stage ~replace:true (paper_sources ~listing:second_listing paper) paper.point));
  let next = P.install_paper ~root ~stage:paper.stage ~replace:true (paper_sources ~listing:second_listing paper) paper.point in
  expect "the next install recovers first and installs" (next.P.code = 0 && status next = "INSTALLED" && home_dots () = []);
  expect_lines "the next install says what it recovered" ~want:((rolling_back :: listing_back) @ [ staged_point; staged_listing ]) (list_of (printed next) "recovered_first");
  expect_text "the next install installed its listing" ~want:second_listing (Artifact_io.read_file paper.stage);
  (* killed before the marker: nothing was moved *)
  let before = snapshot paper.home in
  copy paper.stage (paper.home // ("." ^ stage_name ^ ".installing") // stage_name);
  copy paper.point (Filename.dirname paper.point // ".PaperPoint.installing");
  let early = P.recover ~root ~stage:paper.stage paper.point in
  expect_lines "killed before the marker: what the recovery did"
    ~want:
      [ Printf.sprintf "removed .%s.installing (staged listing; the swap had not begun)" stage_name
      ; "removed .PaperPoint.installing (staged point folder; the swap had not begun)" ]
    (list_of (printed early) "actions");
  expect "killed before the marker: the installed folders are untouched" (snapshot paper.home = before);
  (* a state no interrupted run leaves *)
  let old_stage = paper.home // ("." ^ stage_name ^ ".replaced") in
  copy paper.stage old_stage;
  let before = snapshot paper.home in
  let strange = P.recover ~root ~stage:paper.stage paper.point in
  expect "a replaced folder without a marker: not recovered" (strange.P.code = 1 && strange.P.out = "" && status strange = "NOT_RECOVERED");
  expect_lines "a replaced folder without a marker: the error"
    ~want:
      [ Printf.sprintf "%s exists without the marker %s: not a state an interrupted install leaves; inspect it" old_stage
          (paper.home // ("." ^ stage_name ^ ".installing") // "SWAPPING") ]
    (list_of (printed strange) "errors");
  expect "a replaced folder without a marker: nothing changed" (snapshot paper.home = before);
  let blocked = P.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point in
  expect "an install does not run over such a state" (blocked.P.code = 1 && status blocked = "NOT_INSTALLED" && snapshot paper.home = before);
  remove old_stage;
  (* the swap complete, the installed point damaged: nothing is removed *)
  P.remove_gate := (fun _ -> raise Killed);
  ignore (killed (fun () -> P.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point));
  P.remove_gate := P.remove_folder;
  let kept_verdict = read (paper.point // "vm.json") in
  edit_json (paper.point // "vm.json") (set "full_resource_validation" (Bool false));
  let before = snapshot paper.home in
  let damaged = P.recover ~root ~stage:paper.stage paper.point in
  expect_lines "the swap complete, the point failing its check: not recovered"
    ~want:
      [ Printf.sprintf
          "both new folders are in place but the point does not pass its check (vm.json: \"full_resource_validation\" is not true); the replaced folders are .%s.replaced and .PaperPoint.replaced; nothing was changed"
          stage_name ]
    (list_of (printed damaged) "errors");
  expect "the swap complete, the point failing its check: nothing changed" (damaged.P.code = 1 && snapshot paper.home = before);
  write (paper.point // "vm.json") kept_verdict;
  expect "the point repaired: the install is completed" ((P.recover ~root ~stage:paper.stage paper.point).P.code = 0 && home_dots () = []);
  (* a leftover: the old folder cannot be removed *)
  P.remove_gate := (fun path -> if Filename.check_suffix path ".replaced" then Some (path ^ ": in use") else P.remove_folder path);
  let leftover = P.install_paper ~root ~stage:paper.stage ~replace:true (paper_sources ~listing:second_listing paper) paper.point in
  P.remove_gate := P.remove_folder;
  let old_point = Filename.dirname paper.point // ".PaperPoint.replaced" in
  expect "a leftover: exit 3, installed" (leftover.P.code = 3 && status leftover = "INSTALLED_WITH_LEFTOVER");
  expect_lines "a leftover: what remains" ~want:[ old_stage ^ ": in use"; old_point ^ ": in use" ] (list_of (printed leftover) "leftover");
  expect_text "a leftover is announced"
    ~want:
      (Printf.sprintf "INSTALLED, WITH LEFTOVER: the new folders are in place; remove by hand or run `recover`: %s\n"
         (P.quoted_list [ old_stage ^ ": in use"; old_point ^ ": in use" ]))
    leftover.P.err;
  expect_lines "a leftover: the marker stays with the replaced folders" ~want:all_dots (home_dots ());
  expect "a leftover: the new point is installed and passes"
    (Artifact_io.read_file paper.stage = second_listing && (P.verify ~root ~paper:true paper.point).P.code = 0);
  expect "a leftover: `recover` finishes the tidying" ((P.recover ~root ~stage:paper.stage paper.point).P.code = 0 && home_dots () = []);
  (* an interrupted install of a sensitivity point: its staging folder was never installed *)
  let staging = paper.sensitivity // ".Q32.installing" in
  copy point staging;
  expect_text "a staging folder of a sensitivity point is removed"
    ~want:"{\n  \"status\": \"RECOVERED\",\n  \"actions\": [\n    \"removed .Q32.installing (an interrupted install; nothing had been installed)\"\n  ]\n}\n"
    (P.recover ~root (paper.sensitivity // "Q32")).P.out;
  copy point staging;
  let after = P.install ~root ~point:"T" (point_sources ~qubits:"32" paper) (paper.sensitivity // "Q32") in
  expect "the next install of the point recovers first"
    (after.P.code = 0 && list_of (printed after) "recovered_first" = [ "removed .Q32.installing (an interrupted install; nothing had been installed)" ]
     && dot_entries paper.sensitivity = [])

(* ── 4. level 3 ────────────────────────────────────────────────────────────────────────────── *)

let rerun_tests () =
  let w = world Sensitivity in
  let again = P.verify ~root ~vm_exe:vm w.folder in
  let said = printed again in
  expect "the VM run again prints the stored verdict" (again.P.code = 0 && text_of said "status" = "PASS");
  expect_text "level 3 is named" ~want:"the VM was run again and printed the stored verdict (level 3)" (text_of said "evidence");
  expect_text "the binary that ran" ~want:(P.sha1 (read vm)) (text_of said "vm_binary_sha1");
  expect_lines "what the VM was given" ~want:[ "T.sysprog"; "--json"; "--require-specs"; "--machine"; "T.machine"; "--inputs"; "execution.inputs" ] (list_of said "vm_arguments");
  expect "the VM's exit status" (P.get said "vm_exit" = Some (Num "0"));
  expect "a paper point run again" ((P.verify ~root ~paper:true ~vm_exe:vm w.paper.point).P.code = 0);
  (* a stored verdict the VM does not print: levels 1 and 2 cannot see it *)
  edit_json w.verdict (set "runtime_upper_bound_ns" (Num "99"));
  expect "a changed figure passes levels 1 and 2" ((P.verify ~root w.folder).P.code = 0);
  let changed = P.verify ~root ~vm_exe:vm w.folder in
  expect_lines "a changed figure fails level 3" ~want:[ "vm.json is not what the VM prints now (1 fields differ: runtime_upper_bound_ns: stored 99, fresh 100)" ]
    (list_of (printed changed) "errors");
  expect_text "a failed level 3 is named" ~want:"the VM run did NOT reproduce the stored verdict" (text_of (printed changed) "evidence");
  expect "a failed level 3: exit 1" (changed.P.code = 1);
  edit_json w.verdict (set "runtime_upper_bound_ns" (Num "100"));
  let option = P.verify ~root ~vm_exe:vm ~vm_args:[ "--exact-footprints" ] w.folder in
  expect "an option of the VM is passed on, and its verdict is another"
    (option.P.code = 1 && List.mem "--exact-footprints" (list_of (printed option) "vm_arguments")
     && contains (String.concat "" (list_of (printed option) "errors")) "provenance: stored");
  (* a program that replays the stored verdict *)
  let log = root // "scratch" // "replay.log" in
  Unix.putenv "POINT_TEST_REPLAY" w.verdict;
  Unix.putenv "POINT_TEST_LOG" log;
  Unix.putenv "FORMALRV_POINT_TEST" "1";
  Unix.putenv "V44_POINT_TEST" "1";
  Unix.putenv "formalrv_point_test_lower" "1";
  Unix.putenv "POINT_TEST_KEPT" "1";
  let errors, info = P.rerun ~root w.folder replaying in
  let stored = inside "provenance" (fields w.verdict) in
  expect "a replayed verdict fails the fresh listing"
    (match errors with
     | [ listing; machine ] ->
       String.starts_with ~prefix:("answer of the executable to a fresh listing: provenance.listing_md5 is " ^ text_of stored "listing_md5" ^ "; computed from the folder: ") listing
       && String.starts_with ~prefix:("answer of the executable to a fresh listing: provenance.machine_md5 is " ^ text_of stored "machine_md5" ^ "; computed from the folder: ") machine
     | _ -> false);
  expect "the folder is not run on after a failed answer" (P.get info "vm_exit" = None && P.get info "vm_binary_sha1" = Some (Str (P.sha1 (read replaying))));
  let logged = String.split_on_char '\n' (read log) in
  let variables = List.filter_map (fun line -> if String.starts_with ~prefix:"env " line then Some (String.uppercase_ascii line) else None) logged in
  expect "the VM's own variables are taken out of its environment"
    (List.exists (fun v -> String.starts_with ~prefix:"ENV POINT_TEST_KEPT=" v) variables
     && not (List.exists (fun v -> String.starts_with ~prefix:"ENV FORMALRV_" v || String.starts_with ~prefix:"ENV V44_" v) variables));
  expect "what the fresh listing is run with"
    (match List.filter_map (fun line -> if String.starts_with ~prefix:"arg " line then Some (String.sub line 4 (String.length line - 4)) else None) logged with
     | [ _; "c.sysprog"; "--json"; "--require-specs"; "--machine"; machine; "--inputs"; inputs ] ->
       Filename.basename machine = "c.machine" && Filename.basename inputs = "c.inputs" && not (Filename.is_relative machine)
     | _ -> false);
  Unix.putenv "POINT_TEST_REPLAY" "";
  Unix.putenv "POINT_TEST_LOG" "";
  expect_lines "a program that prints nothing" ~want:[ "the executable printed no JSON object for a fresh listing (exit 0): not the VM" ] (fst (P.rerun ~root w.folder replaying));
  (* what is not run *)
  expect_lines "no such executable" ~want:[ (root // "scratch" // "no_vm.exe") ^ ": no such VM executable" ] (fst (P.rerun ~root w.folder (root // "scratch" // "no_vm.exe")));
  put (root // "scratch" // "vm.PY") "print('{}')\n";
  expect_lines "a script" ~want:[ (root // "scratch" // "vm.PY") ^ ": a script is not the VM; give the binary built from ftq_vm/ocaml/resource_vm.ml" ]
    (fst (P.rerun ~root w.folder (root // "scratch" // "vm.PY")));
  put (root // "scratch" // "no_program.bin") "not a program\n";
  put (root // "scratch" // "vm.exe") "@echo off\r\necho {}\r\n";
  expect_lines "a script under the name of a program"
    ~want:[ (root // "scratch" // "vm.exe") ^ ": a script is not the VM; give the binary built from ftq_vm/ocaml/resource_vm.ml" ]
    (fst (P.rerun ~root w.folder (root // "scratch" // "vm.exe")));
  (* a field the VM does not print, null in the stored verdict: no field differs by name, and the verdict is not the VM's *)
  edit w.verdict (fun text -> replace ~old:"{" ~by:"{\"reviewed_by\": null, " (String.sub text 0 1) ^ String.sub text 1 (String.length text - 1));
  expect "a null field more passes levels 1 and 2" ((P.verify ~root w.folder).P.code = 0);
  expect_lines "a null field more fails level 3" ~want:[ "vm.json is not what the VM prints now (0 fields differ: )" ] (fst (P.rerun ~root w.folder vm));
  edit w.verdict (replace ~old:"\"reviewed_by\": null, " ~by:"");
  expect "the verdict without it passes level 3 again" (fst (P.rerun ~root w.folder vm) = []);
  (* the variables a stored verdict records: given to the run, and compared *)
  let as_made = read w.verdict in
  let record others = edit_json w.verdict (set_in "provenance" "environment" (Obj [ "memory", Arr []; "other", P.strings others ])) in
  record [ "FORMALRV_VM_STRUCTURE_LIMIT=4000000000" ];
  expect "a recorded variable passes levels 1 and 2" ((P.verify ~root w.folder).P.code = 0);
  let errors, info = P.rerun ~root w.folder vm in
  expect "a verdict that records a variable of the VM is run again with it"
    (errors = [] && P.get info "vm_variables" = Some (P.strings [ "FORMALRV_VM_STRUCTURE_LIMIT=4000000000" ])
     && P.get info "vm_variables_not_given" = Some (P.strings []) && P.get info "vm_exit" = Some (Num "0"));
  let said = printed (P.verify ~root ~vm_exe:vm w.folder) in
  expect_lines "the variables the run was given are printed" ~want:[ "FORMALRV_VM_STRUCTURE_LIMIT=4000000000" ] (list_of said "vm_variables");
  record [];
  expect "a verdict that records none is run with none" (let errors, info = P.rerun ~root w.folder vm in errors = [] && P.get info "vm_variables" = Some (P.strings []));
  record [ "FORMALRV_VM_NOT_READ_BY_THE_VM=1" ];
  expect "a recorded variable the VM does not read fails level 3: the VM does not record it"
    (match P.rerun ~root w.folder vm with
     | [ error ], info -> contains error "vm.json is not what the VM prints now (1 fields differ: provenance: stored" && P.get info "vm_exit" = Some (Num "0")
     | _ -> false);
  record [ "FORMALRV_VM_MEASURE=set" ];
  expect "a variable recorded as a path is not given, and the verdict is compared without it"
    (let errors, info = P.rerun ~root w.folder vm in
     errors = [] && P.get info "vm_variables" = Some (P.strings []) && P.get info "vm_variables_not_given" = Some (P.strings [ "FORMALRV_VM_MEASURE" ]));
  List.iter
    (fun (label, others, want) ->
       record others;
       let errors, info = P.rerun ~root w.folder vm in
       expect_lines label ~want:[ want ] errors;
       expect (label ^ ": nothing is run") (P.get info "vm_exit" = None))
    [ "a recorded name that is no variable of the VM", [ "LD_PRELOAD=x" ], "vm.json records the variable LD_PRELOAD, which is not a variable of the VM: nothing is run"
    ; "a recorded name in small letters", [ "FORMALRV_VM_diag=1" ], "vm.json records the variable FORMALRV_VM_diag, which is not a variable of the VM: nothing is run"
    ; "a test hook of the VM", [ "FORMALRV_VM_TEST_CHILD_FAIL=io" ], "vm.json was made under the test hook FORMALRV_VM_TEST_CHILD_FAIL: nothing is run"
    ; "a value that is not a plain word", [ "FORMALRV_VM_DIAG=a b" ], "vm.json records FORMALRV_VM_DIAG with a value that is not a plain word: nothing is run"
    ; "a variable without a value", [ "FORMALRV_VM_DIAG" ], "vm.json records FORMALRV_VM_DIAG with a value that is not a plain word: nothing is run"
    ; "a variable recorded twice", [ "FORMALRV_VM_SUM_TERMS=5"; "FORMALRV_VM_SUM_TERMS=6" ], "vm.json records the variable FORMALRV_VM_SUM_TERMS twice: nothing is run" ];
  put w.verdict as_made;
  expect "the verdict as the VM made it passes level 3" (fst (P.rerun ~root w.folder vm) = []);
  expect "path strings are left out of the comparison, a gadget named path is not"
    (P.comparable
       [ "cpu_seconds", Num "1"; "source", Str "s"; "machine_input", Obj [ "path", Str "x"; "md5", Str "m" ]
       ; "contracts", Obj [ "path", Obj [ "instances", Num "1" ] ]; "path", Num "5" ]
     = [ "machine_input", Obj [ "md5", Str "m" ]; "contracts", Obj [ "path", Obj [ "instances", Num "1" ] ]; "path", Num "5" ]);
  let refused = world Refused in
  expect_lines "a refused compile has nothing to run" ~want:[ "nothing to run: the point has no listing" ] (fst (P.rerun ~root refused.folder vm));
  let failing = P.verify ~root ~vm_exe:vm ~recorded:"ERROR CAPACITY" w.folder in
  expect "a point that fails levels 1 and 2 is not run"
    (failing.P.code = 1 && P.get (printed failing) "vm_binary_sha1" = None && contains (text_of (printed failing) "evidence") "levels 1 and 2")

(* ── 5. the executable ─────────────────────────────────────────────────────────────────────── *)

let call_tool arguments =
  let out = root // "scratch" // "tool.out" and err = root // "scratch" // "tool.err" in
  let code = Sys.command (Filename.quote_command tool ~stdout:out ~stderr:err arguments) in
  (code, read out, read err)

let said text = match parse_json text with Obj f -> f | _ -> [] | exception Bad _ -> []

let tool_tests () =
  let paper = new_paper () in
  let sources = paper_sources paper in
  let paper_install =
    [ "install-paper"; paper.point; "--stage"; paper.stage; "--machine=" ^ sources.P.machine; "--inputs"; sources.P.inputs; "--listing"
    ; Option.get sources.P.listing; "--compile-report"; sources.P.compile_report; "--vm-json"; Option.get sources.P.vm_json ] in
  let code, out, err = call_tool paper_install in
  expect "install-paper without --root: exit 2, nothing written"
    (code = 2 && out = "" && contains err "the following arguments are required: --root" && not (Sys.file_exists paper.point));
  let code, out, err = call_tool (paper_install @ [ "--root"; root ]) in
  expect "install-paper: exit 0" (code = 0 && text_of (said out) "status" = "INSTALLED" && err = "");
  let point = paper.sensitivity // "Q20" in
  let sources = point_sources paper in
  let install =
    [ "install"; point; "--name"; "T"; "--machine"; sources.P.machine; "--inputs"; sources.P.inputs; "--listing"; Option.get sources.P.listing
    ; "--compile-report"; sources.P.compile_report; "--vm-json"; Option.get sources.P.vm_json; "--root"; root ] in
  let code, out, _ = call_tool install in
  expect "install: exit 0" (code = 0 && text_of (said out) "status" = "INSTALLED" && text_of (said out) "folder" = point);
  let code, out, err = call_tool install in
  expect "install over an installed point: exit 1, on the error channel" (code = 1 && out = "" && text_of (said err) "status" = "NOT_INSTALLED");
  let code, out, _ = call_tool [ "verify"; point; "--root"; root ] in
  expect "verify: exit 0" (code = 0 && text_of (said out) "status" = "PASS" && text_of (said out) "verdict" = "RESOURCE_VALIDATED" && text_of (said out) "folder" = point);
  let code, out, _ = call_tool [ "verify"; point; "--recorded"; "ERROR CAPACITY"; "--root"; root ] in
  expect "verify of a point recorded otherwise: exit 1"
    (code = 1 && text_of (said out) "status" = "FAIL" && text_of (said out) "verdict" = "ERROR CAPACITY"
     && list_of (said out) "errors" = [ "verdict RESOURCE_VALIDATED, recorded ERROR CAPACITY" ]);
  let code, out, _ = call_tool [ "verify"; paper.point; "--paper"; "--rerun"; vm; "--root=" ^ root ] in
  expect "verify --paper --rerun: exit 0" (code = 0 && contains (text_of (said out) "evidence") "level 3");
  let code, out, _ = call_tool [ "verify"; point; "--rerun"; vm; "--vm-arg=--exact-footprints"; "--root"; root ] in
  expect "verify --rerun --vm-arg: the option reaches the VM" (code = 1 && List.mem "--exact-footprints" (list_of (said out) "vm_arguments"));
  let code, out, _ = call_tool [ "recover"; paper.point; "--stage"; paper.stage; "--root"; root ] in
  expect "recover: exit 0" (code = 0 && text_of (said out) "status" = "NOTHING_TO_RECOVER");
  make_folders (paper.home // ("." ^ paper.name ^ ".sysprog.replaced"));
  let code, out, err = call_tool [ "recover"; paper.point; "--stage"; paper.stage; "--root"; root ] in
  expect "recover of a state it does not know: exit 1, on the error channel" (code = 1 && out = "" && text_of (said err) "status" = "NOT_RECOVERED");
  remove (paper.home // ("." ^ paper.name ^ ".sysprog.replaced"));
  List.iter
    (fun (label, arguments, message) ->
       let code, out, err = call_tool arguments in
       expect ("a command line the tool does not read: " ^ label) (code = 2 && out = "" && contains err "usage: point_folder install" && contains err message))
    [ "no command", [], "give a command"
    ; "an unknown command", [ "check"; point ], "give a command"
    ; "an unknown option", [ "verify"; point; "--fast" ], "unrecognized arguments: --fast"
    ; "an option without its value", [ "verify"; point; "--recorded" ], "argument --recorded: expected one argument"
    ; "two folders", [ "verify"; point; point ], "give one DIR"
    ; "install without a name", [ "install"; point; "--machine"; "m"; "--inputs"; "i"; "--compile-report"; "r" ], "the following arguments are required: --name"
    ; "install-paper without a verdict", [ "install-paper"; point; "--machine"; "m"; "--inputs"; "i"; "--compile-report"; "r"; "--stage"; "s"; "--listing"; "l" ],
      "the following arguments are required: --vm-json" ];
  let code, out, _ = call_tool [ "verify"; point ^ "/./"; "--root"; root ] in
  expect "a folder written with idle steps" (code = 0 && text_of (said out) "folder" = point);
  if Sys.win32 then begin
    (* a file another program holds: the point has that defect, and the answer is still the JSON object *)
    let held = Unix.openfile (point // "T.machine") [ Unix.O_RDWR ] 0 in
    Unix.lockf held Unix.F_LOCK 0;
    let code, out, _ = call_tool [ "facts"; point; "--root"; root ] in
    let verify_code, verify_out, _ = call_tool [ "verify"; point; "--root"; root ] in
    Unix.lockf held Unix.F_ULOCK 0;
    Unix.close held;
    expect "facts of a point with a file it cannot read: exit 0, the defect"
      (code = 0 && (match list_of (said out) "errors" with [ only ] -> String.starts_with ~prefix:"the point could not be read: " only | _ -> false));
    expect "verify of a point with a file it cannot read: exit 1, FAIL" (verify_code = 1 && text_of (said verify_out) "status" = "FAIL")
  end;
  let code, out, err = call_tool [ "verify"; "--help" ] in
  expect "--help: the usage, exit 0" (code = 0 && err = "" && contains out "usage: point_folder install" && contains out "exit status: 0 installed");
  (* no default root: a point is judged against the repository the caller names, not the one holding it *)
  let code, out, err = call_tool [ "verify"; point ] in
  expect "verify without --root: exit 2" (code = 2 && out = "" && contains err "the following arguments are required: --root");
  let code, _, err = call_tool [ "recover"; paper.point ] in
  expect "recover without --root: exit 2" (code = 2 && contains err "the following arguments are required: --root");
  (* what scripts/check_audit_layout.py reads *)
  let code, out, _ = call_tool [ "facts"; point; "--root"; root ] in
  expect_text "facts of a sensitivity point"
    ~want:
      (Printf.sprintf
         "{\n  \"folder\": %s,\n  \"errors\": [],\n  \"verdict_stored\": true,\n  \"rerun\": false,\n  \"machine_identity\": \"%s\",\n  \"listing\": null\n}\n"
         (P.json_string point)
         (P.md5 (P.machine_identity (machine_text "20"))))
    out;
  expect "facts: exit 0" (code = 0);
  let code, out, _ = call_tool [ "facts"; paper.point; "--paper"; "--recorded"; "ERROR CAPACITY"; "--rerun"; vm; "--root"; root ] in
  expect "facts of a paper point with a defect: exit 0, the defect, its listing, no run"
    (code = 0
     && list_of (said out) "errors" = [ "verdict RESOURCE_VALIDATED, recorded ERROR CAPACITY" ]
     && text_of (said out) "listing" = from_root paper.stage
     && P.get (said out) "rerun" = Some (Bool false)
     && text_of (said out) "machine_identity" = P.md5 (P.machine_identity (machine_text "16")));
  let _, out, _ = call_tool [ "facts"; point; "--rerun"; vm; "--root"; root ] in
  expect "facts --rerun: the VM is run on a point without a defect" (list_of (said out) "errors" = [] && P.get (said out) "rerun" = Some (Bool true));
  edit_json (point // "vm.json") (set "runtime_upper_bound_ns" (Num "99"));
  let _, out, _ = call_tool [ "facts"; point; "--rerun"; vm; "--root"; root ] in
  expect "facts --rerun: the defects of level 3"
    (list_of (said out) "errors" = [ "vm.json is not what the VM prints now (1 fields differ: runtime_upper_bound_ns: stored 99, fresh 100)" ]);
  let refused = world Refused in
  let _, out, _ = call_tool [ "facts"; refused.folder; "--recorded"; "REFUSED"; "--rerun"; vm; "--root"; root ] in
  expect "facts of a refused compile: no verdict stored, nothing run"
    (list_of (said out) "errors" = [] && P.get (said out) "verdict_stored" = Some (Bool false) && P.get (said out) "rerun" = Some (Bool false)
     && text_of (said out) "machine_identity" = P.md5 (P.machine_identity (machine_text "3")));
  let _, out, _ = call_tool [ "facts"; root // "nowhere"; "--root"; root ] in
  expect "facts of no folder" (list_of (said out) "errors" = [ (root // "nowhere") ^ ": no such folder" ] && P.get (said out) "machine_identity" = Some Null);
  let readme = paper.sensitivity // "README.md" in
  put readme "| point | machine | verdict |\n|---|---|---|\n| `Q20` | 20 qubits | `RESOURCE_VALIDATED` |\n| `Q3` | 3 qubits | `REFUSED` |\n";
  let code, out, _ = call_tool [ "index"; readme ] in
  expect_text "index" ~want:"{\n  \"Q20\": \"RESOURCE_VALIDATED\",\n  \"Q3\": \"REFUSED\"\n}\n" out;
  expect "index: exit 0" (code = 0);
  let _, out, _ = call_tool [ "index"; paper.sensitivity // "none.md" ] in
  expect_text "index of no file" ~want:"{}\n" out

let () =
  (try text_tests (); level_tests (); install_tests (); rerun_tests (); tool_tests () with e -> remove root; raise e);
  remove root;
  Printf.printf "machine points: %d checks, %d failures\n" !checks !failures;
  exit (if !failures = 0 then 0 else 1)
