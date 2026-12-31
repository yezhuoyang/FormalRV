(* What the tests of the point-folder tool share (../machine_point.ml, ../point_folder.ml).

   usage: TEST POINT_FOLDER VM RESOURCE_VM.ML SYMSUM.ML REPLAYING_PROGRAM

   A test builds a repository in a temporary folder (a lakefile.toml, the two VM sources, papers
   under FormalRV/Audit), compiles nothing, and takes every verdict from the built VM: a listing of
   two gadgets on a small machine, validated under `--require-specs --machine --inputs`.  Points are
   installed with the tool itself; a failing fixture is an installed point with one thing changed,
   and the test states every defect the check must then find, in order. *)

open Verdict_json
open Install_steps

let ( // ) = Point_paths.( // )
let absolute path = if Filename.is_relative path then Sys.getcwd () // path else path
let tool = absolute Sys.argv.(1)
let vm = absolute Sys.argv.(2)
let vm_source = absolute Sys.argv.(3)
let symsum_source = absolute Sys.argv.(4)
let replaying = absolute Sys.argv.(5)

(* The harness *)

let checks = ref 0
let failures = ref 0

let fail label detail =
  incr failures;
  Printf.printf "FAIL %s\n%s%!" label detail

let expect label ok =
  incr checks;
  if not ok then fail label ""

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

let put path text =
  make_folders (Filename.dirname path);
  write path text

let rec copy src dst =
  if Sys.is_directory src then (
    make_folders dst;
    Array.iter (fun n -> copy (src // n) (dst // n)) (Sys.readdir src))
  else put dst (read src)

let remove path = if Sys.file_exists path || Point_paths.is_link path then Folder_moves.remove_entry path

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
      if Point_paths.is_link entry then [ (rel, "link") ]
      else if Sys.is_directory entry then (rel ^ "/", "folder") :: snapshot ~under:rel entry
      else [ (rel, Point_names.md5 (read entry)) ])
    (List.sort compare (Array.to_list (Sys.readdir path)))

let dot_entries path = List.filter (fun n -> n.[0] = '.') (Array.to_list (Sys.readdir path))

(* A directory link: a junction on Windows (no privilege needed), a symbolic link elsewhere. *)
let link ~target path =
  if Sys.win32 then begin
    let native p = String.map (fun c -> if c = '/' then '\\' else c) p in
    if Sys.command (Printf.sprintf "mklink /J \"%s\" \"%s\" >NUL" (native path) (native target)) <> 0 then
      failwith ("mklink " ^ path)
  end
  else Unix.symlink target path

let fields path =
  match parse_json (read path) with Obj fields -> fields | _ -> failwith (path ^ ": not an object")

let set key value fields =
  if List.mem_assoc key fields then List.map (fun (k, v) -> if k = key then (k, value) else (k, v)) fields
  else fields @ [ (key, value) ]

let drop key fields = List.filter (fun (k, _) -> k <> key) fields
let inside key fields = match List.assoc_opt key fields with Some (Obj inner) -> inner | _ -> []
let set_in outer key value fields = set outer (Obj (set key value (inside outer fields))) fields
let drop_in outer key fields = set outer (Obj (drop key (inside outer fields))) fields
let edit_json path change = write path (Point_json.json_lines 0 (Obj (change (fields path))) ^ "\n")
let edit path change = write path (change (read path))

let text_of fields key =
  match Point_json.get fields key with Some (Str text) -> text | _ -> "<no " ^ key ^ ">"

let list_of fields key =
  match Point_json.get fields key with
  | Some (Arr items) -> List.map (function Str s -> s | _ -> "<not a string>") items
  | _ -> [ "<no " ^ key ^ ">" ]

let printed (outcome : outcome) =
  match parse_json (if outcome.out <> "" then outcome.out else outcome.err) with Obj f -> f | _ -> []

(* The repository *)

let root = Folder_moves.fresh_folder "machine_point_tests_"

let () =
  put (root // "lakefile.toml") "";
  put (root // "ftq_vm/ocaml/resource_vm.ml") (read vm_source);
  put (root // "ftq_vm/ocaml/symsum.ml") (read symsum_source)

let from_root path =
  match Point_paths.below path ~above:root with
  | Some steps -> String.concat "/" steps
  | None -> failwith (path ^ ": not in the repository")

let machine_line qubits =
  Printf.sprintf
    "machine { qubits: %s, factories: 2 total, max_parallel_gates: 4 total, decoders: 4 total, \
     classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 10 \
     qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, \
     route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, \
     pauli_frame_update_ns: 50 ns }\n"
    qubits

let factory =
  "spec factory:\n\
  \  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, \
   decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }\n"

let machine_text qubits = machine_line (qubits ^ " total") ^ factory
let registers = "[data: 2, ancilla: 4, c: 4, syndrome: 4]"
let maintenance = "maintenance none\n"

let spec_of gadget =
  Printf.sprintf
    "spec %s:\n\
    \  resource { qubits: 1 total, runtime: 100 ns, service_window: 0 .. 100 ns, gates: 1 total, factories: \
     0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, \
     ancilla_bandwidth: 0 qubits/us }\n"
    gadget

let gadget name = Printf.sprintf "gadget %s%s(q) spans 100 ns:\n  @0 ns  H  data[q]\n" name registers
let spec_program = "spec program:\n  resource { qubits: 16 total, runtime: 100000 ns }\n"
let program = Printf.sprintf "program%s:\n  @0 ns  call g(0)\n" registers
let body = maintenance ^ spec_of "g" ^ gadget "g" ^ gadget "idle" ^ spec_program ^ program
let listing qubits = machine_text qubits ^ body

let report_text ~machine ~inputs ~listing ~unreached =
  Point_json.json_line
    (Obj
       [
         ("options", Point_json.strings [ "derive-contracts" ]);
         ("maintenance", Str "background");
         ("qec_md5", Str (Point_names.md5 "the .qec"));
         ("machine_md5", Str (Point_names.md5 machine));
         ("point_md5", Str (Point_names.md5 inputs));
         ("budgets_md5", Null);
         ("listing_md5", Str (Point_names.md5 listing));
         ("program", Obj [ ("qubits", Num "16"); ("runtime", Num "100000") ]);
         ("unreached", Point_json.strings unreached);
       ])
  ^ "\n"

type compiled = { machine_file : string; listing_file : string; report_file : string; vm_file : string }

(* What a compile and a VM run leave: the machine input, the listing as one file, the compiler's
   report and the VM's standard output.  The VM is given absolute paths, as a run from another
   folder gives them.  One run per (machine, listing, inputs). *)
let compiles : (string, compiled) Hashtbl.t = Hashtbl.create 8

let compile ?(unreached = [ "idle" ]) ~machine ~listing inputs_file =
  let key = Point_names.md5 (String.concat "\000" (machine :: listing :: read inputs_file :: unreached)) in
  match Hashtbl.find_opt compiles key with
  | Some compiled -> compiled
  | None ->
      let folder = root // "scratch" // Printf.sprintf "compile%d" (Hashtbl.length compiles) in
      let compiled =
        {
          machine_file = folder // "T.machine";
          listing_file = folder // "T.sysprog";
          report_file = folder // "compile.report.json";
          vm_file = folder // "vm.raw.json";
        }
      in
      put compiled.machine_file machine;
      put compiled.listing_file listing;
      put compiled.report_file (report_text ~machine ~inputs:(read inputs_file) ~listing ~unreached);
      ignore
        (Sys.command
           (Filename.quote_command vm ~stdout:compiled.vm_file
              [
                compiled.listing_file;
                "--json";
                "--require-specs";
                "--machine";
                compiled.machine_file;
                "--inputs";
                inputs_file;
              ]));
      Hashtbl.replace compiles key compiled;
      compiled

type paper = {
  home : string;
  name : string;
  stage : string;
  point : string;
  sensitivity : string;
  machine_input : string;
  inputs_file : string;
}

let papers = ref 0

(* A paper folder with its authored machine input (16 qubits) and its execution inputs. *)
let new_paper () =
  incr papers;
  let name = Printf.sprintf "Paper%d" !papers in
  let home = root // "FormalRV" // "Audit" // name in
  let paper =
    {
      home;
      name;
      stage = home // (name ^ ".sysprog");
      point = home // "Resource" // "Reports" // "PaperPoint";
      sensitivity = home // "Resource" // "Sensitivity";
      machine_input = home // "Resource" // "Inputs" // (name ^ ".machine");
      inputs_file = home // "Resource" // "Inputs" // "execution.inputs";
    }
  in
  put paper.machine_input (machine_text "16");
  put paper.inputs_file "";
  paper

let sources ?(accept_refusal = false) ~machine (compiled : compiled) inputs_file =
  {
    Point_install.machine;
    inputs = inputs_file;
    compile_report = compiled.report_file;
    listing = Some compiled.listing_file;
    vm_json = Some compiled.vm_file;
    accept_refusal;
  }

let paper_sources ?(listing = listing "16") paper =
  sources ~machine:paper.machine_input
    (compile ~machine:(machine_text "16") ~listing paper.inputs_file)
    paper.inputs_file

let point_sources ?(qubits = "20") paper =
  let compiled = compile ~machine:(machine_text qubits) ~listing:(listing qubits) paper.inputs_file in
  sources ~machine:compiled.machine_file compiled paper.inputs_file

let installed label (outcome : outcome) =
  if outcome.code <> 0 then
    failwith (Printf.sprintf "%s: not installed (%d)\n%s%s" label outcome.code outcome.out outcome.err)

let with_paper_point () =
  let paper = new_paper () in
  installed "paper point"
    (Point_install.install_paper ~root ~stage:paper.stage (paper_sources paper) paper.point);
  paper

(* A point as the checks of levels 1 and 2 see it. *)
type world = {
  paper : paper;
  folder : string;
  stage : string;
  machine : string;
  verdict : string;
  report : string;
}

type form = Sensitivity | Paper | Refused

let refused_report ~machine ~inputs =
  Point_json.json_line
    (Obj
       [
         ("status", Str "REFUSED");
         ("message", Str "the program does not fit the machine");
         ("machine_md5", Str (Point_names.md5 machine));
         ("point_md5", Str (Point_names.md5 inputs));
       ])
  ^ "\n"

let world form =
  let paper = with_paper_point () in
  match form with
  | Paper ->
      {
        paper;
        folder = paper.point;
        stage = paper.stage;
        machine = paper.machine_input;
        verdict = paper.point // "vm.json";
        report = paper.point // "compile.report.json";
      }
  | Sensitivity ->
      let folder = paper.sensitivity // "Q20" in
      installed "sensitivity point" (Point_install.install ~root ~point:"T" (point_sources paper) folder);
      {
        paper;
        folder;
        stage = folder // "T.sysprog";
        machine = folder // "T.machine";
        verdict = folder // "vm.json";
        report = folder // "compile.report.json";
      }
  | Refused ->
      let folder = paper.sensitivity // "Q3" in
      let machine = paper.home // "Resource" // "Inputs" // "small.machine"
      and report = paper.home // "Resource" // "Inputs" // "refused.json" in
      put machine (machine_text "3");
      put report (refused_report ~machine:(machine_text "3") ~inputs:"");
      installed "refused compile"
        (Point_install.install ~root ~point:"T"
           {
             Point_install.machine;
             inputs = paper.inputs_file;
             compile_report = report;
             listing = None;
             vm_json = None;
             accept_refusal = true;
           }
           folder);
      remove machine;
      remove report;
      {
        paper;
        folder;
        stage = folder // "T.sysprog";
        machine = folder // "T.machine";
        verdict = folder // "vm.json";
        report = folder // "compile.report.json";
      }

(* The md5 of the stage's text, written where the folder states it. *)
let restate w =
  let digest = Str (Point_names.md5 (Artifact_io.read_file w.stage)) in
  edit_json w.report (set "listing_md5" digest);
  edit_json w.verdict (set_in "provenance" "listing_md5" digest);
  if Sys.file_exists (w.folder // "listing.ref.json") then
    edit_json (w.folder // "listing.ref.json") (set "md5" digest)

(* The stage folder written again for `text` by the shared writer. *)
let relist w text =
  remove w.stage;
  Artifact_io.write_file ~layout:Program_source.Machine w.stage text;
  restate w

let base = listing "20"
let status (outcome : outcome) = text_of (printed outcome) "status"
let second_listing = replace ~old:"runtime: 100000 ns }" ~by:"runtime: 200000 ns }" (listing "16")

(* Run the tests of one file, remove the repository, and report. *)
let test_main tests =
  (try tests ()
   with e ->
     remove root;
     raise e);
  remove root;
  Printf.printf "%d checks, %d failures\n" !checks !failures;
  exit (if !failures = 0 then 0 else 1)
