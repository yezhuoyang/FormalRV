(* The layout of the sources: how long a file may be, where the compiler's tests stand, and how many Python
   files there are outside the package.

     ocaml compiler/tools/source_layout.ml [REPOSITORY]

   The program uses only the standard library, so it runs without a build. It first applies the rules to
   small trees with a known answer, then reads the files that git tracks. A violation gives exit code 1. *)

let has_prefix p s = String.starts_with ~prefix:p s

(* What the rules read of the repository. *)
type tree = {
  lines : (string * int) list; (* each tracked file whose length is limited, with its lines *)
  paths : string list; (* every tracked file *)
  parts : string list; (* the test folders that a part of .github/workflows/compiler.yml runs *)
  python_budget : int; (* docs/design/python_budget.txt *)
}

(* ---- The length of a file ---- *)

let limit path =
  match Filename.extension path with
  | ".ml" | ".py" | ".js" | ".mjs" | ".ts" | ".css" | ".sh" -> Some 1000
  | ".lean" -> Some 1500 (* the limit of Mathlib *)
  | _ -> None

(* The files that are longer, each with its reason. The list only gets shorter. *)
let longer =
  let generated = "a program writes it"
  and pinned = "every stored verdict holds its hash"
  and python = "Python that moves to OCaml"
  and to_split = "still to be split" in
  [
    ("FormalRV/Examples/CallSummaries/Compact.lean", to_split);
    ("FormalRV/Examples/CompilerExport/AllFixtures.lean", generated);
    ("FormalRV/Examples/GlobalCapacity/LookupNativeData.lean", generated);
    ("FormalRV/QEC/Codes/LiftedProduct/LP16BasisImport.lean", generated);
    ("FormalRV/QEC/Codes/LiftedProduct/LP20BasisImport.lean", generated);
    ("FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean", generated);
    ("compiler/analysis/ionq_source/ionq_source_cases.ml", to_split);
    ("compiler/analysis/system_sensitivity/beverland_psspc.ml", to_split);
    ("compiler/analysis/system_sensitivity/export_hierarchy.ml", to_split);
    ("compiler/analysis/system_sensitivity/hierarchical_runtime/layer_runtime.ml", to_split);
    ("compiler/analysis/system_sensitivity/hierarchical_runtime/test/cover_access_cases.ml", to_split);
    ("compiler/analysis/system_sensitivity/layer_walk.ml", to_split);
    ("compiler/analysis/system_sensitivity/pinnacle_pauli.ml", to_split);
    ("compiler/bin/prepare_qec.ml", to_split);
    ("compiler/lib/algebra/sysc_prove.ml", to_split);
    ("compiler/lib/qec_admission/qec_surgery_certificate.ml", to_split);
    ("compiler/lib/qec_admission/qec_text_input.ml", to_split);
    ("compiler/lib/qec_to_sys/expand/expand_lattice.ml", to_split);
    ("compiler/lib/qec_to_sys/expand/expand_windows.ml", to_split);
    ("compiler/lib/qec_to_sys/keep/declared_spans.ml", to_split);
    ("compiler/lib/qec_to_sys/keep/trip_order.ml", to_split);
    ("compiler/lib/qec_to_sys/listing/record_discipline.ml", to_split);
    ("compiler/lib/qec_to_sys/sysc_qubits.ml", to_split);
    ("compiler/lib/qppm_to_qec/lower_alloc.ml", to_split);
    ("compiler/lib/qppm_to_qec/lower_passes.ml", to_split);
    ("compiler/lib/qppm_to_qec/lp_surgery.ml", to_split);
    ("compiler/lib/qppm_to_qec/windows/window_rewrite.ml", to_split);
    ("compiler/lib/syntax/code.ml", to_split);
    ("compiler/test/export/lean_export_tests.ml", to_split);
    ("compiler/test/qec_to_sys/lp_windows.ml", to_split);
    ("compiler/test/qec_to_sys/surgery_windows_tests.ml", to_split);
    ("compiler/test/qppm_to_qec/surgery_generator_tests.ml", to_split);
    ("compiler/tools/sysc_listing_mutants.ml", to_split);
    ("ftq_vm/ocaml/resource_vm.ml", pinned);
    ("ftq_vm/sysprog.py", python);
    ("scripts/lean_checks/ProbeSpecPreflight.lean", to_split);
    ("scripts/machine_admission/admission.py", python);
  ]

(* The website's modules, which the package holds unchanged. *)
let copied path = has_prefix "python/src/formalrv/web/site/" path

let too_long ~longer tree =
  let over (path, n) = match limit path with Some most -> n > most && not (copied path) | None -> false in
  List.filter_map
    (fun (path, n) ->
      if over (path, n) && not (List.mem_assoc path longer) then
        Some (Printf.sprintf "%s: %d lines, at most %d: split it by subject" path n (Option.get (limit path)))
      else None)
    tree.lines
  @ List.filter_map
      (fun (path, _) ->
        match List.assoc_opt path tree.lines with
        | Some n when over (path, n) -> None
        | _ -> Some (path ^ ": within the limit now, or gone: take it out of the list `longer`"))
      longer

(* ---- The compiler's tests ---- *)

(* Folders without a test of their own: a library, and the random programs, which have their own workflow. *)
let not_tests = [ "test/support"; "test/fuzz"; "test/meaning" ]

(* [test_folder "compiler/test/A/B/dune"] is "test/A": a part runs a folder with all below it. *)
let test_folder path =
  match String.split_on_char '/' path with
  | "compiler" :: "test" :: folder :: _ :: _ when Filename.basename path = "dune" -> Some ("test/" ^ folder)
  | _ -> None

let not_run tree =
  List.sort_uniq compare (List.filter_map test_folder tree.paths)
  |> List.filter (fun folder -> not (List.mem folder tree.parts || List.mem folder not_tests))
  |> List.map (fun folder -> folder ^ ": in no part of .github/workflows/compiler.yml, so CI does not run it")

(* A test may not have the name of a module: a neighbour in its folder would take the test for the module. *)
let same_name tree =
  let modules =
    List.filter
      (fun p ->
        Filename.extension p = ".ml" && (has_prefix "compiler/lib/" p || has_prefix "compiler/test/" p))
      tree.paths
  in
  let first = Hashtbl.create 1024 in
  List.filter_map
    (fun path ->
      let name = Filename.basename path in
      match Hashtbl.find_opt first name with
      | None ->
          Hashtbl.add first name path;
          None
      | Some other -> Some (Printf.sprintf "%s: the name of %s; call a test NAME_tests.ml" path other))
    modules

(* ---- Python outside the package ---- *)

let too_much_python tree =
  let n =
    List.length
      (List.filter (fun p -> Filename.extension p = ".py" && not (has_prefix "python/" p)) tree.paths)
  in
  if n <= tree.python_budget then []
  else
    [
      Printf.sprintf
        "%d Python files outside python/, at most %d: write a checker in OCaml \
         (docs/design/PYTHON_TO_OCAML_MIGRATION.md)"
        n tree.python_budget;
    ]

let problems ~longer tree = too_long ~longer tree @ not_run tree @ same_name tree @ too_much_python tree

(* ---- The rules on trees with a known answer ---- *)

let self_test () =
  let good =
    {
      lines =
        [
          ("a.ml", 1000);
          ("A.lean", 1500);
          ("old.ml", 1001);
          ("README.md", 9000);
          ("python/src/formalrv/web/site/a.js", 9000);
        ];
      paths =
        [
          "compiler/lib/a/b.ml";
          "compiler/test/a/dune";
          "compiler/test/a/b_tests.ml";
          "compiler/test/a/more/dune";
          "compiler/test/support/dune";
          "python/x.py";
          "y.py";
        ];
      parts = [ "test/a" ];
      python_budget = 1;
    }
  in
  let cases =
    [
      ("a good tree", good, 0);
      ("a long OCaml file", { good with lines = ("b.ml", 1001) :: good.lines }, 1);
      ("a long Lean file", { good with lines = ("B.lean", 1501) :: good.lines }, 1);
      ("a listed file that became short", { good with lines = [ ("old.ml", 1000) ] }, 1);
      ("a listed file that is gone", { good with lines = [] }, 1);
      ("a folder of tests in no part", { good with paths = "compiler/test/c/dune" :: good.paths }, 1);
      ("a test with the name of a module", { good with paths = "compiler/test/a/b.ml" :: good.paths }, 1);
      ("one Python file more", { good with paths = "z.py" :: good.paths }, 1);
    ]
  in
  let wrong =
    List.filter (fun (_, tree, n) -> List.length (problems ~longer:[ ("old.ml", "") ] tree) <> n) cases
  in
  List.iter (fun (name, _, _) -> Printf.printf "self-test FAILED: %s\n" name) wrong;
  Printf.printf "self-test: %d of %d\n" (List.length cases - List.length wrong) (List.length cases);
  wrong = []

(* ---- Reading the repository ---- *)

let read path = In_channel.with_open_bin path In_channel.input_all

let tracked root =
  let list = Filename.temp_file "tracked" ".txt" in
  let code = Sys.command (Filename.quote_command "git" ~stdout:list [ "-C"; root; "ls-files" ]) in
  let text = read list in
  Sys.remove list;
  if code <> 0 then failwith (root ^ ": not a git repository");
  List.filter (( <> ) "") (String.split_on_char '\n' text)

let line_count path = String.fold_left (fun n c -> if c = '\n' then n + 1 else n) 0 (read path)

(* The words of the lines `folders: ..` of the matrix. *)
let parts workflow =
  String.split_on_char '\n' (read workflow)
  |> List.concat_map (fun line ->
         String.map (function '{' | '}' | ',' -> ' ' | c -> c) line
         |> String.split_on_char ' '
         |> List.filter (has_prefix "test/"))

let () =
  let root = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  let at path = Filename.concat root path in
  let ok = self_test () in
  let paths = tracked root in
  let measured p = Option.is_some (limit p) && Sys.file_exists (at p) in
  let tree =
    {
      lines = List.filter_map (fun p -> if measured p then Some (p, line_count (at p)) else None) paths;
      paths;
      parts = parts (at ".github/workflows/compiler.yml");
      python_budget = int_of_string (String.trim (read (at "docs/design/python_budget.txt")));
    }
  in
  let found = problems ~longer tree in
  List.iter print_endline found;
  Printf.printf "%d files measured; source layout: %s\n" (List.length tree.lines)
    (if found = [] then "OK" else Printf.sprintf "%d violations" (List.length found));
  exit (if ok && found = [] then 0 else 1)
