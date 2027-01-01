(* The import rules of the Lean library (docs/reference/ARCHITECTURE.md, "Import rules").

     ocaml compiler/tools/import_rules.ml [REPOSITORY]

   The program uses only the standard library, so it runs without a build. It first applies every rule to
   small import graphs with a known answer, then reads the direct imports of each module under FormalRV/.
   A violation gives exit code 1. *)

(* ---- Modules and names ---- *)

(* The modules, each with the FormalRV modules that it imports. *)
type graph = (string * string list) list

let has_prefix p s = String.starts_with ~prefix:p s
let has_suffix p s = String.ends_with ~suffix:p s

(* [under "A.B" m]: the module [m] is A.B or lies in its folder. *)
let under folder m = m = folder || has_prefix (folder ^ ".") m

let contains part s =
  let n = String.length s and k = String.length part in
  let rec at i = i + k <= n && (String.sub s i k = part || at (i + 1)) in
  at 0

(* ---- The papers under FormalRV/Audit ---- *)

type owner = Paper of string | Shared | Comparison | Library

(* A study such as Gidney2025Fixed or CainXuFixedSmallerCode belongs to its paper's audit. *)
let paper folder =
  let rec before_fixed i =
    if i + 5 > String.length folder then folder
    else if String.sub folder i 5 = "Fixed" then String.sub folder 0 i
    else before_fixed (i + 1)
  in
  match before_fixed 0 with "CainXu" -> "CainXu2026" | p -> p

let owner m =
  match String.split_on_char '.' m with
  | "FormalRV" :: "Audit" :: "Semantic" :: "CrossPaper" :: _ -> Comparison
  | "FormalRV" :: "Audit" :: ("Semantic" | "SharedGadgets") :: _ -> Shared
  | "FormalRV" :: "Audit" :: folder :: _ :: _ -> Paper (paper folder)
  | "FormalRV" :: "Audit" :: _ -> Comparison
  | _ -> Library

(* [builds_on]: the first paper's program or machine contains the second paper's, so its audit uses the
   second audit's theorems. *)
let builds_on =
  [
    ("AliceBob", "Gidney2025");
    ("Pinnacle", "Gidney2025");
    ("Beverland2022", "GidneyEkera2021");
    ("CainXu2026", "GidneyEkera2021");
    ("Jacinto2026", "GidneyEkera2021");
    ("Textbook", "GidneyEkera2021");
    ("Zhou2025", "GidneyEkera2021");
  ]

(* ---- The layered tree: FormalRV/Contract and FormalRV/Shor/ProgramAdapters ---- *)

(* In increasing order of what a module may know. *)
type tier =
  | Obligation (* what must be proved, as data *)
  | Transfer (* lemmas relating obligations *)
  | Syntax (* properties of a program's text: layout, width, cost *)
  | Semantics (* the action of one language *)
  | Translation (* bridges between two languages *)
  | Certificate (* one gadget meets one obligation *)
  | Composition (* capstones and witnesses *)

let tiers =
  [
    (Obligation, "obligation");
    (Transfer, "transfer");
    (Syntax, "syntax");
    (Semantics, "semantics");
    (Translation, "translation");
    (Certificate, "certificate");
    (Composition, "composition");
  ]

let tier_name t = List.assoc t tiers
let layered m = under "FormalRV.Contract" m || under "FormalRV.Shor.ProgramAdapters" m

(* The tier is set by the obligation that a module discharges, not by its gadget: `Layout` is syntax and
   `Functional` is a certificate in every gadget folder. The first match counts. *)
let tier_of m =
  let ends names = List.exists (fun n -> has_suffix ("." ^ n) m) names in
  if m = "FormalRV.Contract.Obligation" then Obligation
  else if m = "FormalRV.Contract.Transfer" then Transfer
  else if ends [ "Spec" ] then Obligation
  else if m = "FormalRV.Contract.Instances.CircSyntax" then Syntax
  else if has_prefix "FormalRV.Contract.Instances." m then Semantics
  else if ends [ "Layout"; "Cost" ] then Syntax
  else if ends [ "CircGateBridge"; "CircEGateBridge"; "CircBaseComBridge"; "EGateFlatten"; "Equiv" ] then
    Translation
  else if ends [ "Witness" ] then Composition
  else Certificate

(* The command `#verify_clean`: it states nothing about a program, so any module may import it. *)
let proof_gate = "FormalRV.Verifier.ProofGate"

(* What the three low tiers may import from outside the layered tree. *)
let allowed_outside tier m =
  match tier with
  | Obligation | Transfer -> false
  | Syntax -> has_prefix "FormalRV.Shor.Program." m || m = "FormalRV.QParam.GateLang" || m = proof_gate
  | Semantics | Translation | Certificate | Composition -> true

(* ---- The rules on one import ---- *)

(* A counter names the syntax of the language that it counts, and nothing that builds gadgets. *)
let counted_syntax =
  [ "FormalRV.QEC.Circuit.PhysCircuit"; "FormalRV.PPM.Syntax.Program"; "FormalRV.PauliRotation.Syntax" ]

let in_folders folders m = List.exists (fun f -> under ("FormalRV." ^ f) m) folders

(* [violation modules m i]: the rule that the import of [i] by [m] breaks. [is_folder m] says that
   [m].lean stands beside a folder of the same name and exports it. *)
let violation ~is_folder ~exists m i =
  let tier m = if is_folder m then Composition else tier_of m in
  let from = in_folders in
  if from [ "QEC" ] m && from [ "System" ] i then Some "R1"
  else if from [ "QEC" ] m && from [ "Shor"; "Audit" ] i then Some "R2"
  else if from [ "Resource" ] m && not (from [ "Core"; "Resource" ] i || List.mem i counted_syntax) then
    Some "R3"
  else
    match (owner m, owner i) with
    | Paper a, Paper b when a <> b && not (List.mem (a, b) builds_on) -> Some "R4"
    | (Shared | Library), Paper _ when not (from [ "Targets" ] m) -> Some "R4"
    | _ ->
        if from [ "Core" ] m && not (from [ "Core" ] i || i = proof_gate) then Some "R5"
        else if from [ "Arithmetic" ] m && from [ "Audit" ] i then Some "R5"
        else if layered m && layered i && exists i && compare (tier i) (tier m) > 0 then Some "R10"
        else if layered m && (not (layered i && exists i)) && not (allowed_outside (tier m) i) then Some "R11"
        else None

let check (g : graph) =
  let known = Hashtbl.create 8192 and folders = Hashtbl.create 1024 in
  List.iter
    (fun (m, _) ->
      Hashtbl.replace known m ();
      match String.rindex_opt m '.' with
      | Some k -> Hashtbl.replace folders (String.sub m 0 k) ()
      | None -> ())
    g;
  let is_folder = Hashtbl.mem folders and exists = Hashtbl.mem known in
  List.concat_map
    (fun (m, imports) ->
      List.filter_map
        (fun i -> Option.map (fun rule -> (rule, m, i)) (violation ~is_folder ~exists m i))
        imports)
    g

(* ---- The rules on graphs with a known answer ---- *)

let self_test () =
  let gadget n = "FormalRV.Shor.ProgramAdapters.Test." ^ n
  and contract n = "FormalRV.Contract." ^ n
  and audit n = "FormalRV.Audit." ^ n
  and library n = "FormalRV." ^ n in
  (* [inside]: the graph contains the imported module too. *)
  let outside name m i rule = (name, [ (m, [ i ]) ], rule) in
  let inside name m i rule = (name, [ (m, [ i ]); (i, []) ], rule) in
  let cases =
    [
      outside "QEC imports the hardware" (library "QEC.A") (library "System.Machine") (Some "R1");
      outside "QEC imports an audit" (library "QEC.A") (audit "Zhou2025.Semantic.A") (Some "R2");
      outside "a counter imports a gadget" (library "Resource.A") (library "Arithmetic.Adder") (Some "R3");
      outside "a counter imports the syntax it counts" (library "Resource.A") (library "PPM.Syntax.Program")
        None;
      outside "a paper imports another" (audit "Zhou2025.Semantic.A") (audit "CainXu2026.Semantic.B")
        (Some "R4");
      outside "a paper imports the one it builds on" (audit "Zhou2025.Semantic.A")
        (audit "GidneyEkera2021.Semantic.B") None;
      outside "the reverse of it" (audit "GidneyEkera2021.Semantic.B") (audit "Zhou2025.Semantic.A")
        (Some "R4");
      outside "a study imports its paper"
        (audit "CainXuFixedSmallerCode.Semantic.A")
        (audit "CainXu2026.Semantic.B") None;
      outside "a study imports another paper" (audit "Gidney2025Fixed.Semantic.A")
        (audit "GidneyEkera2021.Semantic.B") (Some "R4");
      outside "the shared gadgets import a paper" (audit "SharedGadgets.Semantic.A")
        (audit "GidneyEkera2021.Semantic.B") (Some "R4");
      outside "the comparison imports a paper" (audit "Semantic.CrossPaper.A") (audit "Zhou2025.Semantic.B")
        None;
      outside "an example imports a paper" (library "Examples.A") (audit "Textbook.Semantic.B") (Some "R4");
      outside "a build target imports a paper" (library "Targets.A") (audit "Textbook.Semantic.B") None;
      outside "the core imports arithmetic" (library "Core.A") (library "Arithmetic.Adder") (Some "R5");
      outside "the core imports the proof gate" (library "Core.A") (library "Verifier.ProofGate") None;
      outside "arithmetic imports an audit" (library "Arithmetic.A") (audit "Semantic.Shared.A") (Some "R5");
      inside "syntax imports a certificate" (gadget "G.Layout") (gadget "G.Functional") (Some "R10");
      inside "syntax imports semantics" (contract "Instances.CircSyntax") (contract "Instances.CircIR")
        (Some "R10");
      inside "semantics imports syntax" (contract "Instances.CircIR") (contract "Instances.CircSyntax") None;
      inside "a witness imports a certificate" (gadget "G.Witness") (gadget "G.Functional") None;
      inside "certificates import each other" (gadget "G.Functional") (gadget "G.Workspace") None;
      inside "transfer imports the obligations" (contract "Transfer") (contract "Obligation") None;
      inside "a folder's export module stands above it" (gadget "G") (gadget "G.Functional") None;
      outside "syntax imports semantics outside" (gadget "G.Layout") (library "QParam.Unitary") (Some "R11");
      outside "syntax imports the circuit language" (gadget "G.Layout") (library "QParam.GateLang") None;
      outside "syntax imports a program" (gadget "G.Layout") (library "Shor.Program.Gadgets") None;
      outside "an obligation imports anything" (contract "Obligation") (library "Core.Gate") (Some "R11");
      outside "transfer imports anything else" (contract "Transfer") (library "Core.Gate") (Some "R11");
    ]
  in
  let wrong =
    List.filter
      (fun (_, g, expected) -> List.map (fun (rule, _, _) -> rule) (check g) <> Option.to_list expected)
      cases
  in
  List.iter (fun (name, _, _) -> Printf.printf "self-test FAILED: %s\n" name) wrong;
  Printf.printf "self-test: %d of %d\n" (List.length cases - List.length wrong) (List.length cases);
  wrong = []

(* ---- Reading the library ---- *)

(* The words of a line, split at blanks. *)
let words line =
  String.map (function '\t' | '\r' -> ' ' | c -> c) line
  |> String.split_on_char ' '
  |> List.filter (( <> ) "")

(* The modules in the import block that opens a Lean file. *)
let imports path =
  In_channel.with_open_bin path (fun ic ->
      let rec read in_comment acc =
        match In_channel.input_line ic with
        | None -> List.rev acc
        | Some line -> (
            if in_comment then read (not (contains "-/" line)) acc
            else
              match words line with
              | [] | "module" :: _ | "prelude" :: _ -> read false acc
              | w :: _ when has_prefix "--" w -> read false acc
              | w :: _ when has_prefix "/-" w -> read (not (contains "-/" line)) acc
              | ("import" | "public" | "meta" | "private") :: _ as ws ->
                  read false (List.nth ws (List.length ws - 1) :: acc)
              | _ -> List.rev acc)
      in
      read false [])

let rec modules root prefix =
  Sys.readdir root |> Array.to_list |> List.sort compare
  |> List.concat_map (fun name ->
         let path = Filename.concat root name in
         if Filename.check_suffix name ".lean" then
           [ (prefix ^ Filename.chop_suffix name ".lean", imports path) ]
         else if String.contains name '.' || not (Sys.is_directory path) then []
         else modules path (prefix ^ name ^ "."))

let () =
  let root = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  let ok = self_test () in
  let all = modules (Filename.concat root "FormalRV") "FormalRV." in
  let whole_mathlib = List.filter (fun (_, is) -> List.mem "Mathlib" is) all in
  let found =
    List.map (fun (m, _) -> ("R6", m, "Mathlib")) whole_mathlib
    @ check (List.map (fun (m, is) -> (m, List.filter (has_prefix "FormalRV.") is)) all)
  in
  List.iter (fun (rule, m, i) -> Printf.printf "%s: %s imports %s\n" rule m i) (List.sort compare found);
  let count t = List.length (List.filter (fun (m, _) -> layered m && tier_of m = t) all) in
  Printf.printf "%d modules; layered tree: %s\n" (List.length all)
    (String.concat ", " (List.map (fun (t, _) -> Printf.sprintf "%d %s" (count t) (tier_name t)) tiers));
  Printf.printf "import rules: %s\n"
    (if found = [] then "OK" else Printf.sprintf "%d violations" (List.length found));
  exit (if ok && found = [] then 0 else 1)
