(* `cat-cells` (Cat_cells; docs/design/QPPM_TO_QEC_PASSES.md 8.5): the templates of a `.qppm` compiled with
   the standard form, read back and selected again in the cat form.

     cat_cells PREPARE_QEC

   The oracle is the direct compile: `prepare_mapped_qppm --and-open` (`Pass_select.TofAndOpen`) of the same
   source.  The pass applied to the standard compile (`TofAutoOpen`) must give the direct compile's
   statements, body by body:
   - on small sources: a Toffoli, an open Toffoli window, a Hadamard that is not read out next and one that
     is, two CNOTs from one control, a Pauli between two equal CNOTs, loops with a Toffoli inside (the pitch
     of the allocation changes), a Toffoli through a plain |CCZ>, a CCZ window;
   - on the measured adder of FormalRV/Examples/MeasAdder and on the audit program
     FormalRV/Audit/AliceBob/AliceBob.prog, with the indices as the allocator writes them and, where the
     normaliser service is built, in the canonical spelling the installed stages have;
   - a body that is not the standard form's output is refused by name: a body already in the cat form, a
     rotation the allocator did not write, an instance at a site the allocator did not give it;
   - `prepare_qec --opt cat-cells` on the standard compile writes the `.qec` it writes from the direct
     compile, byte for byte, and prints the pass's line and its status; without the option neither;
   - on the audit root's installed `AliceBob.qppm`, with the options of the audit's standard point, it writes
     the `.qec` installed at that point. *)
open Formalrv_compile
open Qppm_ast

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let contains text part =
  let rec go i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || go (i + 1)) in
  go 0

let repo_path rel =
  let rec up d n =
    if n = 0 then failwith ("cat cells: no " ^ rel) else
    let p = Filename.concat d rel in
    if Sys.file_exists p then p else up (Filename.concat d "..") (n - 1) in
  up "." 8

(* the repository root: the audit program's `use` lines name files from it *)
let root = Filename.dirname (Filename.dirname (repo_path "FormalRV/Audit"))

let with_form ?(ccz = false) form run =
  Pass_select.tof_form := form;
  Pass_select.ccz_enabled := ccz;
  Fun.protect ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff; Pass_select.ccz_enabled := false) run

(* the `.qppm` text of a source under a Toffoli form *)
let text_of_path ?ccz form path =
  let here = Sys.getcwd () in
  Sys.chdir root;
  Fun.protect ~finally:(fun () -> Sys.chdir here) (fun () -> with_form ?ccz form (fun () -> Progc.compile_path path))

let text_of_source ?ccz form source =
  let path = Filename.temp_file "formalrv-cat-cells-" ".prog" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    Artifact_io.write_file path source;
    with_form ?ccz form (fun () -> Progc.compile_path path))

let units (f : qppm_file) : (string * ast) list =
  List.map (fun (g : gadget) -> (g.gname, g.gbody)) f.gadgets
  @ (match f.prog_body with Some b -> [ ("program", b) ] | None -> [])

(* the pass on [standard] against [direct]: the units whose statements differ, and the pass's report *)
let against (standard : string) (direct : string) : string list * Cat_cells.report =
  let cat, r = Cat_cells.apply (Qppm_parse.parse_file standard) in
  let a = units cat and b = units (Qppm_parse.parse_file direct) in
  if List.map fst a <> List.map fst b then ([ "the units" ], r)
  else (List.filter_map (fun ((n, x), (_, y)) -> if x = y then None else Some n) (List.combine a b), r)

let refusal (text : string) : string option =
  match Cat_cells.apply (Qppm_parse.parse_file text) with
  | _ -> None
  | exception Cat_cells.Refused why -> Some why

let rec deep = function
  | App (a, b) -> deep a @ deep b
  | Cond (_, b) | CondNot (_, b) | ForRange (_, _, _, b) | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b) | Embed (_, b) -> deep b
  | Ite (_, a, b) -> deep a @ deep b
  | l -> [ l ]

let prepares species (f : qppm_file) =
  List.length (List.filter (function PrepMagic (k, _) -> k = species | _ -> false)
    (List.concat_map (fun (_, b) -> deep b) (units f)))

let replace_first (part : string) (by : string) (text : string) : string =
  let n = String.length part in
  let rec go i =
    if i + n > String.length text then failwith ("cat cells: no `" ^ part ^ "` to replace")
    else if String.sub text i n = part then
      String.sub text 0 i ^ by ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1) in
  go 0

let small_sources () =
  let program header body = "program small[" ^ header ^ "]:\n" ^ String.concat "" (List.map (fun l -> "  " ^ l ^ "\n") body) in
  let standard = Pass_select.TofAutoOpen and cat = Pass_select.TofAndOpen in
  let case ?(same = false) name source (toffolis, hadamards, pairs, conjugated) =
    let differ, r = against (text_of_source standard source) (text_of_source cat source) in
    check (Printf.sprintf "%s: the pass on the standard compile gives the direct compile%s" name
             (if same then ", which is the standard one" else ""))
      (differ = []
       && (r.Cat_cells.toffolis, r.hadamards, r.pairs, r.conjugated) = (toffolis, hadamards, pairs, conjugated)
       && (r.changed = []) = same) in
  case "a Toffoli" (program "q: 3, c: 1" [ "CCX(0, 1, 2)" ]) (1, 0, 0, 0);
  case "an open Toffoli window (a CNOT from the target next)"
    (program "q: 4, c: 1" [ "CCX(0, 1, 2)"; "CX(2, 3)" ]) (1, 0, 0, 0);
  case "a Toffoli and two CNOTs from its target (an adder's first cell)"
    (program "q: 5, c: 1" [ "CCX(0, 1, 2)"; "CX(2, 3)"; "CX(2, 4)" ]) (1, 0, 0, 0);
  case "a Hadamard that is not read out next" (program "q: 2, c: 1" [ "H(0)"; "CX(1, 0)" ]) (0, 1, 0, 0);
  case ~same:true "a Hadamard read out next"
    (program "q: 3, c: 1" [ "H(2)"; "measure 2 \xe2\x86\xa6 c[0]"; "when c[0]:"; "  X(2)" ]) (0, 0, 0, 0);
  case "a Hadamard, a CNOT and a Hadamard read out next"
    (program "q: 3, c: 1" [ "H(0)"; "CX(1, 0)"; "H(2)"; "measure 2 \xe2\x86\xa6 c[0]"; "when c[0]:"; "  X(2)" ])
    (0, 1, 0, 0);
  case "two CNOTs from one control" (program "q: 3, c: 1" [ "CX(0, 1)"; "CX(0, 2)" ]) (0, 0, 1, 0);
  case "a Z on the target between two equal CNOTs"
    (program "q: 2, c: 1" [ "CX(0, 1)"; "Z(1)"; "CX(0, 1)" ]) (0, 0, 0, 1);
  case "an X on the control between two equal CNOTs"
    (program "q: 2, c: 1" [ "CX(0, 1)"; "X(0)"; "CX(0, 1)" ]) (0, 0, 0, 1);
  case "a loop with a Toffoli inside (12 sites a trip where the standard form has 9)"
    ("params  n\n\n" ^ program "q: 3*n+1, c: 1" [ "for 0 \xe2\x89\xa4 i < n:"; "  CCX(3*i, 3*i+1, 3*i+2)"; "  CX(3*i+2, 3*i+3)" ])
    (1, 0, 0, 0);
  case "a nest whose inner bound is the outer index, a Hadamard before it and a measured uncomputation after"
    ("params  n\n\n"
     ^ program "q: 3*n+2, c: n"
         [ "H(3*n)"; "CX(3*n+1, 3*n)"
         ; "for 1 \xe2\x89\xa4 i < n:"; "  CX(3*i, 3*i+1)"; "  for 0 \xe2\x89\xa4 j < i:"; "    CCX(3*j, 3*j+1, 3*i+2)"
         ; "for 0 \xe2\x89\xa4 i < n:"; "  H(3*i+2)"; "  measure 3*i+2 \xe2\x86\xa6 c[i]"; "  when c[i]:"; "    CZ(3*i, 3*i+1)"; "    X(3*i+2)" ])
    (1, 1, 0, 0);
  (* a Pauli the CNOT does not move: the standard merge leaves frames and no measurement, and the pass
     leaves the body as it is (the direct compile writes the one Pauli) *)
  List.iter (fun (name, gate) ->
      let source = program "q: 2, c: 1" [ "CX(0, 1)"; gate; "CX(0, 1)" ] in
      let text = text_of_source standard source in
      let before = Qppm_parse.parse_file text in
      let after, r = Cat_cells.apply before in
      check (Printf.sprintf "%s between two equal CNOTs: frames only, left as the standard merge wrote them" name)
        (after = before && r.Cat_cells.changed = [] && prepares YPlus before = 0))
    [ ("a Z on the control", "Z(0)"); ("an X on the target", "X(1)") ];
  (* the other standard Toffoli templates: through one plain |CCZ> (S-CCX), and the CCZ window (S-CCZ)
     between the Hadamards of its target *)
  let toffoli = program "q: 4, c: 1" [ "CCX(0, 1, 2)"; "CX(2, 3)" ] in
  let differ, r = against (text_of_source Pass_select.TofPlainOpen toffoli) (text_of_source cat toffoli) in
  check "a Toffoli through a plain |CCZ>: the pass gives the direct compile" (differ = [] && r.Cat_cells.toffolis = 1);
  let differ, r =
    against (text_of_source ~ccz:true Pass_select.TofOff toffoli) (text_of_source ~ccz:true cat toffoli) in
  check "a CCZ window between its target's Hadamards: the pass gives the direct compile"
    (differ = [] && r.Cat_cells.toffolis = 1);
  (* seven T injections are no window: the Toffoli keeps them, its Hadamards take the X-coupled quarter *)
  let plain = Qppm_parse.parse_file (text_of_source Pass_select.TofOff toffoli) in
  let after, r = Cat_cells.apply plain in
  check "a Toffoli written as seven T injections keeps them"
    (r.Cat_cells.toffolis = 0 && prepares TState after = 7 && prepares TState plain = 7 && prepares CczState after = 0)

let programs () =
  let standard = Pass_select.TofAutoOpen and cat = Pass_select.TofAndOpen in
  let both name path expected =
    let run spelling =
      let differ, r = against (text_of_path standard path) (text_of_path cat path) in
      check (Printf.sprintf "%s, indices %s: every body is the direct compile's (%d bodies, %d selected again)"
               name spelling r.Cat_cells.bodies (List.length r.changed))
        (differ = []);
      if differ <> [] then Printf.printf "     bodies that differ from the direct compile: %s\n" (String.concat ", " differ);
      check (Printf.sprintf "%s, indices %s: the bodies selected again are %s" name spelling (String.concat ", " expected))
        (List.sort compare r.changed = List.sort compare expected);
      r in
    let r = run "as the allocator writes them" in
    check (name ^ ": read without the normaliser") (not r.Cat_cells.canonical);
    if not (Canon_service.available ()) then
      Printf.printf "skip %s in the canonical spelling: nexpr_canon is not built (lake build nexpr_canon)\n" name
    else begin
      Canon_emit.enable ();
      let r' = Fun.protect ~finally:Canon_emit.disable (fun () -> run "in the canonical spelling") in
      check (name ^ ": read through the normaliser, the same selections")
        (r'.Cat_cells.canonical
         && (r'.toffolis, r'.hadamards, r'.pairs, r'.conjugated) = (r.toffolis, r.hadamards, r.pairs, r.conjugated))
    end;
    r in
  let gadgets = List.map (fun g -> "gadget " ^ g) in
  let r = both "the measured adder" "FormalRV/Examples/MeasAdder/MeasAdder.prog"
      (gadgets [ "gidneyFirst"; "gidneyInterior"; "gidneyLast"; "gidneyMeasFirstRev"; "gidneyMeasInteriorRev" ]) in
  check "the measured adder: three Toffoli windows" (r.Cat_cells.toffolis = 3);
  let r = both "the AliceBob program" "FormalRV/Audit/AliceBob/AliceBob.prog"
      (gadgets [ "gGradientPrep"; "gidneyCompare"; "gidneyFirst"; "gidneyInterior"; "gidneyLast"; "gidneyMeasFirstRev"
               ; "gidneyMeasInteriorRev"; "powerProduct"; "scatterBand" ] @ [ "the program" ]) in
  check "the AliceBob program: four Toffoli windows, and the Z between the two CNOTs of gidneyCompare conjugated"
    (r.Cat_cells.toffolis = 4 && r.conjugated = 1);
  let cat_file, _ =
    Cat_cells.apply (Qppm_parse.parse_file (text_of_path standard "FormalRV/Audit/AliceBob/AliceBob.prog")) in
  check "the AliceBob program after the pass names no |AutoCCZ> and one |CCZ> a window"
    (prepares AutoCczState cat_file = 0 && prepares CczState cat_file = 4)

let refusals () =
  let source = "program small[q: 4, c: 1]:\n  H(3)\n  CX(1, 3)\n  CCX(0, 1, 2)\n  CX(2, 3)\n" in
  let standard = text_of_source Pass_select.TofAutoOpen source in
  check "the standard compile is read" (refusal standard = None);
  let named what text parts =
    match refusal text with
    | None -> check (what ^ " is refused") false
    | Some why ->
        check (Printf.sprintf "%s is refused, naming the body and the statement" what)
          (List.for_all (contains why) ("the program" :: parts)) in
  (* a body in the cat form: its X-coupled quarter and its AND cell are no standard templates *)
  named "a body already in the cat form" (text_of_source Pass_select.TofAndOpen source) [ "starts no template instance" ];
  (* a statement the allocator does not write *)
  named "a body with a rotation statement"
    (replace_first "  prepare |Y+> -> anc[0+0]\n" "  rot Z q[0] by pi/2^2\n  prepare |Y+> -> anc[0+0]\n" standard)
    [ "rot Z q[0] by pi/2^2"; "starts no template instance" ];
  (* an instance changed inside: the second record of the first quarter rotation *)
  named "an instance with another record"
    (replace_first "measure X anc[0+0] -> m[1]" "measure X anc[0+0] -> m[9]" standard)
    [ "starts no template instance" ];
  (* a whole instance at another site: every statement of it is a quarter rotation's, at a site the
     allocator did not give it *)
  let moved = Prog.replace "anc[0+1]" "anc[0+7]" standard in
  check "the moved instance is in the text" (moved <> standard);
  named "an instance at a site the allocator did not give it" moved
    [ "not the standard form's allocation"; "anc[0+7]"; "anc[0+1]" ]

let with_directory run =
  let directory = Filename.temp_file "formalrv-cat-cells-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () ->
    Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
    Unix.rmdir directory) (fun () -> run directory)

(* the measured adder on a repetition code with Z checks (as test/cat_adder.ml), through the tool *)
let tool prepare =
  let catalog = String.concat "\n"
      ([ "codes:"; "  RepCat5 [[5,1,5]]:" ]
       @ List.init 4 (fun i -> Printf.sprintf "    stab    Z[%d]Z[%d]" i (i + 1))
       @ [ "    logX[0] X[0]X[1]X[2]X[3]X[4]"; "    logZ[0] Z[0]"; "" ]) in
  with_directory (fun directory ->
    let file name = Filename.concat directory name in
    let invoke arguments =
      let log = file "command.log" in
      let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
      let child = Fun.protect ~finally:(fun () -> Unix.close out) (fun () ->
        Unix.create_process prepare (Array.of_list (prepare :: arguments)) Unix.stdin out out) in
      let _, status = Unix.waitpid [] child in
      (status = Unix.WEXITED 0, Artifact_io.read_file log) in
    let text = Artifact_io.read_file (repo_path "FormalRV/Examples/MeasAdder/MeasAdder.prog") in
    let surface = "code surface d=3" in
    check "the example names the surface code on its first line"
      (String.length text > String.length surface && String.sub text 0 (String.length surface) = surface);
    Artifact_io.write_file (file "adder.prog")
      ("code RepCat5 d=5" ^ String.sub text (String.length surface) (String.length text - String.length surface));
    Artifact_io.write_file (file "repcat5.codes") catalog;
    List.iter (fun (form, stem) ->
        Artifact_io.write_file (file (stem ^ ".qppm")) (with_form form (fun () -> Progc.compile_path (file "adder.prog"))))
      [ (Pass_select.TofAutoOpen, "standard"); (Pass_select.TofAndOpen, "direct") ];
    let lower ?(options = []) source target =
      invoke
        ([ file source; "--code"; "RepCat5"; "--distance"; "5"; "--codes-from"; file "repcat5.codes"; "--requires" ]
         @ List.concat_map (fun o -> [ "--opt"; o ])
             ([ "synth-rotations"; "grid-layers"; "reset-read"; "fuse-toffoli"; "fuse-ccz"; "fuse-cx-pair"; "fuse-cx"
              ; "transversal-gates"; "fuse-fanout"; "dead-port-read" ] @ options)
         @ [ "-o"; file target ]) in
    let ok, log = lower "direct.qppm" "direct.qec" in
    if not ok then Printf.printf "prepare_qec on the direct compile:\n%s\n" log;
    check "prepare_qec lowers the direct compile" ok;
    let silent log = not (contains log "cat-cells:") && not (contains log Cat_cells.status) in
    check "without the option the tool prints nothing of the pass" (silent log);
    let ok, log = lower ~options:[ "cat-cells" ] "standard.qppm" "cells.qec" in
    if not ok then Printf.printf "prepare_qec --opt cat-cells on the standard compile:\n%s\n" log;
    check "prepare_qec --opt cat-cells lowers the standard compile" ok;
    check "and writes the .qec of the direct compile, byte for byte"
      (ok && Artifact_io.read_file (file "cells.qec") = Artifact_io.read_file (file "direct.qec"));
    check "its report counts the selections: 5 bodies, 3 Toffoli windows"
      (contains log "cat-cells: 5 of 13 bodies selected again" && contains log "Toffoli windows as AND cells: 3;");
    check "and states the pass's status twice: with the lowering, and with the output's notes"
      (contains log ("  (" ^ Cat_cells.status ^ ")") && contains log ("# " ^ Cat_cells.status));
    let ok, log = lower "standard.qppm" "standard.qec" in
    check "without the option the standard compile lowers to another file, through |AutoCCZ>"
      (ok && silent log
       && Artifact_io.read_file (file "standard.qec") <> Artifact_io.read_file (file "direct.qec")
       && contains (Artifact_io.read_file (file "standard.qec")) "|AutoCCZ>");
    (* a source that is not the standard form's output stops the tool *)
    let ok, log = lower ~options:[ "cat-cells" ] "direct.qppm" "refused.qec" in
    check "prepare_qec --opt cat-cells refuses the direct compile, naming a gadget"
      (not ok && contains log "cat-cells: with the indices " && contains log ", gadget gidney"
       && contains log "starts no template instance" && not (Sys.file_exists (file "refused.qec"))))

(* the audit's installed stages: the root `.qppm` (the standard form, canonical spelling) with the options of
   its standard point (FormalRV/Audit/AliceBob/Resource/Inputs/Standard/README.md, "Reproduce") and `cat-cells`
   lowers to the `.qec` installed at that point *)
let installed prepare =
  let audit rel = Filename.concat root (Filename.concat "FormalRV/Audit/AliceBob" rel) in
  let words text = List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim text)) in
  if not (Canon_service.available ()) then
    print_endline "skip the installed AliceBob stages: nexpr_canon is not built (lake build nexpr_canon)"
  else with_directory (fun directory ->
    let target = Filename.concat directory "installed.qec" and log = Filename.concat directory "command.log" in
    let arguments =
      [ audit "AliceBob.qppm"; "--code"; "RepCat15"; "--distance"; "15"
      ; "--codes-from"; audit "Resource/Inputs/RepetitionCat.codes" ]
      @ words (Artifact_io.read_file (audit "Resource/Inputs/Instance/spec.args"))
      @ [ "--requires"; "--closed-program" ]
      @ List.concat_map (fun o -> [ "--opt"; o ])
          [ "cat-cells"; "synth-rotations"; "grid-layers"; "read-frames"; "reset-read"; "reset-read-linear"
          ; "fuse-toffoli"; "fuse-ccz"; "fuse-cx-pair"; "fuse-cx"; "transversal-gates"; "dead-port-read" ]
      @ [ "-o"; target ] in
    let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
    let child = Fun.protect ~finally:(fun () -> Unix.close out) (fun () ->
      Unix.create_process prepare (Array.of_list (prepare :: arguments)) Unix.stdin out out) in
    let _, status = Unix.waitpid [] child in
    let text = Artifact_io.read_file log in
    if status <> Unix.WEXITED 0 then Printf.printf "prepare_qec --opt cat-cells on the installed AliceBob.qppm:\n%s\n" text;
    check "the installed AliceBob.qppm lowers with cat-cells and the options of its standard point"
      (status = Unix.WEXITED 0);
    check "to the installed AliceBob.qec, byte for byte"
      (status = Unix.WEXITED 0
       && Artifact_io.read_file target = Artifact_io.read_file (audit "AliceBob.qec"));
    check "its indices are read in the canonical spelling; ten bodies are selected again"
      (contains text "cat-cells: 10 of 48 bodies selected again" && contains text "indices read in the canonical spelling"))

let () =
  let prepare = match Sys.argv with
    | [| _; p |] -> p
    | _ -> prerr_endline "usage: cat_cells PREPARE_QEC"; exit 2 in
  small_sources ();
  programs ();
  refusals ();
  tool prepare;
  installed prepare;
  if !fails > 0 then (Printf.printf "cat cells: %d checks failed\n" !fails; exit 1);
  print_endline
    "cat cells: the pass on the standard compile gives the direct cat-form compile on the small sources, the \
     measured adder and the AliceBob program; other bodies are refused; prepare_qec --opt cat-cells writes the \
     direct compile's .qec, and from the installed AliceBob.qppm the .qec of the audit's standard point"
