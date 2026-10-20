(* Structural regression evidence, not a compiler-correctness or admission proof.
   Run without arguments for controls; pass the Examples directory to audit every
   machine-backed source and exercise a real Cuccaro entry point in memory. *)
open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("program completeness: " ^ name)

let rec qcalls = function
  | Qec_ast.Skip | Stmt _ -> []
  | Call (name, _) -> [name]
  | Seq (a, b) -> qcalls a @ qcalls b
  | ForRange (_, _, _, b) | Guard (_, b) -> qcalls b

let rec scalls = function
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> scalls b) arms
  | Sys_ast.Skip | Op _ -> []
  | Call (name, _, _) -> [name]
  | Seq (a, b) -> scalls a @ scalls b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> scalls b

let rec qloops = function
  | Qec_ast.Skip | Stmt _ | Call _ -> []
  | Seq (a, b) -> qloops a @ qloops b
  | Guard (_, b) -> qloops b
  | ForRange (v, lo, hi, b) -> (v, fold lo, fold hi) :: qloops b

let rec sloops = function
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> sloops b) arms
  | Sys_ast.Skip | Op _ | Call _ -> []
  | Seq (a, b) -> sloops a @ sloops b
  | Guard (_, b) | GuardNot (_, b) -> sloops b
  | ForRange (v, lo, hi, _, b) -> (v, fold lo, fold hi) :: sloops b

let rec qwork = function
  | Qec_ast.Skip | Stmt Release | Stmt (Frame []) | Stmt (CondFrame (_, [])) -> false
  | Stmt _ | Call _ -> true
  | Seq (a, b) -> qwork a || qwork b
  | ForRange (_, _, _, b) | Guard (_, b) -> qwork b

let rec swork = function
  | Sys_ast.Case (_, arms) -> List.exists (fun (_, b) -> swork b) arms
  | Sys_ast.Skip -> false
  | Op _ | Call _ -> true
  | Seq (a, b) -> swork a || swork b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> swork b

let rec qguards = function
  | Qec_ast.Skip | Stmt _ | Call _ -> 0
  | Seq (a, b) -> qguards a + qguards b
  | ForRange (_, _, _, b) -> qguards b
  | Guard (_, b) -> 1 + qguards b

let rec sguards = function
  | Sys_ast.Case (_, arms) -> List.fold_left (fun n (_, b) -> n + sguards b) 0 arms
  | Sys_ast.Skip | Op _ | Call _ -> 0
  | Seq (a, b) -> sguards a + sguards b
  | ForRange (_, _, _, _, b) -> sguards b
  | Guard (_, b) | GuardNot (_, b) -> 1 + sguards b

let check_body names scope q s =
  check (scope ^ ": nonempty QEC body became empty") (not (qwork q) || swork s);
  check (scope ^ ": source calls were lost, duplicated or reordered")
    (qcalls q = List.filter (fun n -> List.mem n names) (scalls s));
  check (scope ^ ": source guards were dropped") (qguards q <= sguards s);
  let loops = qloops q in
  let binders = List.map (fun (v, _, _) -> v) loops in
  check (scope ^ ": source loops or bounds changed")
    (loops = List.filter (fun (v, _, _) -> List.mem v binders) (sloops s))

let check_file (q : Qec_ast.qec_file) (s : Sys_ast.sys_file) =
  let names = List.map (fun (g : Qec_ast.gadget) -> g.gname) q.gadgets in
  let emitted = List.map (fun (g : Sys_ast.gadget) -> g.gname) s.gadgets in
  check "declared gadgets were lost, duplicated or reordered"
    (names = List.filter (fun n -> List.mem n names) emitted);
  check_body names "program" q.body s.body;
  List.iter (fun (g : Qec_ast.gadget) ->
    let h = List.find (fun (h : Sys_ast.gadget) -> h.gname = g.gname) s.gadgets in
    check_body names g.gname g.gbody h.gbody) q.gadgets

let compile ?factory m fields source =
  let name, d = Option.value source.Qppm_ast.code_decl ~default:("surface", 3) in
  let code = Code.resolve ~declared:source.codes_decl name d in
  let r = Rules1.compile code source in
  check "R1 reported a refused component" (r.refusals = []);
  let s = Rules2.compile ~m ?factory ~mkvs:fields code r.file in
  check_file r.file s;
  r.file, s

let rejects name action =
  let refused = try action (); false with
    | Failure _ | Qppm_parse.Parse_error _ | Qppm_admission.Refused _ | Rules2.Refuse2 _ -> true in
  check ("accepted " ^ name) refused

let closed_program_controls () =
  let header = "code surface d=3\n" in
  let leaf = "gadget leaf():\n  frame Z data[0]\n" in
  let live = "gadget live():\n  leaf()\n" in
  let unused = "gadget exported():\n  frame X data[0]\n" in
  let live_spec = "spec live:\n  keep this live contract\n" in
  let dead_spec = "spec exported:\n  remove this contract with its gadget\n" in
  let global_spec = "spec other:\n  preserve this unrelated specification\n" in
  let entry = "program[q: 1, c: 0]:\n  live()\n" in
  let entry_spec = "spec program:\n  preserve this program contract\n" in
  let text = String.concat "" [header;unused;dead_spec;leaf;live_spec;live;global_spec;entry;entry_spec] in
  let projected,dropped = Data_footprint.closed_program text in
  check "closed projection removes only dead gadget and matching spec blocks"
    (dropped = ["exported"] && projected = String.concat ""
      [header;leaf;live_spec;live;global_spec;entry;entry_spec]);
  let original = Qppm_parse.parse_file text and selected = Qppm_parse.parse_file projected in
  let full_q,full_s = compile Rules2.default_machine [] original in
  let selected_q,selected_s = compile Rules2.default_machine [] selected in
  check "default whole-program output keeps exported declarations"
    (List.exists (fun (g : Qec_ast.gadget) -> g.gname = "exported") full_q.gadgets);
  check "closed compilation preserves actual entry and transitive callee bodies"
    (selected_q.body = full_q.body && selected_s.body = full_s.body &&
     selected_q.gadgets = List.filter (fun (g : Qec_ast.gadget) -> g.gname <> "exported") full_q.gadgets &&
     selected_s.gadgets = List.filter (fun (g : Sys_ast.gadget) -> g.gname <> "exported") full_s.gadgets);
  let graph = header ^ "params flag\n" ^ leaf ^
    "gadget left():\n  right()\ngadget right():\n  left()\n" ^
    "gadget guarded():\n  leaf()\ngadget emptyLoop():\n  leaf()\n" ^ unused ^
    "program[q: 1, c: 1]:\n  if 0 = 0:\n    left()\n  else:\n    leaf()\n  for 0 <= i < 0:\n    emptyLoop()\n  for 0 <= j < 0 headfirst:\n    emptyLoop()\n  for 0 > k >= 0:\n    emptyLoop()\n  when c[0]:\n    guarded()\n  when !c[0]:\n    guarded()\n  @ shift(flag):\n    leaf()\n" in
  let retained,dropped = Data_footprint.closed_program graph in
  check "closed closure retains recursion, both arms, guards, embeds and zero-trip calls"
    (dropped = ["exported"] && List.map (fun (g : Qppm_ast.gadget) -> g.gname)
      (Qppm_parse.parse_file retained).gadgets = ["leaf";"left";"right";"guarded";"emptyLoop"]);
  let tb = Data_footprint.table original.gadgets in
  let contexts = [None,[Data_footprint.Site("live",[],Lit 0,[])];
    Some "live",[Data_footprint.Site("leaf",[],Lit 0,[])];Some "leaf",[];
    Some "exported",[Data_footprint.Site("absent",[],Lit 0,[])]] in
  check "placement closure retains its original event and library policy"
    (Data_footprint.reachable_contexts tb original.prog_body contexts = List.filter
       (fun (name,_) -> name <> Some "exported") contexts &&
     Data_footprint.reachable_contexts tb None contexts = contexts);
  let empty = header ^ unused ^ dead_spec ^ "program[q: 1, c: 0]:\n" ^ entry_spec in
  let empty',removed = Data_footprint.closed_program empty in
  check "explicit empty program keeps its contract and removes all uncalled exports"
    (removed = ["exported"] && empty' = header ^ "program[q: 1, c: 0]:\n" ^ entry_spec);
  List.iter (fun (label,bad) ->
    if label <> "closed duplicate declaration" then ignore (Qppm_parse.parse_file bad);
    rejects label (fun () -> ignore (Data_footprint.closed_program bad)))
    [ "closed library", header ^ leaf;
      "closed missing transitive callee", header ^ live ^ entry;
      "closed missing callee in literal dead branch", header ^ "program[q: 1, c: 0]:\n  if 0 = 0:\n    frame Z data[0]\n  else:\n    absent()\n";
      "closed duplicate declaration", header ^ leaf ^ leaf ^ entry;
      "closed duplicate formals in dead declaration", header ^ "gadget dead(n,n):\nprogram[q: 1, c: 0]:\n";
      "closed reserved identifier in dead declaration", header ^ "gadget rv_dead():\nprogram[q: 1, c: 0]:\n";
      "closed captured scalar in dead declaration", header ^ "params n\ngadget leaf():\n  frame Z data[n]\ngadget outer(n):\n  leaf()\nprogram[q: 1, c: 0]:\n";
      "closed program specification collision", header ^ "gadget program():\nprogram[q: 1, c: 0]:\n" ^ entry_spec ];
  print_endline "Closed-program controls passed: conservative closure, exact block/spec retention, defaults, library and invalid-input refusals."

let controls () =
  let source = Qppm_parse.parse_file (String.concat "\n"
    ["code surface d=3"; "gadget leaf(n):";
     "  for 0 <= i < n:"; "    frame Z data[i]";
     "program[q: 2, c: 1]:"; "  leaf(2) @ id()"; "  measure Z data[0] -> c[0]";
     "  when c[0]:"; "    leaf(1) @ id()"; ""]) in
  let q, s = compile Rules2.default_machine [] source in
  check "entry point is present" (Option.is_some source.prog_body);
  check "two calls survive" (List.filter (( = ) "leaf") (scalls s.body) = ["leaf"; "leaf"]);
  rejects "erased program mutation" (fun () -> check_file q {s with body = Sys_ast.Skip});
  rejects "duplicated program mutation" (fun () ->
    check_file q {s with body = Sys_ast.Seq (s.body, s.body)});
  let rec unguard = function
    | Sys_ast.Guard (_, b) -> unguard b
    | Seq (a, b) -> Sys_ast.Seq (unguard a, unguard b)
    | ForRange (v, lo, hi, period, b) -> Sys_ast.ForRange (v, lo, hi, period, unguard b)
    | b -> b in
  rejects "erased guard mutation" (fun () -> check_file q {s with body = unguard s.body});
  rejects "missing gadget mutation" (fun () -> check_file q {s with gadgets = []});
  let altered = List.map (fun (g : Sys_ast.gadget) -> {g with gbody = Sys_ast.Skip}) s.gadgets in
  rejects "erased gadget mutation" (fun () -> check_file q {s with gadgets = altered});
  rejects "duplicate program overwrite" (fun () -> ignore (Qppm_parse.parse_file
    "program[q: 1, c: 0]:\n  frame X data[0]\nprogram[q: 1, c: 0]:\n  skip\n"));
  rejects "misspelled entry point" (fun () -> ignore (Qppm_parse.parse_file
    "progam[q: 1, c: 0]:\n  frame X data[0]\n"));
  let library = {source with prog_body = None; prog_qubits = None; prog_bits = None} in
  let qlib, slib = compile Rules2.default_machine [] library in
  check "library keeps gadgets and empty program"
    (qlib.body = Qec_ast.Skip && slib.body = Sys_ast.Skip && slib.gadgets <> []);
  let explicit = {source with prog_body = Some Qppm_ast.Nop} in
  let _, empty = compile Rules2.default_machine [] explicit in
  check "explicit skip remains an entry point" (empty.body = Sys_ast.Skip);
  let c = Rules2.ctx2_of Code.steane in
  c.last_out <- Some {Sys_ast.rreg = Sys_ast.CScratch; rbase = Lit 0; rlen = Lit 1};
  rejects "split without its surgery ancilla" (fun () ->
    ignore (Rules2.lower c (Qec_ast.Stmt (Qec_ast.Split None))));
  print_endline "Program completeness controls passed (including erasure mutations)."

let rec sources dir =
  Sys.readdir dir |> Array.to_list |> List.sort compare |> List.concat_map (fun name ->
    let path = Filename.concat dir name in
    if Sys.is_directory path && not (Filename.check_suffix path ".qppm") then sources path
    else if Filename.check_suffix path ".qppm" &&
      Sys.file_exists (Filename.remove_extension path ^ ".machine") then [path] else [])

let corpus root =
  let paths = sources root in
  check "empty corpus" (paths <> []);
  let programs = ref 0 and libraries = ref 0 and failed = ref 0 in
  List.iter (fun path ->
    try
      let original = Artifact_io.read_file path in
      let source = Qppm_parse.parse_file original in
      let fields = Machine_decl.required_of_text
        (Artifact_io.read_file (Filename.remove_extension path ^ ".machine")) in
      let m = Rules2.machine_of_kvs fields in
      let factory = Factory_decl.of_text
        (Artifact_io.read_file (Filename.remove_extension path ^ ".machine")) in
      let _, s = compile ?factory m fields source in
      let kind = if Option.is_none source.prog_body then (incr libraries; "LIBRARY")
        else (incr programs; if swork s.body then "PROGRAM" else "EXPLICIT EMPTY PROGRAM") in
      Printf.printf "%s %s: %d system gadgets, body=%s\n%!" kind path
        (List.length s.gadgets) (if swork s.body then "nonempty" else "skip");
      if Filename.basename path = "cuccaro.qppm" then begin
        let harness = {source with prog_qubits = Some (Lit 5); prog_bits = Some (Lit 0);
          prog_body = Some (Qppm_ast.Call ("ccAdder", [Lit 2; Lit 0], Qppm_ast.MapId))} in
        let _, run = compile ?factory m fields harness in
        check "Cuccaro entry point lost" (scalls run.body = ["ccAdder"]);
        (match run.body with
         | Sys_ast.Call ("ccAdder", _, _) -> ()
         | _ -> failwith "Cuccaro harness should retain its adder call");
        let adder = List.find (fun (g : Sys_ast.gadget) -> g.gname = "ccAdder") run.gadgets in
        check "Cuccaro has zero span" (fold adder.gspan <> Lit 0);
        check "Cuccaro adder body is empty" (swork adder.gbody);
        Printf.printf "  Cuccaro harness: ccAdder(2,0), five logical data wires; call and body retained.\n%!"
      end;
      check "source changed during audit; rerun" (Artifact_io.read_file path = original)
    with exn -> incr failed; Printf.printf "FAIL %s: %s\n%!" path (Printexc.to_string exn)) paths;
  Printf.printf "System corpus: %d programs, %d libraries, %d failures. No artifacts written.\n%!"
    !programs !libraries !failed;
  check "corpus failures" (!failed = 0)

let () =
  controls ();
  closed_program_controls ();
  match Array.to_list Sys.argv with
  | [_] -> ()
  | [_; "--closed-program-source"; path] ->
      let before = Artifact_io.read_file path in
      let original = Qppm_parse.parse_file before in
      let projected,dropped = Data_footprint.closed_program before in
      let selected = Qppm_parse.parse_file projected in
      Printf.printf "Closed program census: %d declarations, %d retained, %d removed; %d source bytes, %d projected bytes.\nRetained: %s\nRemoved: %s\n%!"
        (List.length original.gadgets) (List.length selected.gadgets) (List.length dropped)
        (String.length before) (String.length projected)
        (String.concat ", " (List.map (fun (g : Qppm_ast.gadget) -> g.gname) selected.gadgets))
        (String.concat ", " dropped);
      check "source changed during closed-program census" (Artifact_io.read_file path = before);
      print_endline "Read-only projection census; no artifact written and no placement or resource admission claimed."
  | [_; root] -> corpus root
  | _ -> failwith "usage: program_completeness [Examples-directory | --closed-program-source INPUT.qppm]"
