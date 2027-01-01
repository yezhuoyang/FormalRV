open Formalrv_compile

let check label ok = if not ok then failwith ("entry contract: " ^ label)

let refused ?(reason = "entry contract:") source =
  try
    ignore (Qppm_entry_contract.wrap source);
    false
  with Failure message -> String.starts_with ~prefix:reason message

let source =
  {|params n
gadget qecEntryContract0():
  frame X q[0]
gadget readout():
  measure Z q[0] -> c[0]
program[q: n, c: n]:
  prepare |Y+> -> anc[0]
  measure Z q[0] Z anc[0] -> m[0]
  when m[0]:
    frame X q[0]
  readout() @ id()
spec program:
  requires 1 <= n
|}

(* Test-only machine: the comparison stops at template expansion, before
   scheduling. These values are not inputs to either paper audit. *)
let machine =
  Sysc_machine.of_text
    {|machine {
  qubits: 1000000 total, factories: 1 total, max_parallel_gates: 100000 total,
  decoders: 64 total, classical_data_bandwidth: 100000 bits/us,
  qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us,
  gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns,
  route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns,
  magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns
}
spec factory_y:
  resource { output_qubits: 9 total, workspace_qubits: 2 total, latency: 500 ns,
    gates: 1 total, decoders: 1 total, classical_data_bandwidth: 8 bits/us,
    qubit_routing_bandwidth: 2 qubits/us }
|}

let code = Code.resolve ~declared:[] "surface" 3
let lowerers = [ Qec_lowering.Chain; Qec_lowering.R1 "entry contract regression" ]

let lower label lowering file =
  let r = Qec_lowering.compile_with lowering code file in
  check
    (label ^ ": lowering has no unresolved or lost operations")
    (r.Rules1.refusals = [] && r.unresolved = []
    && Qec_ast.drops_lost r.drops = 0
    && r.drops.anc_unprepared = 0);
  r.file

let expanded (file : Qec_ast.qec_file) =
  Sysc_expand.expand_file ~code ~machine ~data_family:"LogicData" ~data_blocks:(Option.get file.prog_q) file

let unit_named name (expanded : Sysc_expand.expanded) =
  List.find (fun (u : Sysc_ir.unit_) -> u.uname = name) expanded.units

(* Reuse the compiler's ABI projection and capture-aware substitution; do not
   introduce a test interpreter for either QEC or System operations. *)
let compare_expansion label original wrapped entry =
  let original_ir = expanded original and wrapped_ir = expanded wrapped in
  let entry_gadget = List.find (fun (g : Qec_ast.gadget) -> g.gname = entry) wrapped.gadgets in
  let bindings =
    match wrapped.body with
    | Qec_ast.Call (name, args) when name = entry -> (
        match Qec_call_arguments.project_identity entry_gadget.gformals args with
        | Ok bindings -> List.map (fun (name, value) -> (Expand_env.rename_formal name, value)) bindings
        | Error why -> failwith (label ^ ": entry ABI: " ^ why))
    | _ -> failwith (label ^ ": top-level entry must be exactly one unconditional call")
  in
  let expected = Sysc_ir.map_idx_prog Gexpr.fold (unit_named "program" original_ir).ubody in
  let actual =
    Sysc_ir.map_idx_prog Gexpr.fold (Unit_rewrites.subst_prog bindings (unit_named entry wrapped_ir).ubody)
  in
  if actual <> expected then begin
    Printf.eprintf "%s: original expansion\n%s\nwrapped expansion\n%s\n%!" label
      (String.concat "\n" (Sysc_ir.prog_lines "  " expected))
      (String.concat "\n" (Sysc_ir.prog_lines "  " actual));
    failwith (label ^ ": expanded operations, records, scopes or allocation groups changed")
  end;
  List.iter
    (fun (g : Qec_ast.gadget) ->
      check
        (label ^ ": existing gadget expansion remains unchanged: " ^ g.gname)
        (unit_named g.gname original_ir = unit_named g.gname wrapped_ir))
    original.gadgets

let compare_totals label inputs (original : Qec_ast.qec_file) (wrapped : Qec_ast.qec_file) =
  let value e = Gexpr.idx_eval (fun name -> List.assoc name inputs) e in
  List.iter
    (fun (name, get) ->
      check
        (label ^ ": unchanged program " ^ name)
        (value (get original.ftotals) = value (get wrapped.ftotals)))
    [
      ("qubit total", fun (t : Qec_ast.totals) -> t.t_qubits);
      ("syndrome/record total", fun t -> t.t_bits);
      ("physical workspace total", fun t -> t.t_anc);
    ]

let check_preserved label source inputs =
  let original = Qppm_parse.parse_file source in
  let wrapped = Qppm_entry_contract.wrap source in
  List.iter
    (fun lowering ->
      let original = lower label lowering original and actual = lower label lowering wrapped.file in
      check
        (label ^ ": program declarations preserved")
        (original.prog_q = actual.prog_q && original.prog_c = actual.prog_c && original.params = actual.params
       && original.witness = actual.witness);
      compare_expansion label original actual wrapped.entry;
      List.iter (fun values -> compare_totals label values original actual) inputs)
    lowerers

let record_source =
  {|params n
program[q: 2, c: 2]:
  measure Z q[0] -> c[0]
  measure X q[1] -> m[0]
  when c[0]:
    frame X q[0]
  when m[0]:
    frame Z q[1]
  measure Z q[1] -> m[0]
  when c[0]:
    frame Z q[0]
  when m[0]:
    frame X q[1]
  parity m[1] <- ⊕ j < 1 . (c[j] ∧ n != 0)
  when m[1]:
    frame Z q[1]
spec program:
  requires 0 < n
|}

let private_source =
  {|params n
program[q: 2, c: 1]:
  prepare |Y+> -> anc[0]
  for 0 <= j < n:
    frame Z anc[0]
    prepare |Y+> -> anc[1]
    measure X anc[1] -> m[0]
    measure X anc[0] -> m[1]
    frame Z anc[0]
  measure X anc[0] -> c[0]
spec program:
  requires 0 <= n
|}

let shifted_source =
  {|params n
gadget leaf(k):
  prepare |Y+> -> anc[2]
  measure Z q[k] Z anc[2] -> m[0]
  when m[0]:
    frame X q[k]
  measure Z q[k] -> c[0]
gadget nested(k):
  @ shift(1):
    leaf(k) @ shift(1)
program[q: n+4, c: 2]:
  prepare |Y+> -> anc[0]
  measure Z q[0] Z anc[0] -> c[1]
  nested(n) @ shift(1)
  when c[1]:
    frame Z q[0]
spec program:
  requires 0 <= n
|}

let contract_source clauses =
  "params n\nprogram[q: 2, c: 1]:\n  measure Z q[0] -> c[0]\nspec program:\n  requires " ^ clauses ^ "\n"

let attached lowering wrapped =
  let file = lower "contract attachment" lowering wrapped.Qppm_entry_contract.file in
  fst (Qec_requires.attach ~source:wrapped.source file)

let entry_requires entry (file : Qec_ast.qec_file) =
  (List.find (fun (g : Qec_ast.gadget) -> g.gname = entry) file.gadgets).grequires

let specialization_controls () =
  let source = contract_source "1 <= n ∧ (∀ i < n . T[i] < n+1)" in
  let wrapped = Qppm_entry_contract.wrap source in
  let bindings = [ ("n", 3) ] in
  let specialized, _ = Qppm_specialize.apply ~bindings wrapped.file in
  List.iter
    (fun lowering ->
      let file = lower "specialized entry" lowering specialized in
      let file, _ = Qec_requires.attach ~source:wrapped.source file in
      let actual = Qppm_entry_contract.specialize ~entry:wrapped.entry ~bindings file in
      let expected =
        Requires.subst [ ("n", Gexpr.Lit 3) ] (List.assoc "program" (Requires.of_qppm_text source))
      in
      check "specialized global disappears from runtime parameters" (not (List.mem "n" actual.params));
      check "specialization retains quantified table obligations at the concrete bound"
        (entry_requires wrapped.entry actual = expected);
      check "specialized contract survives QEC round trip"
        (entry_requires wrapped.entry (Qec_text_input.parse (Qec_print.render actual)) = expected);
      let shadowed = Qppm_entry_contract.wrap (contract_source "(∀ n < n . T[n] < 5)") in
      let shadowed_file = attached lowering shadowed in
      check "specialization refuses a global that shadows a quantified binder"
        (try
           ignore (Qppm_entry_contract.specialize ~entry:shadowed.entry ~bindings shadowed_file);
           false
         with Failure _ -> true);
      let overflow = Qppm_entry_contract.wrap (contract_source "n*n < 5 ∧ 1 <= n") in
      let overflow_file = attached lowering overflow in
      let dropped = ref [] in
      let kept =
        Qppm_entry_contract.specialize ~entry:overflow.entry
          ~bindings:[ ("n", max_int) ]
          ~on_drop:(fun clause -> dropped := Requires.clause_text clause :: !dropped)
          overflow_file
      in
      check "specialization reports exactly the overflowing conjunct"
        (List.length !dropped = 1 && String.length (List.hd !dropped) > 0);
      check "specialization keeps the conjuncts that still fold"
        (entry_requires overflow.entry kept
        = Requires.subst
            [ ("n", Gexpr.Lit max_int) ]
            (List.tl (List.assoc "program" (Requires.of_qppm_text (contract_source "n*n < 5 ∧ 1 <= n"))))))
    lowerers

let dimension_controls () =
  let source =
    {|params n
gadget original():
  frame X q[0]
spec original:
  requires n <= dim
program[q: n, c: n+2]:
  original() @ id()
spec program:
  requires 1 <= n ∧ n <= dim ∧ (∀ i < n . T[i] < dim) ∧ unknownPredicate(n)
|}
  in
  let wrapped = Qppm_entry_contract.wrap source in
  let width = Gexpr.fold (Gexpr.Add (Gexpr.Var "n", Gexpr.Add (Gexpr.Var "n", Gexpr.Lit 2))) in
  check "dimension comes from both parsed QPPM header bounds" (wrapped.dimension = Some width);
  let spec text =
    List.find
      (fun b -> Program_source.head_kind b = Program_source.Spec "program")
      (Program_source.blocks text)
  in
  check "dimension binding preserves the complete original specification text"
    (spec source = spec wrapped.source);
  let expected = Requires.subst [ ("dim", width) ] (List.assoc "program" (Requires.of_qppm_text source)) in
  List.iter
    (fun lowering ->
      let file = attached lowering wrapped in
      let bound = Qppm_entry_contract.bind_dimension ~entry:wrapped.entry ~dimension:wrapped.dimension file in
      check "entry carries every readable clause with the derived dimension"
        (entry_requires wrapped.entry bound = expected);
      check "dimension binding leaves original gadget contracts unchanged"
        (List.filter (fun (g : Qec_ast.gadget) -> g.gname <> wrapped.entry) bound.gadgets
        = List.filter (fun (g : Qec_ast.gadget) -> g.gname <> wrapped.entry) file.gadgets);
      check "derived dimension survives QEC round trip"
        (entry_requires wrapped.entry (Qec_text_input.parse (Qec_print.render bound)) = expected);
      let specialized, _ = Qppm_specialize.apply ~bindings:[ ("n", 3) ] wrapped.file in
      let file = lower "dimension specialization" lowering specialized in
      let file, _ = Qec_requires.attach ~source:wrapped.source file in
      let bound = Qppm_entry_contract.bind_dimension ~entry:wrapped.entry ~dimension:wrapped.dimension file in
      let actual = Qppm_entry_contract.specialize ~entry:wrapped.entry ~bindings:[ ("n", 3) ] bound in
      check "global specialization also specializes the derived dimension"
        (entry_requires wrapped.entry actual = Requires.subst [ ("n", Gexpr.Lit 3) ] expected);
      let false_contract = Qppm_entry_contract.wrap (contract_source "dim = 1") in
      let file = attached lowering false_contract in
      let bound =
        Qppm_entry_contract.bind_dimension ~entry:false_contract.entry ~dimension:false_contract.dimension
          file
      in
      check "a false dimension requirement is retained rather than discharged"
        (entry_requires false_contract.entry bound = Requires.parse "3 = 1"))
    lowerers;
  check_preserved "header-derived dimension" source [ [ ("n", 1) ]; [ ("n", 3) ] ];
  List.iter
    (fun (label, header, clause, reason) ->
      check label
        (refused ~reason
           ("params n\n" ^ header ^ ":\n  frame X q[0]\nspec program:\n  requires " ^ clause ^ "\n")))
    [
      ( "dimension refuses a missing classical header",
        "program[q: n]",
        "n < dim",
        "entry contract: dimension binding requires explicit" );
      ( "dimension refuses a non-runtime header input",
        "program[q: absent, c: 1]",
        "n < dim",
        "entry contract: program requirement reads a non-runtime scalar: absent" );
      ( "dimension refuses a circular header",
        "program[q: dim, c: 1]",
        "n < dim",
        "entry contract: program requirement reads a non-runtime scalar: dim" );
      ( "dimension refuses quantified dim capture",
        "program[q: n, c: 1]",
        "(∀ dim < n . dim < n)",
        "entry contract: dimension binding would capture" );
      ( "dimension refuses capture of a header scalar",
        "program[q: n, c: 1]",
        "(∀ n < 2 . n < dim)",
        "entry contract: dimension binding would capture" );
    ];
  (* Resource_expr intentionally has no sum surface form. Exercise the guard
     directly on the existing AST instead of confusing parser refusal with it. *)
  let sum_clause =
    {
      Requires.qvars = [];
      premise = [];
      disj =
        [
          {
            Requires.rel = Requires.Lt;
            lhs = Gexpr.Sum ("n", Gexpr.Lit 2, Gexpr.Var "dim");
            rhs = Gexpr.Lit 9;
          };
        ];
    }
  in
  check "dimension refuses internal sum binder capture"
    (try
       ignore (Qppm_entry_contract.dimension_clauses width [ sum_clause ]);
       false
     with Failure message ->
       String.starts_with ~prefix:"entry contract: dimension binding requires binder-free" message);
  check "dimension cannot be supplied as a runtime parameter"
    (refused ~reason:"entry contract: reserved semantic dim"
       "params n, dim\nprogram[q: n, c: 1]:\n  frame X q[0]\nspec program:\n  requires n < dim\n")

let () =
  let wrapped = Qppm_entry_contract.wrap source in
  check "fresh name avoids source collision" (wrapped.entry = "qecEntryContract1");
  check "one parsed clause" (wrapped.parsed_clauses = 1);
  check "source program contract remains available to layout analysis"
    (List.mem_assoc "program" (Requires.of_qppm_text wrapped.source));
  check "wrapper has a source-formals entry"
    (List.assoc wrapped.entry (Qec_requires.source_formals wrapped.source) = []);
  List.iter
    (fun lowering ->
      let r = Qec_lowering.compile_with lowering code wrapped.file in
      check "actual QEC lowering succeeds"
        (r.Rules1.refusals = [] && r.unresolved = []
        && Qec_ast.drops_lost r.drops = 0
        && r.drops.anc_unprepared = 0);
      let file, _ = Qec_requires.attach ~source:wrapped.source r.file in
      let entry = List.find (fun (g : Qec_ast.gadget) -> g.gname = wrapped.entry) file.gadgets in
      let expected = List.assoc "program" (Requires.of_qppm_text source) in
      check "entry carries every readable program clause"
        (List.for_all (fun c -> List.mem c entry.grequires) expected);
      let printed = Qec_print.render file in
      let reread = Qec_text_input.parse printed in
      let entry = List.find (fun (g : Qec_ast.gadget) -> g.gname = wrapped.entry) reread.gadgets in
      check "entry requires survive generated QEC round trip"
        (List.for_all (fun c -> List.mem c entry.grequires) expected))
    lowerers;
  check_preserved "preparation and nested measurement" source [ [ ("n", 1) ]; [ ("n", 5) ] ];
  check_preserved "distinct C/M cells, overwrite and parity" record_source [ [ ("n", 1) ]; [ ("n", 3) ] ];
  check_preserved "inherited preparation and loop-local temporary" private_source
    [ [ ("n", 0) ]; [ ("n", 1) ]; [ ("n", 4) ] ];
  check_preserved "nested shifted calls and private frames" shifted_source
    [ [ ("n", 0) ]; [ ("n", 2) ]; [ ("n", 5) ] ];
  specialization_controls ();
  dimension_controls ();
  check "missing specification refuses"
    (refused ~reason:"entry contract: exactly one source program specification"
       "program[q: 1, c: 1]:\n  frame X q[0]\n");
  check "unreadable requirements do not become a complete contract"
    (refused ~reason:"entry contract: the program has no readable requires clauses"
       "program[q: 1, c: 1]:\n  frame X q[0]\nspec program:\n  requires unknownPredicate(n)\n");
  check "duplicate program specifications refuse"
    (refused ~reason:"entry contract: exactly one source program specification"
       (source ^ "spec program:\n  requires n < 5\n"));
  check "undeclared free scalar refuses" (refused (contract_source "n < absent"));
  check "program placement binder refuses"
    (refused ~reason:"entry contract: program placement binders"
       "params n\nprogram[q: n, c: 1]:\n  frame X q[0]\nspec program:\n  ∀ base < dim .\n  requires 0 < n\n");
  let unknown =
    Qppm_entry_contract.wrap
      "params n\nprogram[q: n, c: 1]:\n  qecEntryContract0()\nspec program:\n  requires 0 < n\n"
  in
  check "fresh wrapper cannot capture an unresolved source call target" (unknown.entry = "qecEntryContract1");
  let entry = List.find (fun (g : Qppm_ast.gadget) -> g.gname = unknown.entry) unknown.file.gadgets in
  check "unresolved call remains unresolved in the original body"
    (entry.gbody = Qppm_ast.Call ("qecEntryContract0", [], Qppm_ast.MapId));
  print_endline
    "entry contract: both QEC lowerers preserve expanded operations, C/M records, private preparation \
     scopes, shifted calls and allocation totals; attachment, header-derived dimension, round trips, \
     specialization and refusal/freshness controls passed"
