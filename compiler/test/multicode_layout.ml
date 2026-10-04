open Formalrv_compile
open Gexpr
open Qec_ast

let check name yes = if not yes then failwith("multi-code layout: " ^ name)
let rejection_count=ref 0
let source_text = "code steane d=3\nprogram[q: 3, c: 2]:\n  measure X data[0] Z data[2] -> c[0]\n  when c[0]:\n    frame X data[2]\n  for 0 <= i < 2:\n    measure Z data[i] -> c[1]\n"
let layout_text = "Memory steane d=3 wires=[0,2)\nProcessor surface d=5 wires=[2,3)\n"
let source=Qppm_parse.parse_file source_text
let layout=Code_layout.parse ~declared:[] layout_text
let machine_text = "machine { qubits: 2000 total, factories: 1 total, max_parallel_gates: 8 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: 500 ns, route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n"
let spec_for names = "spec program:\n  resource { qubits_min: 0 total, qubits: 2000 total, runtime_min: 0 ns, runtime: 1000000000 ns }\n" ^
  String.concat "\n" (List.map (fun name ->
  "spec " ^ name ^ ":\n  resource { qubits: 2000 total, runtime: 1000000000 ns, gates: 8 total, factories: 1 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }")
  names) ^ "\n"
let spec_text=spec_for ["surfaceRound__Steane";"surfaceRound__Surface";"surfaceRoundLogicalAncilla__Steane"]
let rec statements = function
  | Skip | Call _ -> [] | Stmt s -> [s]
  | Seq(a,b) -> statements a @ statements b
  | ForRange(_,_,_,b) | Guard(_,b) -> statements b
let rejected name f =
  let refused=try f ();false with
    | Code_layout.Invalid _ | Qec_families.Invalid _ | Rules1.Refuse1 _ | Rules2.Refuse2 _ -> true in
  check name refused; incr rejection_count
let rec map_statements f = function
  | Stmt s -> Stmt(f s) | Seq(a,b)->Seq(map_statements f a,map_statements f b)
  | ForRange(v,l,h,b)->ForRange(v,l,h,map_statements f b)
  | Guard(g,b)->Guard(g,map_statements f b) | p->p
(* The .qec stage is printed as prepare_qec prints it; R2 and the .sysprog printer run under
   the canonical spelling, as qec_sys enables it. *)
let canon f = Canon_emit.enable (); Fun.protect ~finally:Canon_emit.disable f

let () =
  let result=Rules1.compile ~layout Code.steane source in
  check "no dropped operations" (result.refusals=[] && drops_lost result.drops=0 && result.unresolved=[]);
  let text=Qec_print.render result.file in
  let parsed=Qec_text_input.parse text in
  check "deterministic text roundtrip" (Qec_print.render parsed=text);
  let fs=Qec_families.admit parsed in
  check "complete disjoint physical footprint" (Qec_families.physical_width fs=Lit 39);
  check "processor follows two seven-qubit memory blocks" ((Qec_families.find fs "Processor").base=Lit 14);
  let first=List.find_map(function MergeOp(t,Some m)->Some(t,m)|_->None) (statements parsed.body) |> Option.get in
  let target,merged=first in
  check "source operands keep different code families" (List.map(fun f->f.lfam) target=["Memory";"Processor"]);
  check "surgery uses maximum participating distance" (merged.mout.hi=Lit 10);
  check "weighted parent checks: (6+24)*5" (List.exists(function
    | Extract(Lit 5,Some s)->fold(Sub(s.edst.hi,s.edst.lo))=Lit 150 | _->false) (statements parsed.body));
  let fields=Machine_decl.required_of_text machine_text in
  let sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec_text) Code.steane parsed) in
  check "system data bound retains both widths" (sys.Sys_ast.ftotals.t_data=Lit 39);
  check "both extraction circuits are emitted" (List.for_all(fun name ->
    List.exists(fun g->g.Sys_ast.gname=name) sys.gadgets) ["surfaceRound__Steane";"surfaceRound__Surface"]);
  List.iter(fun text->rejected "invalid layout rejected" (fun()->
    ignore(Code_layout.parse ~declared:[] text)))
    ["A steane d=3 wires=[0,2)\nB surface d=3 wires=[1,3)";
     "A steane d=3 wires=[0,1)\nB surface d=3 wires=[2,3)";
     "A steane d=3 wires=[0,1)\nA surface d=3 wires=[1,3)";
     "LogicalAncilla steane d=3 wires=[0,3)"];
  rejected "layout does not silently resize the source" (fun()->
    ignore(Rules1.compile ~layout Code.steane {source with prog_qubits=Some(Lit 4)}));
  rejected "AST entry point validates mapping ranges" (fun()->
    ignore(Rules1.compile ~layout:[{(List.hd layout) with lo=Lit 1}] Code.steane source));
  rejected "AST entry point refuses an empty mapping" (fun()->
    ignore(Rules1.compile ~layout:[] Code.steane source));
  rejected "a witness is not a family-containment proof" (fun()->
    ignore(Code_layout.resolve layout ~binders:[] (Var "i")));
  rejected "loops crossing family boundaries need specialization" (fun()->
    ignore(Code_layout.resolve layout ~binders:["i",Lit 0,Lit 3] (Var "i")));
  List.iter(fun file->rejected "invalid mapped QEC rejected" (fun()->ignore(Qec_families.admit file)))
    [{parsed with prog_q=Some(Lit 2)};
     {parsed with codes=[Code.steane]};
     {parsed with body=Stmt(Frame[{lfam="Processor";patch=Lit 1;logical=Lit 0;lkind=Qppm_ast.X;bound_depth=0}])};
     {parsed with body=Stmt(Frame[{lfam="Processor";patch=Lit 0;logical=Lit 1;lkind=Qppm_ast.X;bound_depth=0}])}];
  let wrong_width={parsed with body=map_statements(function
    | Extract(r,Some st)->Extract(r,Some{st with edst={st.edst with hi=Add(st.edst.hi,Lit 1)}})
    | s->s) parsed.body} in
  rejected "wrong weighted check workspace refused" (fun()->ignore(Rules2.compile
    ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields ~contracts:(System_contracts.of_text spec_text)
    Code.steane wrong_width));
  let calls_text="code steane d=3\ngadget joint():\n  measure X data[0] Z data[2] -> c[0]\nprogram[q: 3, c: 1]:\n  for 0 <= i < 2:\n    joint()\n" in
  let calls_source=Qppm_parse.parse_file calls_text in
  let calls=Rules1.compile ~layout Code.steane calls_source in
  check "retained fixed-layout gadget compiles" (calls.refusals=[] && calls.unresolved=[]);
  let calls_qec=Qec_text_input.parse(Qec_print.render calls.file) in
  let calls_spec=spec_text ^ "spec joint:\n  resource { qubits: 2000 total, runtime: 1000000000 ns, gates: 8 total, factories: 1 total, decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ancilla_bandwidth: 10000 qubits/us }\n" in
  let calls_sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text calls_spec) Code.steane calls_qec) in
  check "retained calls keep the full physical width" (calls_sys.ftotals.t_data=Lit 39);
  let y_text="code steane d=3\nprogram[q: 3, c: 1]:\n  prepare |Y+> -> anc[0]\n  measure Z data[2] Y anc[0] -> c[0]\n" in
  let y=Rules1.compile ~layout Code.steane (Qppm_parse.parse_file y_text) in
  let y_qec=Qec_text_input.parse(Qec_print.render y.file) in
  let y_sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec_text) Code.steane y_qec) in
  rejected "generated helper names cannot be shadowed" (fun()->
    let g={gname="surfaceRound__Steane";gformals=parsed.prog_formals;
      gbody=Skip;gtotals=parsed.ftotals} in
    ignore(Rules2.compile ~m:(Rules2.machine_of_kvs fields) Code.steane
      {parsed with gadgets=[g]}));
  let packed_text="code steane d=3\nprogram[q: 3, c: 1]:\n  measure Y data[0] Z data[1] X data[2] -> c[0]\n" in
  let packed_layout_text="Memory lp2 d=2 wires=[0,2)\nProcessor fivequbit d=3 wires=[2,3)\n" in
  let packed=Rules1.compile ~layout:(Code_layout.parse ~declared:[] packed_layout_text)
    Code.steane (Qppm_parse.parse_file packed_text) in
  let packed_qec=Qec_text_input.parse(Qec_print.render packed.file) in
  check "packed parents are deduplicated with code-specific check widths"
    (List.exists(function Extract(Lit 3,Some s)->fold(Sub(s.edst.hi,s.edst.lo))=Lit 24
      | _->false) (statements packed_qec.body));
  let packed_spec=spec_for
    ["surfaceRound__LP2";"surfaceRound__FiveQubit";"surfaceRoundLogicalAncilla__Steane"] in
  let packed_sys=canon(fun()->Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text packed_spec) Code.steane packed_qec) in
  check "packed and non-CSS families keep their actual physical widths"
    (packed_sys.ftotals.t_data=Lit 11);
  let same=Rules1.compile ~layout:(Code_layout.parse ~declared:[]
    "Memory steane d=3 wires=[0,2)\nProcessor steane d=3 wires=[2,3)\n") Code.steane source in
  let same_sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text (spec_for
      ["surfaceRound__Steane";"surfaceRoundLogicalAncilla__Steane"])) Code.steane same.file in
  check "same-code named families are also disjoint" (same_sys.ftotals.t_data=Lit 21);
  (* ── P2 (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3): layouts in the pass chain,
     symbolic family ranges and family-monomorphic shifted calls. ── *)
  check "a layout is routed through the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some layout) = Qec_lowering.Chain);
  (* The test directory: dune runs this from it; the VM harness runs it from the root. *)
  let here = Option.value ~default:"" (List.find_opt (fun prefix ->
    Sys.file_exists (prefix ^ "fixtures/yoked/YokedSurface2D_d3_w4.qec"))
    [ ""; "test/"; "compiler/test/" ]) in
  (* Literal layouts: the chain's bytes are R1's on the authored multicode examples. *)
  List.iter (fun (name, layout_name) ->
    let read file = Artifact_io.read_file (here ^ "../examples/multicode/" ^ file) in
    let src = Qppm_parse.parse_file (read (name ^ ".qppm")) in
    let lay = Code_layout.parse ~declared:src.Qppm_ast.codes_decl (read (layout_name ^ ".layout")) in
    let cname, d = match src.Qppm_ast.code_decl with Some x -> x | None -> ("surface", 3) in
    let code = Code.resolve ~declared:src.Qppm_ast.codes_decl cname d in
    let chain = Qec_print.render (Lower_passes.compile ~layout:lay code src).Rules1.file in
    let r1 = Qec_print.render (Rules1.compile ~layout:lay code src).Rules1.file in
    check ("chain equals R1 on examples/multicode/" ^ name) (chain = r1))
    [ "measurement", "measurement"; "transfer", "transfer"; "streaming", "transfer" ];
  let contains text sub =
    let n = String.length text and m = String.length sub in
    let rec at i = i + m <= n && (String.sub text i m = sub || at (i + 1)) in at 0 in
  let refused_with name sub f =
    match (try f (); None with
      | Code_layout.Invalid m | Qec_families.Invalid m | Rules1.Refuse1 m -> Some m) with
    | Some m when contains m sub -> incr rejection_count
    | Some m -> failwith ("multi-code layout: " ^ name ^ ": unexpected refusal: " ^ m)
    | None -> failwith ("multi-code layout: " ^ name ^ ": accepted") in
  (* A symbolic-width program over two families: Hot, surface d=3, and Cold, the P1 yoked
     fixture (k = 2).  `touch` is called at every Cold wire and calls `inner` at its own
     base, so both are placed in Cold; `hot` is placed in Hot. *)
  let yoked = (Qec_text_input.parse
    (Artifact_io.read_file (here ^ "fixtures/yoked/YokedSurface2D_d3_w4.qec"))).codes in
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let sym_text = "params expBase, top\ncode surface d=3\ngadget inner():\n  measure Z data[0] -> c[0]\n  when c[0]:\n    frame X data[0]\ngadget touch():\n  inner() @ shift(0)\n  measure X data[0] -> c[0]\ngadget hot():\n  measure Z data[0] -> c[0]\nprogram[q: top, c: 1]:\n  for 0 <= i < expBase:\n    hot() @ shift(i)\n  for expBase <= w < top:\n    touch() @ shift(w)\n" in
  let sym_layout_text = "Hot surface d=3 wires=[0, expBase)\nCold YokedSurface2D_d3_w4 d=12 wires=[expBase, top)\n" in
  let sym_src = { (Qppm_parse.parse_file sym_text) with Qppm_ast.codes_decl = yoked } in
  let sym_layout = Code_layout.parse ~declared:yoked sym_layout_text in
  check "symbolic endpoints parse"
    (List.map (fun (f : Code_layout.family) -> f.lo, f.hi) sym_layout
     = [ Lit 0, Var "expBase"; Var "expBase", Var "top" ]);
  check "a symbolic layout is routed through the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some sym_layout) = Qec_lowering.Chain);
  let placements = Data_footprint.assign sym_layout sym_src.gadgets sym_src.prog_body in
  let placed_in name family = match placements name with
    | Data_footprint.Placed f -> f.Code_layout.name = family | _ -> false in
  check "touch and the gadget it calls at its own base are placed in Cold"
    (placed_in "touch" "Cold" && placed_in "inner" "Cold");
  check "hot is placed in Hot" (placed_in "hot" "Hot");
  check "the footprint of touch is its one local wire, through inner"
    (match Data_footprint.footprint (Data_footprint.table sym_src.gadgets) "touch" with
     | Data_footprint.Known [ t ] -> t.Code_layout.tlo = Lit 0 && t.thi = Lit 0
     | _ -> false);
  let sym = Lower_passes.compile ~layout:sym_layout surface sym_src in
  check "the symbolic layout compiles without drops"
    (sym.refusals = [] && drops_lost sym.drops = 0 && sym.unresolved = []);
  let sym_out = Qec_print.render sym.file in
  let sym_qec = Qec_text_input.parse sym_out in
  check "symbolic QEC text round trip" (Qec_print.render sym_qec = sym_out);
  let sfs = Qec_families.admit ~allow_default:false sym_qec in
  check "Hot holds expBase blocks" (Code_layout.same (Qec_families.find sfs "Hot").count (Var "expBase"));
  check "Cold holds (top - expBase + 1)/2 blocks (k = 2)"
    (Code_layout.same (Qec_families.find sfs "Cold").count
       (Div (Add (Sub (Var "top", Var "expBase"), Lit 1), Lit 2)));
  let gadget name = List.find (fun g -> g.gname = name) sym_qec.gadgets in
  let factors_of name = List.concat_map Qec_operand_families.factors (statements (gadget name).gbody) in
  let local = Sub (Var data_base_formal, Var "expBase") in
  check "a placed gadget maps its wires by Cold from its data base and Cold's global LO"
    (List.exists (fun (f : lfactor) -> f.lfam = "Cold"
       && Code_layout.same f.patch (Div (local, Lit 2)) && Code_layout.same f.logical (Mod (local, Lit 2)))
       (factors_of "touch" @ factors_of "inner"));
  check "a gadget placed in Hot maps by Hot (k = 1)"
    (List.exists (fun (f : lfactor) -> f.lfam = "Hot"
       && Code_layout.same f.patch (Sub (Var data_base_formal, Lit 0)) && f.logical = Lit 0) (factors_of "hot"));
  let rec calls = function
    | Call (name, args) -> [ name, args ]
    | Seq (a, b) -> calls a @ calls b
    | ForRange (_, _, _, b) | Guard (_, b) -> calls b
    | _ -> [] in
  check "the call passes the Cold wire as the callee's data base"
    (List.exists (fun (name, args) -> name = "touch" && List.hd args = Var "w") (calls sym_qec.body));
  check "the gadget keeps the global family binding"
    (List.exists (function FFam (_, count, "Cold") -> Code_layout.same count (Qec_families.find sfs "Cold").count
       | _ -> false) (gadget "touch").gformals);
  check "an unprovable nonempty range is an obligation, not a refusal"
    (List.mem "layout: family Hot is nonempty: 0 < expBase" !Code_layout.obligations);
  (* Refusals of symbolic layouts and placed calls. *)
  let program body width = { (Qppm_parse.parse_file
    ("params top\ncode surface d=3\ngadget pair():\n  measure Z data[0] Z data[1] -> c[0]\ngadget single():\n  measure Z data[0] -> c[0]\nprogram[q: " ^ width ^ ", c: 1]:\n" ^ body)) with Qppm_ast.codes_decl = yoked } in
  let two = Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, top + 8)\n" in
  refused_with "a call whose footprint straddles two families" "straddles two code families"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface (program "  pair() @ shift(3)\n" "top + 8")));
  refused_with "a gadget placed in two families" "would be compiled for two code families"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface
       (program "  single() @ shift(1)\n  single() @ shift(5)\n" "top + 8")));
  refused_with "a call outside every family" "not provably inside one code family"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface (program "  single() @ shift(top + 8)\n" "top + 8")));
  refused_with "a symbolic width that is not the last HI" "program logical width must equal"
    (fun () -> ignore (Lower_passes.compile ~layout:two surface (program "  single() @ shift(5)\n" "top + 7")));
  refused_with "an endpoint naming no program parameter" "not a declared program parameter"
    (fun () -> ignore (Lower_passes.compile ~layout:(Code_layout.parse ~declared:yoked
       "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, top + 8 + n)\n") surface
       (program "  single() @ shift(5)\n" "top + 8")));
  refused_with "symbolic ranges must be contiguous" "contiguous"
    (fun () -> ignore (Code_layout.parse ~declared:yoked
       "Hot surface d=3 wires=[0, top)\nCold YokedSurface2D_d3_w4 d=12 wires=[top + 1, top + 8)\n"));
  refused_with "R1 still refuses shifted calls under a layout" "shifted calls need specialization"
    (fun () -> ignore (Rules1.compile ~layout:two surface (program "  single() @ shift(5)\n" "top + 8")));
  (* ── 2026-10-02: unproved layout obligations as executable `requires` conjuncts ── *)
  let has_clause (g : gadget) text = List.exists (fun c -> Requires.clause_text c = text) g.grequires in
  check "the nonempty obligations are carried as `requires` conjuncts of every gadget"
    (sym_qec.gadgets <> [] && List.for_all (fun g -> has_clause g "0 < expBase" && has_clause g "expBase < top") sym_qec.gadgets);
  check "a placed gadget's block index, proved at its call sites, is not carried"
    (List.for_all (fun g -> List.for_all (fun c -> not (contains (Requires.clause_text c) data_base_formal)) g.grequires)
       sym_qec.gadgets);
  let body_text = "params expBase, top\ncode surface d=3\ngadget g():\n  measure Z data[0] -> c[0]\nprogram[q: top, c: 1]:\n  for expBase <= w < top:\n    measure Z data[w] -> c[0]\n  for 0 <= v < expBase:\n    g() @ shift(v)\n" in
  let body_r = Lower_passes.compile ~layout:sym_layout surface
      { (Qppm_parse.parse_file body_text) with Qppm_ast.codes_decl = yoked } in
  let body_out = Qec_print.render body_r.Rules1.file in
  let body_qec = Qec_text_input.parse body_out in
  check "a carried `requires` reprints byte for byte" (Qec_print.render body_qec = body_out);
  let quantified = "(\xe2\x88\x80 w < top . expBase \xe2\x89\xa4 w \xe2\x86\x92 (w - expBase)/2 < (top - expBase + 1)/2)" in
  Printf.printf "program-body block-index obligation carried as: requires %s\n"
    (Requires.to_string (List.hd body_qec.gadgets).grequires);
  check "a program-body block index is carried, quantified over its loop binder"
    (has_clause (List.hd body_qec.gadgets) quantified);
  check "the staged compiler's fact reader keeps the quantified conjunct"
    (List.length (Sysc_lin.quantified_of (List.hd body_qec.gadgets).grequires) = 1);
  let lone = Lower_passes.compile ~layout:sym_layout surface
      { (Qppm_parse.parse_file "params expBase, top\ncode surface d=3\nprogram[q: top, c: 1]:\n  for expBase <= w < top:\n    measure Z data[w] -> c[0]\n")
        with Qppm_ast.codes_decl = yoked } in
  let lone_c = Qec_families.carry_obligations lone.Rules1.file in
  check "a file with no gadget has nowhere to carry the program's obligations: they are returned as lost"
    (lone_c.Qec_families.placed = [] && List.length lone_c.Qec_families.lost = 3);
  (* literal layouts: nothing to carry, so their bytes are unchanged *)
  List.iter (fun (name, layout_name) ->
    let read file = Artifact_io.read_file (here ^ "../examples/multicode/" ^ file) in
    let src = Qppm_parse.parse_file (read (name ^ ".qppm")) in
    let lay = Code_layout.parse ~declared:src.Qppm_ast.codes_decl (read (layout_name ^ ".layout")) in
    let cname, d = match src.Qppm_ast.code_decl with Some x -> x | None -> ("surface", 3) in
    let code = Code.resolve ~declared:src.Qppm_ast.codes_decl cname d in
    let file = (Lower_passes.compile ~layout:lay code src).Rules1.file in
    check ("a literal layout carries no conjunct: " ^ name) (List.for_all (fun g -> g.grequires = []) file.gadgets);
    (* L4's zeroB: every unshifted call the chain prints for a Global callee has data base `0` *)
    let placements = Data_footprint.assign lay src.Qppm_ast.gadgets src.Qppm_ast.prog_body in
    let global_calls = List.filter (fun (n, _) -> placements n = Data_footprint.Global)
        (calls file.body @ List.concat_map (fun g -> calls g.gbody) file.gadgets) in
    Printf.printf "examples/multicode/%s: %d call(s) to Global gadgets, data bases %s\n" name
      (List.length global_calls) (String.concat ", " (List.map (fun (n, a) -> n ^ ":" ^ pp (List.hd a)) global_calls));
    check ("every Global call prints data base 0: " ^ name)
      (List.for_all (fun (_, args) -> List.hd args = Lit 0) global_calls))
    [ "measurement", "measurement"; "transfer", "transfer"; "streaming", "transfer" ];
  (* ── 2026-10-02: a Free gadget calls only Free gadgets (L4 `callAdm`) ── *)
  let lit_two = Code_layout.parse ~declared:yoked
      "Hot surface d=3 wires=[0, 2)\nCold YokedSurface2D_d3_w4 d=12 wires=[2, 6)\n" in
  let free_src = { (Qppm_parse.parse_file
      "params n\ncode surface d=3\ngadget h():\n  prepare |T> -> ancilla[0]\n  measure Z ancilla[0] -> c[0]\ngadget g():\n  h()\ngadget pair():\n  measure Z data[0] Z data[1] -> c[0]\nprogram[q: 6, c: 1]:\n  g() @ shift(2)\n  h()\n  pair()\n")
      with Qppm_ast.codes_decl = yoked } in
  let free_pl = Data_footprint.assign lit_two free_src.Qppm_ast.gadgets free_src.Qppm_ast.prog_body in
  check "a gadget with no data wire called at a nonzero offset is Free" (free_pl "g" = Data_footprint.Free);
  check "a gadget a Free gadget calls is Free too (it was Global: its other site is unshifted)"
    (free_pl "h" = Data_footprint.Free);
  check "a gadget with data wires called unshifted stays Global" (free_pl "pair" = Data_footprint.Global);
  let free_r = Lower_passes.compile ~layout:lit_two surface free_src in
  check "the Free closure compiles" (free_r.Rules1.refusals = [] && drops_lost free_r.Rules1.drops = 0);
  (* the composition disagrees with the callee's own footprint: a call skipped for its arity *)
  let odd = Qppm_parse.parse_file
      "code surface d=3\ngadget h():\n  measure Z data[0] -> c[0]\ngadget g():\n  h(1)\nprogram[q: 6, c: 1]:\n  g() @ shift(2)\n" in
  (match Data_footprint.assign lit_two odd.Qppm_ast.gadgets odd.Qppm_ast.prog_body "g" with
   | Data_footprint.Refused m when contains m "footprint composition disagrees" ->
       Printf.printf "refused as required: %s\n" m; incr rejection_count
   | _ -> failwith "multi-code layout: a Free gadget reaching a gadget with data wires was not refused");
  (* L4 selection itself: a Free unit refuses a call to a non-Free gadget *)
  let free_env = Lower_passes.selection_env ~placements:(fun _ -> Data_footprint.Global)
      ~placement:Data_footprint.Free { (Rules1.ctx_of_code surface) with Rules1.layout = Some lit_two } ~gadget:true in
  (match Lower_select.select free_env (Qppm_ast.Call ("pair", [], Qppm_ast.MapId)) with
   | Lower_ir.Stop m when contains m "(Free) may call only" -> incr rejection_count
   | _ -> failwith "multi-code layout: L4 admitted a call from a Free unit to a Global gadget");
  (* ── 2026-10-02: an unshifted Global call needs an offset L4's zeroB recognises ── *)
  let zero_src placement = { (Qppm_parse.parse_file
      ("params n\ncode surface d=3\ngadget pair():\n  measure Z data[0] Z data[1] -> c[0]\nprogram[q: 6, c: 1]:\n  pair()"
       ^ placement ^ "\n")) with Qppm_ast.codes_decl = yoked } in
  List.iter (fun placement ->
    let r = Lower_passes.compile ~layout:lit_two surface (zero_src placement) in
    check ("a zeroB offset compiles and prints data base 0:" ^ placement)
      (r.Rules1.refusals = [] && List.exists (fun (n, a) -> n = "pair" && List.hd a = Lit 0) (calls r.Rules1.file.body)))
    [ ""; " @ id()"; " @ shift(0)"; " @ shift(0*n)" ];
  refused_with "an offset that folds to 0 but is not zeroB" "not a syntactic zero"
    (fun () -> ignore (Lower_passes.compile ~layout:lit_two surface (zero_src " @ shift(n - n)")));
  if Array.length Sys.argv=2 then begin
    let path suffix=Filename.concat Sys.argv.(1) ("mixed" ^ suffix) in
    List.iter(fun(suffix,contents)->Artifact_io.write_file (path suffix) contents)
      [".qppm",source_text;".layout",layout_text;".qec",text;
       ".machine",machine_text;".sysspec",spec_text;".sysprog",canon(fun()->Sys_ast.render sys)];
    List.iter(fun(name,qppm,qec,spec,sys)->
      List.iter(fun(ext,contents)->Artifact_io.write_file
        (Filename.concat Sys.argv.(1) (name ^ ext)) contents)
        [".qppm",qppm;".qec",Qec_print.render qec;".layout",layout_text;
         ".machine",machine_text;".sysspec",spec;".sysprog",canon(fun()->Sys_ast.render sys)])
      ["calls",calls_text,calls_qec,calls_spec,calls_sys;"prepared",y_text,y_qec,spec_text,y_sys]
    ; List.iter(fun(ext,contents)->Artifact_io.write_file
        (Filename.concat Sys.argv.(1) ("packed" ^ ext)) contents)
        [".qppm",packed_text;".qec",Qec_print.render packed_qec;".layout",packed_layout_text;
         ".machine",machine_text;".sysspec",packed_spec;".sysprog",canon(fun()->Sys_ast.render packed_sys)]
  end;
  Printf.printf "Multi-code layout: PPM -> typed QEC -> SysProg; mixed widths/checks/distances, packed/non-CSS and same-code families, loops, conditional frames, retained calls, encoded preparation, chain = R1 on literal layouts, symbolic ranges with placed calls and %d refusal controls passed\n" !rejection_count
