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
  let sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec_text) Code.steane parsed in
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
    ignore(Rules1.compile ~layout Code.steane {source with prog_qubits=Some(GLit 4)}));
  rejected "AST entry point validates mapping ranges" (fun()->
    ignore(Rules1.compile ~layout:[{(List.hd layout) with lo=1}] Code.steane source));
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
  let calls_sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text calls_spec) Code.steane calls_qec in
  check "retained calls keep the full physical width" (calls_sys.ftotals.t_data=Lit 39);
  let y_text="code steane d=3\nprogram[q: 3, c: 1]:\n  prepare |Y+> -> anc[0]\n  measure Z data[2] Y anc[0] -> c[0]\n" in
  let y=Rules1.compile ~layout Code.steane (Qppm_parse.parse_file y_text) in
  let y_qec=Qec_text_input.parse(Qec_print.render y.file) in
  let y_sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec_text) Code.steane y_qec in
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
  let packed_sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text packed_spec) Code.steane packed_qec in
  check "packed and non-CSS families keep their actual physical widths"
    (packed_sys.ftotals.t_data=Lit 11);
  let same=Rules1.compile ~layout:(Code_layout.parse ~declared:[]
    "Memory steane d=3 wires=[0,2)\nProcessor steane d=3 wires=[2,3)\n") Code.steane source in
  let same_sys=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text (spec_for
      ["surfaceRound__Steane";"surfaceRoundLogicalAncilla__Steane"])) Code.steane same.file in
  check "same-code named families are also disjoint" (same_sys.ftotals.t_data=Lit 21);
  if Array.length Sys.argv=2 then begin
    let path suffix=Filename.concat Sys.argv.(1) ("mixed" ^ suffix) in
    List.iter(fun(suffix,contents)->Artifact_io.write_file (path suffix) contents)
      [".qppm",source_text;".layout",layout_text;".qec",text;
       ".machine",machine_text;".sysspec",spec_text;".sysprog",Sys_ast.render sys];
    List.iter(fun(name,qppm,qec,spec,sys)->
      List.iter(fun(ext,contents)->Artifact_io.write_file
        (Filename.concat Sys.argv.(1) (name ^ ext)) contents)
        [".qppm",qppm;".qec",Qec_print.render qec;".layout",layout_text;
         ".machine",machine_text;".sysspec",spec;".sysprog",Sys_ast.render sys])
      ["calls",calls_text,calls_qec,calls_spec,calls_sys;"prepared",y_text,y_qec,spec_text,y_sys]
    ; List.iter(fun(ext,contents)->Artifact_io.write_file
        (Filename.concat Sys.argv.(1) ("packed" ^ ext)) contents)
        [".qppm",packed_text;".qec",Qec_print.render packed_qec;".layout",packed_layout_text;
         ".machine",machine_text;".sysspec",packed_spec;".sysprog",Sys_ast.render packed_sys]
  end;
  Printf.printf "Multi-code layout: PPM -> typed QEC -> SysProg; mixed widths/checks/distances, packed/non-CSS and same-code families, loops, conditional frames, retained calls, encoded preparation and %d refusal controls passed\n" !rejection_count
