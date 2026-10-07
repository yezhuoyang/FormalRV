open Formalrv_compile
open Gexpr
open Qec_ast

let check label ok = if not ok then failwith ("QEC family extent: " ^ label)
let family count = FFam(Code.five_qubit.Code.name,count,"LogicData")
let gadget = {grequires=[]; gmagic_in = [];gname="touchSized";gformals=[family (Var "n"); FIdx "n"];
  gtotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 3};
  gbody=Stmt(Frame[{lfam="LogicData";patch=Sub(Var "n",Lit 1);logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None}])}
let source available argument : qec_file =
  {params=[];witness=[];codes=[Code.five_qubit];fsurgery = []; merged_decls=[];gadgets=[gadget];
   prog_formals=[family available];prog_q=Some available;prog_c=Some(Lit 0);
   prog_anc=Some(Lit 0);ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=available};
   body=Call("touchSized",[Var "LogicData";argument])}

let machine latency = Printf.sprintf
  "machine { qubits: 15 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 7 bits/us, qubit_routing_bandwidth: 6 qubits/us, ancilla_bandwidth: 4 qubits/us, gate1q_ns: 40 ns, gate2q_ns: 95 ns, measure_ns: 750 ns, reset_ns: 500 ns, route_latency_ns: 1500 ns, decoder_latency_ns: 17000 ns, magic_state_latency_ns: 150000 ns, pauli_frame_update_ns: %d ns }\n"
  latency
let spec latency = Printf.sprintf
  "spec touchSized:\n  resource { qubits: 15 total, runtime: %d ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\nspec program:\n  resource { qubits: 15 total, runtime: %d ns }\n"
  latency latency
let compile latency input =
  let fields=Machine_decl.required_of_text (machine latency) in
  Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text (spec latency)) Code.five_qubit input
let admit input = Qec_call_arguments.validate_families ~code:Code.five_qubit.Code.name input

let () =
  let good=source (Lit 3) (Lit 2) in
  check "callee may use a prefix of caller family" (admit good = Ok ());
  let symbolic = { (source (Var "k") (Var "k")) with params=["k"];witness=["k",2] } in
  check "simultaneous scalar substitution before extent comparison" (admit symbolic = Ok ());
  let outer={gadget with gname="outer";gformals=[FIdx "k";family (Var "k")];
    gbody=Call("touchSized",[Var "LogicData";Var "k"])} in
  check "nested caller uses its own scalar scope"
    (admit {good with gadgets=[gadget;outer];body=Call("outer",[Lit 3;Var "LogicData"])} = Ok ());
  let bad=source (Lit 1) (Lit 2) in
  let controls=["oversized family",bad;
    "zero-trip does not hide incompatible declaration",{bad with body=ForRange("i",Lit 0,Lit 0,bad.body)};
    "guard does not hide incompatible declaration",{bad with body=Guard([],bad.body)};
    "unexecuted gadget checked",{good with gadgets=[gadget;
       {outer with gformals=[family (Lit 1)];gbody=bad.body} ]};
    "witness is not a universal extent proof",{(source (Lit 1) (Var "k")) with
       params=["k"];witness=["k",1]}] in
  List.iter (fun (label,input) ->
    match compile 80 input with
    | _ -> check (label ^ " accepted") false
    | exception Rules2.Refuse2 message -> check label
        (List.length (Str.split_delim (Str.regexp_string "extent fits") message) = 2)) controls;
  for required=0 to 8 do for available=0 to 8 do
    check "constant extents agree with natural inequality"
      (Result.is_ok (admit (source (Lit available) (Lit required))) = (required <= available))
  done done;
  let deferred=ref 0 in
  let audit input = Qec_call_arguments.validate_families
    ~on_unproved_extent:(fun _->incr deferred;Ok ()) ~code:Code.five_qubit.Code.name input in
  for required=0 to 8 do for available=0 to 8 do
    check "audit mode never defers a known false extent"
      (Result.is_ok (audit (source (Lit available) (Lit required))) = (required <= available))
  done done;
  check "constant obligations were never deferred" (!deferred=0);
  check "audit mode explicitly defers an unresolved symbolic extent"
    (audit {(source (Lit 1) (Var "k")) with params=["k"];witness=["k",1]}=Ok () && !deferred=1);
  List.iter (fun latency ->
    let output=compile latency good in
    check "complete scalar call survives"
      (output.Sys_ast.body=Sys_ast.Call("touchSized",[Lit 2;Lit 0],Lit 0));
    if Array.length Sys.argv=2 then begin
      let base=Filename.concat Sys.argv.(1) ("extent" ^ string_of_int latency) in
      List.iter (fun (ext,text) -> Artifact_io.write_file (base ^ ext) text)
        [".qec",Qec_print.render good;".machine",machine latency;".sysspec",spec latency;
         ".sysprog",Sys_ast.render output]
    end) [80;140];
  Printf.printf "QEC family extent: 81 inequalities, symbolic/nested substitution, %d rejected controls and 2 compiled profiles passed\n"
    (List.length controls)
