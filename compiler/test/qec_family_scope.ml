open Formalrv_compile
open Gexpr
open Qec_ast

let check label ok = if not ok then failwith ("QEC family scope: " ^ label)
let family name = FFam(Code.five_qubit.Code.name,Lit 1,name)
let gadget = {grequires=[]; gmagic_in = [];gname="touch";gformals=[family "LogicData"];
  gtotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 1};
  gbody=Stmt(Frame[{lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None}])}
let source argument : qec_file =
  {params=[];witness=[];codes=[Code.five_qubit];fsurgery = []; merged_decls=[];gadgets=[gadget];
   prog_formals=[family "LogicData"];
   prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
   ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 1};
   body=Call("touch",[Var argument])}

let machine = "machine { qubits: 5 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 3 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 8 qubits/us, gate1q_ns: 30 ns, gate2q_ns: 75 ns, measure_ns: 600 ns, reset_ns: 500 ns, route_latency_ns: 1100 ns, decoder_latency_ns: 13000 ns, magic_state_latency_ns: 125000 ns, pauli_frame_update_ns: 30 ns }"
let spec = "spec touch:\n  resource { qubits: 5 total, runtime: 30 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\nspec program:\n  resource { qubits: 5 total, runtime: 30 ns }\n"
let compile ?(machine=machine) ?(spec=spec) source =
  let fields=Machine_decl.required_of_text machine in
  Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text spec) Code.five_qubit source

let () =
  let good=source "LogicData" in
  ignore (compile good);
  let cases = [
    "misspelled family", source "LogicDat";
    "swapped data/ancilla family", {(source "LogicalAncilla") with
      prog_formals=[family "LogicData";family "LogicalAncilla"]};
    "undeclared caller family", {good with prog_formals=[]};
    "wrong callee code", {good with gadgets=[{gadget with gformals=[FFam("Steane",Lit 1,"LogicData")]}]};
    "wrong caller code", {good with prog_formals=[FFam("Steane",Lit 1,"LogicData")]};
    "hidden zero-trip call", {good with body=ForRange("i",Lit 0,Lit 0,Call("touch",[Var "Typo"]))};
    "guarded unknown call", {good with body=Guard([SelBits(CRec,{lo=Lit 0;hi=Lit 0},0)],Call("absent",[]))};
    "uncalled invalid gadget", {good with gadgets=gadget :: [{gadget with gname="uncalled";
       gbody=Call("touch",[Var "LogicalAncilla"])}]};
    "duplicate gadget declaration", {good with gadgets=[gadget;gadget]}] in
  List.iter (fun (label,input) ->
    match compile input with
    | _ -> check (label ^ " was silently accepted") false
    | exception Rules2.Refuse2 _ -> ()) cases;
  check "full signature identity erasure"
    (Qec_call_arguments.project_identity
      [FIdx "n";family "LogicData";FIdx "m";family "LogicalAncilla"]
      [Var "m";Var "LogicData";Var "n";Var "LogicalAncilla"] =
      Ok ["n",Var "m";"m",Var "n"]);
  let large=List.fold_left (fun body _ -> Seq(body,good.body)) Skip
    (List.init 100000 Fun.id) in
  check "100000 calls inspected without expanding their bodies"
    (Qec_call_arguments.validate_families ~code:Code.five_qubit.Code.name
      {good with body=large} = Ok ());
  Printf.printf "QEC family scope: valid call, %d rejected controls, and 100000 structural call sites passed\n"
    (List.length cases);
  if Array.length Sys.argv=2 then
    List.iter (fun latency ->
      let change text = Str.global_replace (Str.regexp_string "30 ns")
        (string_of_int latency ^ " ns") text in
      let profile=Str.global_replace (Str.regexp_string "pauli_frame_update_ns: 30 ns")
        ("pauli_frame_update_ns: " ^ string_of_int latency ^ " ns") machine in
      let contract=change spec in
      let output=compile ~machine:profile ~spec:contract good in
      let base=Filename.concat Sys.argv.(1) ("frame" ^ string_of_int latency) in
      List.iter (fun (ext,text) -> Artifact_io.write_file (base ^ ext) text)
        [".qec",Qec_print.render good;".machine",profile;".sysspec",contract;
         ".sysprog",Sys_ast.render output]) [30;90]
