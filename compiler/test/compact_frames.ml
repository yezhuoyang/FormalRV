open Formalrv_compile
open Gexpr
open Sys_ast

let band slot = {rreg=CRec;rbase=slot;rlen=Lit 1}
let slot=Var "slot"
let anc=site_at RAnc slot and data=site_at RData (Var "q")
let cell={gname="guardedCell";gformals=["q";"slot"];gspan=Lit 3500;
  gtotals={t_data=Lit 2;t_anc=Add(slot,Lit 1);t_c=Add(slot,Lit 1);t_syn=Lit 0};
  gbody=seq_all [
    Op(mk (Measure BZ) ~sites:[data] ~writes:[band slot]);
    Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit 300) ~reads:[band slot]);
    Op(mk PauliFrameUpdate ~at:(Lit 1000) ~reads:[band slot]);
    Guard([band slot],seq_all [
      Op(mk (RequestAncilla(Lit 1)) ~at:(Lit 1500) ~sites:[anc]);
      Op(mk (Gate1q "H") ~at:(Lit 2500) ~sites:[anc]);
      Op(mk (ReleaseAncilla(Lit 1)) ~at:(Lit 3500) ~sites:[anc])])]}
let contract="spec guardedCell:\n  resource { qubits: 2 total, runtime: 3500 ns, " ^
  "gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 4 bits/us, " ^
  "qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 1 qubits/us }"
let machine gates decoders classical ancilla qubits =
  Machine_decl.required_of_text (Printf.sprintf
    ("machine { qubits: %d total, factories: 0 total, max_parallel_gates: %d total, " ^^
     "decoders: %d total, classical_data_bandwidth: %d bits/us, " ^^
     "qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: %d qubits/us, " ^^
     "gate1q_ns: 1000 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, " ^^
     "route_latency_ns: 1000 ns, decoder_latency_ns: 700 ns, " ^^
     "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 500 ns }")
    qubits gates decoders classical ancilla)
let input fields upper = {
  mhdr=["# schedule d=1 react=700 factories=0";
    "# holds gate1q=1000 gate2q=200 measure=300 transit=1000 request_ancilla=1000 " ^
    "request_magic=5000 decode_syndrome=700 pauli_frame_update=500"];
  mblock=Rules2.machine_block fields;
  sblock=[Printf.sprintf
    "spec program:\n  resource { qubits_min: 2 total, qubits: 4 total, runtime_min: 700*n ns, runtime: %d*n ns }"
    upper;contract];params=["n"];witness=["n",2];gadgets=[cell];
  ftotals={t_data=Lit 2;t_anc=Mul(Lit 2,Var "n");t_c=Mul(Lit 2,Var "n");t_syn=Lit 0};
  body=ForRange("i",Lit 0,Var "n",Lit 7000,seq_all [
    Call("guardedCell",[Lit 0;Mul(Lit 2,Var "i")],Lit 0);
    Call("guardedCell",[Lit 1;Add(Mul(Lit 2,Var "i"),Lit 1)],Lit 3500)])}
let optimize fields file=Resource_schedule.optimize
  ~hold:(Rules2.hold_of(Rules2.machine_of_kvs fields)) ~mkvs:fields ~factory:None file
let retained file=List.exists (String.starts_with
  ~prefix:"# resource scheduler: retained input schedule") file.mhdr
let () =
  List.iter (fun (name,gates,decoders,classical,ancilla,qubits,period) ->
    let fields=machine gates decoders classical ancilla qubits in
    let source=input fields period in
    let output=optimize fields source in
    if retained output then failwith(String.concat "\n" output.mhdr);
    (match source.body,output.body with
     | ForRange(a,lo,hi,_,before),ForRange(b,lo',hi',Lit step,after) ->
       assert(a=b && lo=lo' && hi=hi' && step=period);
       let payload=function Call(name,args,_) -> name,args | _ -> assert false in
       assert(List.map payload(Resource_schedule.sequence_leaves before)=
         List.map payload(Resource_schedule.sequence_leaves after))
     | _ -> assert false);
    assert(source.gadgets=output.gadgets && source.sblock=output.sblock);
    assert(source.ftotals=output.ftotals && source.params=output.params);
    List.iter (fun n -> let again=optimize fields {source with witness=["n",n]} in
      assert(again.body=output.body)) [0;1;1000000000];
    if Array.length Sys.argv=2 then begin
      let file=open_out_bin(Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
      output_string file(Sys_ast.render output);close_out file
    end;
    Printf.printf "%s: %d*n ns; symbolic record/ancilla frames, opaque calls preserved\n" name period)
    ["fast",2,2,8,2,4,3500;"gates_one",1,2,8,2,4,7000;
     "decoder_one",2,1,8,2,4,7000;"classical_four",2,2,4,2,4,7000;
     "ancilla_one",2,2,8,1,4,7000;"qubits_three",2,2,8,2,3,7000];
  let fields=machine 2 2 8 2 4 in
  let source=input fields 3500 in
  let refuse source = let output=optimize fields source in
    assert(retained output && output.body=source.body) in
  refuse {source with ftotals={source.ftotals with t_c=Var "n"}};
  refuse {source with gadgets=[{cell with gspan=Add(Lit 3500,Var "slot")} ]};
  refuse {source with gadgets=[{cell with gbody=seq_all [cell.gbody;
    Op(mk (Measure BZ) ~at:(Lit 3500) ~sites:[data] ~writes:[band slot])]}]};
  refuse {source with body=ForRange("i",Lit 0,Var "n",Lit 7000,
    Call("guardedCell",[Lit 0;Lit 0],Lit 0))};
  refuse {source with body=ForRange("i",Lit 0,Var "n",Lit 7000,
    Call("guardedCell",[Lit 0;Mul(Var "i",Var "i")],Lit 0))};
  refuse {source with body=ForRange("i",Lit 0,Var "n",Lit 7000,
    Call("guardedCell",[Var "i";Mul(Lit 2,Var "i")],Lit 0))};
  print_endline "compact frames: six machine variants, billion-trip witnesses and six refusal controls"
