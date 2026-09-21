open Formalrv_compile
open Gexpr
open Sys_ast

let fields decoders measure = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 2 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: %d total, classical_data_bandwidth: 4 bits/us, " ^^
   "qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: %d ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }") decoders measure)
let totals = {t_data=Lit 2;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 2}
let band expression = {rreg=CSyn;rbase=expression;rlen=Lit 1}
let profile name span = Printf.sprintf
  ("spec %s:\n  resource { qubits: 1 total, runtime: %d ns, gates: 0 total, " ^^
   "factories: 0 total, decoders: 0 total, classical_data_bandwidth: 1 bits/us, " ^^
   "qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }") name span
let source decoders measure =
  let span=measure+500 in
  let leaf={gname="sample";gformals=["q";"slot"];gspan=Lit measure;gtotals=totals;
    gbody=Op(mk (Measure BZ) ~sites:[site_at RData (Var "q")]
      ~writes:[band(Var "slot")])} in
  let wrapper={leaf with gname="wrapped";gspan=Lit span;
    gbody=Call("sample",[Var "q";Var "slot"],Lit 500)} in
  let call q start = Call("wrapped",[Lit q;Lit q],Lit start) in
  let decode q start = Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit start)
    ~reads:[band(Lit q)]) in
  let input={mhdr=["# schedule d=1 react=2000 factories=0";Printf.sprintf
    ("# holds gate1q=100 gate2q=200 measure=%d transit=1000 request_ancilla=1000 " ^^
     "request_magic=5000 decode_syndrome=2000 pauli_frame_update=100") measure];
    mblock=Rules2.machine_block(fields decoders measure);
    sblock=[profile "sample" measure;profile "wrapped" span;Printf.sprintf
      "spec program:\n  resource { qubits_min: 2 total, qubits: 2 total, runtime_min: %d ns, runtime: %d ns }"
      (measure+(if decoders=1 then 4000 else 2000))
      (2*(span+2000))];params=[];witness=[];gadgets=[leaf;wrapper];ftotals=totals;
    body=seq_all[call 0 0;decode 0 span;call 1 (span+2000);decode 1 (2*span+2000)]} in
  input,span
let retained f=List.exists (String.starts_with ~prefix:"# resource scheduler: retained") f.mhdr
let write name f = if Array.length Sys.argv=2 then begin
  let channel=open_out_bin(Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
  output_string channel (render f);close_out channel
end
let () =
  List.iter (fun measure ->
    let input,span=source 2 measure in
    let machine=fields 2 measure in
    let hold=Rules2.hold_of(Rules2.machine_of_kvs machine) in
    let nodes=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles input)
      hold None input.gadgets [] [] 0 input.body in
    assert((List.hd nodes).output_ports=Some["syndrome:0",span]);
    let edges=Resource_schedule.response_edges hold nodes in
    assert(List.length edges=2);
    let sealed=List.map (fun n -> match n.Resource_schedule.body with
      | Call(_,args,at) -> {n with body=Call("body_is_unavailable",args,at)} | _ -> n) nodes in
    assert(Resource_schedule.response_edges hold sealed=edges);
    let first=List.hd nodes in
    let decoder=List.nth nodes 1 in
    assert(Resource_schedule.response_pairs [first;decoder]<>None);
    assert(Resource_schedule.response_pairs
      [{first with private_slots=Some 1};decoder]=None);
    assert(Resource_schedule.response_pairs
      [{first with returns=["ancilla:0"]};decoder]=None);
    assert(Resource_schedule.infer_output_ports hold [first;first]=None);
    assert(Resource_schedule.infer_output_ports hold (List.tl nodes)=None);
    assert(Resource_schedule.infer_output_ports hold
      [{first with body=Seq(first.body,Skip)}]=None);
    let missing={first with output_ports=None} :: List.tl nodes in
    assert(try ignore(Resource_schedule.response_edges hold missing);false
      with Resource_schedule.Unsupported _ -> true);
    let late={first with output_ports=Some["syndrome:0",span+1]} :: List.tl nodes in
    assert(Resource_schedule.infer_output_ports hold late=None);
    assert(try ignore(Resource_schedule.response_edges hold late);false
      with Resource_schedule.Unsupported _ -> true);
    let output=Resource_schedule.optimize ~hold ~mkvs:machine ~factory:None input in
    assert(not(retained output) && output.gadgets=input.gadgets);
    let after=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles output)
      hold None output.gadgets [] [] 0 output.body in
    let finish=List.fold_left (fun t n ->
      max t (Resource_schedule.time n.Resource_schedule.body+n.duration)) 0 after in
    assert(finish=span+2000);
    write ("nested_" ^ string_of_int measure ^ "_source") input;
    write ("nested_" ^ string_of_int measure ^ "_checked") output) [1000;1700];
  let input,span=source 1 1000 in
  let machine=fields 1 1000 in
  let hold=Rules2.hold_of(Rules2.machine_of_kvs machine) in
  let nodes=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles input)
    hold None input.gadgets [] [] 0 input.body in
  let _,_,unsafe=Resource_schedule.search [|2;0;1;4;2;2;2|] 2 nodes 1 in
  assert(try ignore(Resource_schedule.search ~response_hold:hold [|2;0;1;4;2;2;2|] 2 nodes 1);
    false with Resource_schedule.Unsupported _ -> true);
  let output=Resource_schedule.optimize ~hold ~mkvs:machine ~factory:None input in
  assert(not(retained output) && output.gadgets=input.gadgets && span=1500);
  let after=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles output)
    hold None output.gadgets [] [] 0 output.body in
  let finish=List.fold_left (fun t n ->
    max t (Resource_schedule.time n.Resource_schedule.body+n.duration)) 0 after in
  assert(finish=5500);
  let final_edges=Resource_schedule.response_edges hold after in
  assert(List.for_all (fun edge -> edge.Decode_response.allowance=2000) final_edges);
  write "queued_source" input;write "queued_unsafe" {input with body=unsafe};
  write "queued_checked" output;
  print_endline "decoder ports: nested summaries, two latencies, invalid ports, unsafe queue refusal and sealed producer/decoder pairing passed"
