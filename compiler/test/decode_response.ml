open Formalrv_compile
open Gexpr
open Sys_ast

let fields decoders = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 2 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: %d total, classical_data_bandwidth: 4 bits/us, " ^^
   "qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }") decoders)
let band reg i = {rreg=reg;rbase=Lit i;rlen=Lit 1}
let pair reg i start = [
  Op(mk (Measure BZ) ~at:(Lit start) ~sites:[site_at RData (Lit i)]
    ~writes:[band reg i]);
  Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit(start+1000)) ~reads:[band reg i])]
let file decoders body = {
  mhdr=[Printf.sprintf "# schedule d=1 react=2000 factories=0";
    "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 " ^
    "request_magic=5000 decode_syndrome=2000 pauli_frame_update=100"];
  mblock=Rules2.machine_block (fields decoders);
  sblock=[Printf.sprintf
    "spec program:\n  resource { qubits_min: 2 total, qubits: 2 total, runtime_min: %d ns, runtime: 6000 ns }"
    (if decoders=1 then 5000 else 3000)];
  params=[];witness=[];gadgets=[];body;
  ftotals={t_data=Lit 2;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 2}}
let write name output = if Array.length Sys.argv=2 then begin
  let channel=open_out_bin(Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
  output_string channel (Sys_ast.render output);close_out channel
end
let retained output = List.exists (String.starts_with
  ~prefix:"# resource scheduler: retained input schedule") output.mhdr
let budget lower runtime output = {output with sblock=[Printf.sprintf
  "spec program:\n  resource { qubits_min: 2 total, qubits: 2 total, runtime_min: %d ns, runtime: %d ns }"
  lower runtime]}

let () =
  let body=seq_all(pair CSyn 0 0 @ pair CSeam 1 3000) in
  List.iter (fun decoders ->
    let input=file decoders body and machine=fields decoders in
    let hold=Rules2.hold_of(Rules2.machine_of_kvs machine) in
    let nodes=Resource_schedule.collect hold None [] [] [] 0 body in
    let supply=[|2;0;decoders;4;2;2;2|] in
    let finish,_,unsafe=Resource_schedule.search supply 2 nodes 1 in
    let optimized=Resource_schedule.optimize ~hold ~mkvs:machine ~factory:None input in
    if decoders=1 then begin
      assert(finish=5000);
      let refused=try ignore(Resource_schedule.search ~response_hold:hold supply 2 nodes 1);
        false with Resource_schedule.Unsupported _ -> true in
      assert refused;
      assert(not(retained optimized));
      let after=Resource_schedule.collect hold None [] [] [] 0 optimized.body in
      assert(List.fold_left (fun t (n:Resource_schedule.node) ->
        max t (Resource_schedule.time n.body+n.duration)) 0 after=5000);
      write "queued_source" input;
      write "queued_unsafe" (budget 5000 5000 {input with body=unsafe});
      write "queued_checked" (budget 5000 5000 optimized)
    end else begin
      assert(finish=3000 && not(retained optimized));
      write "parallel_source" input;
      write "parallel_checked" (budget 3000 3000 optimized)
    end) [1;2];
  let machine=fields 1 in
  let hold=Rules2.hold_of(Rules2.machine_of_kvs machine) in
  let dangling=Resource_schedule.collect hold None [] [] [] 0
    (Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit 1000) ~reads:[band CSyn 0])) in
  assert(try ignore(Resource_schedule.response_edges hold dangling);false
    with Resource_schedule.Unsupported _ -> true);
  let duplicate=Resource_schedule.collect hold None [] [] [] 0
    (seq_all(pair CSyn 0 0 @ pair CSeam 0 3000)) in
  assert(try ignore(Resource_schedule.response_edges hold duplicate);false
    with Resource_schedule.Unsupported _ -> true);
  let classical=Resource_schedule.collect hold None [] [] [] 0
    (seq_all(pair CScratch 0 0)) in
  assert(Resource_schedule.response_edges hold classical=[]);
  let visible=List.hd(Resource_schedule.collect hold None [] [] [] 0
    (seq_all(pair CSyn 0 0))) in
  let hidden={visible with body=Call("opaque",[],Lit 1000)} in
  assert(try ignore(Resource_schedule.response_edges hold [visible;hidden]);false
    with Resource_schedule.Unsupported _ -> true);
  assert(Resource_schedule.response_edges hold [hidden]=[]);
  let event : Decode_response.event =
    {owner=0;relative_finish=100;original_finish=100;writes=["syndrome:0"];reads=[]} in
  let read : Decode_response.event = {owner=1;relative_finish=200;original_finish=200;
    writes=[];reads=["syndrome:0"]} in
  let edges=Decode_response.infer[event;read] in
  assert(Decode_response.preserved (fun e -> e.Decode_response.original_finish+999) edges);
  assert(not(Decode_response.preserved (fun e -> if e.Decode_response.owner=0 then 100 else 99) edges));
  let large=List.init 50000 (fun i ->
    let key="syndrome:" ^ string_of_int i in
    [{event with owner=2*i;writes=[key]};{read with owner=2*i+1;reads=[key]}])
    |> List.concat in
  let large_edges=Decode_response.infer large in
  assert(List.length large_edges=50000);
  assert(Decode_response.preserved (fun e -> e.Decode_response.original_finish) large_edges);
  print_endline "decode response: queued counterexample, parallel benefit, namespaces and invalid edges passed"
