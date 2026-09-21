open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith("scheduler expansion: " ^ label)
let machine=Rules2.default_machine
let hold=Rules2.hold_of machine
let duration=hold(Gate1q "H")
let totals n={t_data=Lit n;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}
let gadget name count={gname=name;gformals=["offset"];gspan=Lit(count*duration);
  gtotals=totals(count+4);gbody=ForRange("i",Lit 0,Lit count,Lit duration,
    Op(mk (Gate1q "H") ~sites:[site_at RData (Add(Var "offset",Var "i"))]))}
let profile name=name,[|1;0;0;0;0;0|]
let calls name arguments span=seq_all(List.mapi(fun i n->Call(name,[Lit n],Lit(i*span))) arguments)
let collect ?(budget=ref Resource_schedule.limit) gadgets profiles body =
  Resource_schedule.collect ~budget ~profiles hold None gadgets [] [] 0 body

let () =
  let leaf=gadget "leaf" 21 in
  let limited=ref 40 in
  let refused=try ignore(collect ~budget:limited [leaf] [profile "leaf"]
    (calls "leaf" [0;1;2;3;4;5] (21*duration)));false
    with Resource_schedule.Unsupported "node expansion" ->true in
  check "distinct callees share the traversal bound" (refused && !limited=0);
  let shared=ref 40 in
  let cached=collect ~budget:shared [leaf] [profile "leaf"]
    (calls "leaf" [0;0;0;0;0;0] (21*duration)) in
  check "identical arguments reuse a summary" (List.length cached=6 && !shared>0);
  let moved=collect [leaf] [profile "leaf"] (calls "leaf" [0;100] (21*duration)) in
  check "export cache retains each argument's frame"
    (match moved with [a;b]->List.mem "data:0" a.quantum && List.mem "data:100" b.quantum &&
      not(List.mem "data:0" b.quantum) | _->false);
  let parent={leaf with gname="parent";gbody=Call("leaf",[Var "offset"],Lit 0)} in
  let nested_budget=ref 40 in
  let refused=try ignore(collect ~budget:nested_budget [leaf;parent]
    [profile "leaf";profile "parent"] (calls "parent" [0;1;2] (21*duration)));false
    with Resource_schedule.Unsupported "node expansion" ->true in
  check "nested callees cannot reset the traversal bound" (refused && !nested_budget=0);
  (* An optional optimization may give up, but must retain every source operation,
     call, gadget, machine declaration and authored resource contract. *)
  let large=gadget "large" 50001 in
  let fields=Machine_decl.required_of_text
    "machine { qubits: 60000 total, factories: 0 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1000 bits/us, qubit_routing_bandwidth: 1000 qubits/us, ancilla_bandwidth: 1000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 1000 ns, pauli_frame_update_ns: 100 ns }" in
  let file={mhdr=[];mblock=Rules2.machine_block fields;
    sblock=["spec program:\n  resource { qubits_min: 0 total, qubits: 60000 total, runtime_min: 0 ns, runtime: 1000000000000 ns }";
      "spec large:\n  resource { qubits: 60000 total, runtime: 1000000000000 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }"];
    params=[];witness=[];gadgets=[large];ftotals=totals 60000;
    body=calls "large" [0;1;2;3] (50001*duration)} in
  let output=Resource_schedule.optimize ~hold ~mkvs:fields ~factory:None file in
  check "optimization limit preserves the complete source"
    ({output with mhdr=file.mhdr}=file && List.exists(fun note->
      String.ends_with ~suffix:"retained input schedule (node expansion)" note) output.mhdr);
  print_endline "scheduler expansion: global/nested bounds, cached reuse, distinct frames and complete fallback preservation passed"
