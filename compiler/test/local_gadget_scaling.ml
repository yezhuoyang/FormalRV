open Formalrv_compile
open Gexpr
open Sys_ast

let name n = "layer" ^ string_of_int n
let total = {t_data=Lit 1;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}
let span n = 100 * (1 lsl n)
let call n q t = Call (name n, [q], Lit t)
let gadget n =
  let body = if n=0 then Op (mk (Gate1q "H") ~at:(Lit 0)
      ~sites:[site_at RData (Var "q")] ~reads:[] ~writes:[]) else
    Seq (call (n-1) (Var "q") 0, call (n-1) (Var "q") (span (n-1))) in
  {gname=name n; gformals=["q"]; gbody=body; gspan=Lit (span n);
   gtotals={total with t_data=Add(Var "q",Lit 1)}}
let profile = [|1;0;0;0;0;0|]
let collect gadgets profiles body =
  let visits = ref 0 in
  let hold _ = incr visits; 100 in
  let nodes = Resource_schedule.collect ~profiles hold None gadgets [] [] 0 body in
  nodes, !visits
let expect_refusal f = match f () with
  | _ -> failwith "expected refusal"
  | exception Resource_schedule.Unsupported _ -> ()
  | exception Machine_decl.Bad _ -> ()

let fields = Machine_decl.required_of_text
  "machine { qubits: 2 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 1 total, classical_data_bandwidth: 20 bits/us, qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }"

let example depth =
  let gadgets = List.init (depth+1) gadget in
  let specs = List.map (fun g -> Printf.sprintf
    "spec %s:\n  resource { qubits: 1 total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }"
    g.gname (Resource_schedule.value [] g.gspan)) gadgets in
  let file = {mhdr=["# schedule d=1 react=2000 factories=1";
    "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=50"];
    mblock=Rules2.machine_block fields;
    sblock=specs @ [Printf.sprintf "spec program:\n  resource { qubits: 2 total, runtime: %d ns }" (span depth)];
    params=[];witness=[];gadgets;ftotals={total with t_data=Lit 2};
    body=Seq(call depth (Lit 0) 0,call depth (Lit 1) (span depth))} in
  Resource_schedule.optimize ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields))
    ~mkvs:fields ~factory:None file

let () =
  let depth = 18 in
  let gadgets = List.init (depth+1) gadget in
  let profiles = List.map (fun g -> g.gname, profile) gadgets in
  let start = Sys.time () in
  let nodes, visits = collect gadgets profiles (call depth (Lit 0) 700) in
  let node = List.hd nodes in
  assert (visits=1 && List.length nodes=1);
  assert (node.duration=span depth && node.quantum=["data:0"]);
  assert (node.body=call depth (Lit 0) 700 && node.demand=profile);
  let nodes, visits = collect gadgets profiles
    (Seq (call depth (Lit 0) 0, call depth (Lit 1) (span depth))) in
  assert (visits=2 && (List.nth nodes 1).quantum=["data:1"]);
  let _, visits = collect gadgets profiles
    (ForRange ("i",Lit 0,Lit 1000,Lit (span depth),call depth (Lit 0) 0)) in
  assert (visits=1);
  (* The cache is not shared across analyses or machine/contract changes. *)
  expect_refusal (fun () -> collect gadgets
    ((name 0,[|0;0;0;0;0;0|])::profiles) (call depth (Lit 0) 0));
  let recursive = {(gadget 0) with gbody=call 0 (Var "q") 0} in
  expect_refusal (fun () -> collect [recursive] profiles (call 0 (Lit 0) 0));
  let wrapper = {(gadget 0) with gname="wrapper"; gbody=call 0 (Lit 0) 0} in
  let conditional = {(gadget 0) with gbody=ForRange ("i",Lit 0,Var "q",Lit 100,
    Call("wrapper",[Lit 0],Lit 0))} in
  expect_refusal (fun () -> collect [wrapper;conditional] (("wrapper",profile)::profiles)
    (Seq(Call("wrapper",[Lit 0],Lit 0),call 0 (Lit 1) 100)));
  let wrong_span = {(gadget 0) with gspan=Lit 99} in
  expect_refusal (fun () -> collect [wrong_span] profiles (call 0 (Lit 0) 0));
  Printf.printf "local gadget scaling: %d definitions, %d logical leaves, one leaf analysis; 1000 repeated calls reuse it; cpu %.6fs\n"
    (depth+1) (1 lsl depth) (Sys.time () -. start);
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then
    List.iter (fun (depth,name) -> Artifact_io.write_file (Filename.concat Sys.argv.(2) name)
      (Sys_ast.render (example depth))) [4,"nested_pair.sysprog";18,"large_nested_pair.sysprog"]
