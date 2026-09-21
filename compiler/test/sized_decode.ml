open Formalrv_compile
open Gexpr
open Sys_ast

let code = Code.of_name "surface" 3
let fields bandwidth latency = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 6 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: 2 total, classical_data_bandwidth: %d bits/us, " ^^
   "qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }") bandwidth latency)

let lower bandwidth latency base count =
  let machine=Rules2.machine_of_kvs (fields bandwidth latency) in
  let context=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:bandwidth code in
  context.t <- Mul(count,Lit 1000);
  let band : Qec_ast.band = {lo=base;hi=Add(base,count)} in
  let body=Rules2.lower context (Qec_ast.Stmt (Qec_ast.Decode(Lit 27,Some(Qec_ast.CRec,band)))) in
  machine,context,body

let () =
  List.iter (fun (name,bandwidth,latency) ->
    let machine,context,decode=lower bandwidth latency (Lit 7) (Lit 3) in
    let input=(3000+bandwidth-1)/bandwidth in
    let lower=(3000+bandwidth*(input+latency)+bandwidth-1)/bandwidth in
    assert(context.t=Lit (3000+input+latency));
    assert(match decode with Op {kind=DecodeSyndromeInput(Lit 27,Lit t);_} -> t=input | _ -> false);
    let measurements=List.init 3 (fun i -> Op(mk (Measure BZ) ~at:(Lit(i*1000))
      ~sites:[site_at RData (Lit i)] ~writes:[{rreg=CRec;rbase=Lit(7+i);rlen=Lit 1}])) in
    let file : sys_file = {mhdr=Rules2.machine_header 3 machine;
      mblock=Rules2.machine_block (fields bandwidth latency);
      sblock=[Printf.sprintf "spec program:\n  resource { qubits_min: 3 total, qubits: 3 total, runtime_min: %d ns, runtime: %d ns }"
        lower (3000+input+latency)];
      params=[];witness=[];gadgets=[];body=seq_all(measurements@[decode]);
      ftotals={t_data=Lit 3;t_anc=Lit 0;t_c=Lit 10;t_syn=Lit 0}} in
    if Array.length Sys.argv=2 then begin
      let channel=open_out_bin(Filename.concat Sys.argv.(1)(name^".sysprog")) in
      output_string channel (render file);close_out channel;
      let scheduled=Resource_schedule.optimize ~hold:(Rules2.hold_of machine)
        ~mkvs:(fields bandwidth latency) ~factory:None file in
      let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] [] [] 0 scheduled.body in
      let finish=List.fold_left (fun bound (node:Resource_schedule.node) ->
        max bound (Resource_schedule.time node.body+node.duration)) 0 nodes in
      assert(finish=(if bandwidth=2 then 4200 else 7300));
      let scheduled={scheduled with sblock=[Printf.sprintf
        "spec program:\n  resource { qubits_min: 3 total, qubits: 3 total, runtime_min: %d ns, runtime: %d ns }"
        lower finish]} in
      let channel=open_out_bin(Filename.concat Sys.argv.(1)(name^"_scheduled.sysprog")) in
      output_string channel (render scheduled);close_out channel
    end;
    Printf.printf "%s: transfer %d ns; compute %d ns; final %d ns\n"
      name input latency (3000+input+latency)) ["fast",2,700;"slow",1,1300];
  let machine,context,body=lower 192 12000 (Var "base") (Var "bits") in
  for bits=0 to 19 do
    let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] []
      ["bits",bits;"base",91] 0 body in
    assert(List.length nodes=(if bits=0 then 0 else 1));
    List.iter(fun (n:Resource_schedule.node) ->
      assert(n.demand.(2)=1 && n.demand.(3)<=192);
      match n.body with Op op ->
        assert(Resource_schedule.records [] op.reads=
          List.init bits (fun i -> "c:"^string_of_int(91+i)))
      | _ -> assert false) nodes
  done;
  assert(Resource_schedule.value ["bits",19656] context.t=19656000+114375);
  assert(String.length(String.concat "\n" (prog_lines 0 body))<1000);
  if Array.length Sys.argv=2 then begin
    let m=Rules2.machine_of_kvs(fields 2 700) in
    let measurements=List.init 6 (fun i -> Op(mk (Measure BZ) ~at:(Lit((i/2)*1000))
      ~sites:[site_at RData (Lit i)] ~writes:[{rreg=CRec;rbase=Lit i;rlen=Lit 1}])) in
    let jobs=List.init 2 (fun i -> Op(mk (DecodeSyndromeInput(Lit 27,Lit 3000))
      ~at:(Lit 3000) ~reads:[{rreg=CRec;rbase=Lit(3*i);rlen=Lit 3}])) in
    let file : sys_file = {mhdr=Rules2.machine_header 3 m;
      mblock=Rules2.machine_block(fields 2 700);
      sblock=["spec program:\n  resource { qubits_min: 6 total, qubits: 6 total, runtime_min: 6700 ns, runtime: 6700 ns }"];
      params=[];witness=[];gadgets=[];body=seq_all(measurements@jobs);
      ftotals={t_data=Lit 6;t_anc=Lit 0;t_c=Lit 6;t_syn=Lit 0}} in
    let channel=open_out_bin(Filename.concat Sys.argv.(1) "parallel.sysprog") in
    output_string channel(render file);close_out channel
  end;
  print_endline "symbolic payload retained; zero input skipped; source rounds and records preserved"
