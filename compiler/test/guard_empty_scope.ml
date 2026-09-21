open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("guard empty scope: " ^ label)
let fields latency = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: 3 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 6 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: %d ns }" latency)
let select taken =
  let rec go = function
    | Guard(_,body) -> if taken then go body else Skip
    | Seq(a,b) -> seq_all[go a;go b]
    | ForRange(v,lo,hi,period,body) -> ForRange(v,lo,hi,period,go body)
    | p -> p in go

let () =
  List.iter(fun (name,latency) ->
    let fields=fields latency in
    let machine=Rules2.machine_of_kvs fields in
    let c=Rules2.ctx2_of ~m:machine ~scalar_scope:[name] (Code.rotated_surface 1) in
    c.t <- Lit 5000;
    let selectors=[Qec_ast.SelBits(CRec,{lo=Lit 0;hi=Var name},0);
      Qec_ast.SelBits(CRec,{lo=Lit 1;hi=Lit 2},0)] in
    let source=Qec_ast.Guard(selectors,
      Qec_ast.Stmt(Qec_ast.Decode(Lit 1,Some(CRec,{lo=Lit 2;hi=Lit 3})))) in
    let guarded=Rules2.lower c source in
    check "selector fence independent of zero/nonzero payload" (c.t=Lit(7000+latency));
    let measure i=Op(mk (Measure BZ) ~at:(Lit(i*1000)) ~sites:[site_at RData (Lit i)]
      ~writes:[{rreg=Sys_ast.CRec;rbase=Lit i;rlen=Lit 1}]) in
    let decode=Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit 3000)
      ~reads:[{rreg=Sys_ast.CRec;rbase=Lit 0;rlen=Lit 2}]) in
    let body=seq_all[measure 0;measure 1;measure 2;decode;guarded] in
    let output : sys_file={mhdr=["# schedule d=1 react=2000 factories=1";
      Printf.sprintf "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=%d" latency];
      mblock=Rules2.machine_block fields;
      sblock=[Printf.sprintf "spec program:\n  resource { qubits: 3 total, runtime: %d ns }" (7000+latency)];
      params=[name];witness=[name,2];gadgets=[];body;
      ftotals={t_data=Lit 3;t_anc=Lit 0;t_c=Lit 3;t_syn=Lit 0}} in
    Sys_scope.validate output;
    for n=0 to 2 do List.iter(fun taken ->
      let ops=Resource_schedule.collect (Rules2.hold_of machine) None [] [] [name,n] 0 (select taken body) in
      let services=List.filter_map(fun (node:Resource_schedule.node) -> match node.body with
        | Op({kind=PauliFrameUpdate;_} as op)->Some op|_->None) ops in
      check "present groups transfer their original records"
        (List.concat_map(fun op -> Resource_schedule.records [] op.reads) services=
          ["c:1"]@List.init n (fun i -> "c:"^string_of_int i));
      List.iter(fun op ->
        check "same selector interval" (Resource_schedule.value [] op.at=5000);
        List.iter(fun band -> check "no reached empty transfer"
          (Resource_schedule.value [] band.rlen>0)) op.reads) services
    ) [false;true] done;
    if Array.length Sys.argv=2 then begin
      let path=Filename.concat Sys.argv.(1) name in
      Artifact_io.write_file(path^".sysprog") (Sys_ast.render output);
      Artifact_io.write_file(path^"_taken.sysprog") (Sys_ast.render {output with body=select true body});
      Artifact_io.write_file(path^"_skipped.sysprog") (Sys_ast.render {output with body=select false body});
      Artifact_io.write_file(path^"_source.lean")
        ("import FormalRV.QParamQEC.Syntax\nnamespace FormalRV.Examples.GuardEmpty."^name^
         "\ndef source : FormalRV.QParamQEC.Syntax.Prog :=\n"^
         Lean_export.render(Lean_export.target_prog source)^"\nend FormalRV.Examples.GuardEmpty."^name^"\n")
    end) ["rv_guard_read_present",500;"n",1500];
  print_endline "guard empty scope: optional traffic, unchanged predicates, fresh binders and two machine latencies passed"
