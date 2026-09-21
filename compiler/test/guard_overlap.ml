open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("guard overlap: " ^ label)
let band reg base len = {rreg=reg;rbase=base;rlen=Lit len}
let () =
  let a=band CRec (Lit 0) 2 and b=band CRec (Lit 1) 1 in
  check "overlap split" (Rules2.fixed_guard_read_groups [a;b]=[[a];[b]]);
  check "duplicate group split" (Rules2.fixed_guard_read_groups [a;a]=[[a];[a]]);
  let c=band CRec (Lit 2) 1 in
  check "touching intervals merged in original order"
    (Rules2.fixed_guard_read_groups [c;a]=[[c;a]]);
  let other=band CSyn (Lit 0) 2 in
  check "record namespaces distinct" (Rules2.fixed_guard_read_groups [a;other]=[[a;other]]);
  let seam=band CSeam (Lit 0) 2 and scratch=band CScratch (Lit 0) 2 in
  check "seam aliases syndrome" (Rules2.fixed_guard_read_groups [other;seam]=[[other];[seam]]);
  check "scratch aliases classical" (Rules2.fixed_guard_read_groups [a;scratch]=[[a];[scratch]]);
  let distant=band CSyn (Lit 1000) 2 in
  check "different relocation origins cannot justify combining aliased tags"
    (Rules2.fixed_guard_read_groups [distant;seam]=[[distant];[seam]]);
  let seam_ctx=Rules2.ctx2_of ~m:Rules2.default_machine (Code.rotated_surface 1) in
  seam_ctx.last_seam <- Some seam;
  (match Rules2.lower seam_ctx (Qec_ast.Guard([Qec_ast.SelSeam;
      Qec_ast.SelBits(CSyn,{lo=Lit 0;hi=Lit 2},0)],Qec_ast.Skip)) with
   | Seq(Seq(Op first,Op second),Guard(_,Skip)) ->
     check "actual seam and explicit syndrome selector keep separate syscalls"
       (first.reads=[seam] && second.reads=[other])
   | _ -> failwith "guard overlap: aliased seam merged into one transfer");
  let unknown=band CRec (Var "b") 2 in
  check "symbolic identity not assumed disjoint"
    (Rules2.fixed_guard_read_groups [unknown;c]=[[unknown];[c]]);
  check "overflow cannot prove disjointness"
    (not (Rules2.disjoint_constant_reads [band CRec (Lit max_int) 2;c]));
  check "100000 bands do not expand payloads"
    (Rules2.disjoint_constant_reads (List.init 100000 (fun i -> band CRec (Lit(i*1000)) 1000)));
  List.iter (fun (name,symbolic,frame,decode) ->
    let fields=Machine_decl.required_of_text (Printf.sprintf
      "machine { qubits: 4 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 12 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 110 ns, gate2q_ns: 230 ns, measure_ns: 700 ns, reset_ns: 900 ns, route_latency_ns: 1300 ns, decoder_latency_ns: %d ns, magic_state_latency_ns: 6000 ns, pauli_frame_update_ns: %d ns }" decode frame) in
    let machine=Rules2.machine_of_kvs fields in
    let ctx=Rules2.ctx2_of ~m:machine ~scalar_scope:(if symbolic then ["b"] else [])
      (Code.rotated_surface 1) in
    let base=if symbolic then Var "b" else Lit 1 in
    let selectors=[Qec_ast.SelBits(CRec,{lo=base;hi=fold(Add(base,Lit 2))},0);
      Qec_ast.SelBits(CRec,{lo=fold(Add(base,Lit 1));hi=fold(Add(base,Lit 2))},0)] in
    let source=Qec_ast.Guard(selectors,
      Qec_ast.Stmt(Qec_ast.Decode(Lit 1,Some(CRec,{lo=Lit 3;hi=Lit 4})))) in
    let start=2800+decode in ctx.t <- Lit start;
    let guarded=Rules2.lower ctx source in
    (match guarded with
    | Seq(Seq(Op first,Op second),Guard(groups,Op child)) ->
      check "groups preserved" (first.reads@second.reads=groups);
      check "both transfers have one group" (List.length first.reads=1 && List.length second.reads=1);
      check "parallel selector and dependent child"
        (first.at=Lit start && second.at=Lit start && child.at=Lit(start+frame))
    | _ -> failwith "guard overlap: selector transfer shape");
    let measure i=Op(mk (Measure BZ) ~at:(Lit(i*700)) ~sites:[site_at RData (Lit i)]
      ~writes:[band CRec (Lit i) 1]) in
    let prepare=Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit 2800) ~reads:[band CRec (Lit 0) 3]) in
    let output : sys_file={mhdr=Rules2.machine_header 1 machine;
      mblock=Rules2.machine_block fields;
      sblock=[Printf.sprintf "spec program:\n  resource { qubits: 4 total, runtime: %d ns }"
        (start+frame+decode)];params=(if symbolic then ["b"] else []);
      witness=(if symbolic then ["b",1] else []);gadgets=[];
      body=seq_all(List.init 4 measure@[prepare;guarded]);
      ftotals={t_data=Lit 4;t_anc=Lit 0;t_c=Lit 4;t_syn=Lit 0}} in
    Sys_scope.validate output;
    let rec select taken = function
      | Guard(_,body) -> if taken then select taken body else Skip
      | Seq(a,b) -> seq_all[select taken a;select taken b]
      | p -> p in
    if Array.length Sys.argv=2 then begin
      let path=Filename.concat Sys.argv.(1) name in
      Artifact_io.write_file(path^".sysprog") (Sys_ast.render output);
      List.iter(fun taken -> Artifact_io.write_file(path^(if taken then "_taken" else "_skipped")^
        ".sysprog") (Sys_ast.render {output with body=select taken output.body})) [false;true];
      Artifact_io.write_file(path^"_source.lean")
        ("import FormalRV.QParamQEC.Syntax\nnamespace FormalRV.Examples.GuardOverlap."^name^
          "\ndef source : FormalRV.QParamQEC.Syntax.Prog :=\n"^
          Lean_export.render(Lean_export.target_prog source)^"\nend FormalRV.Examples.GuardOverlap."^name^"\n")
    end) ["literal_fast",false,400,1500;"symbolic_slow",true,1800,3200];
  print_endline "guard overlap: namespaces, exact groups, symbolic bases, two machines, overflow and 100000 bands passed"
