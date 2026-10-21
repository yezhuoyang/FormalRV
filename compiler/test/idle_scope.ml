open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("idle scope: " ^ label)
let code : Code.block = {name="FourTwoTwo";n=4;k=2;d=2;
  stabs=[Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII";Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI";Code.oper_of_word "ZZII"]; phases = []; tgates = []}
let fields latency = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: 64 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 64 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }" latency)
let names=["rv_maint_patch";"rv_maint_data_present";"rv_maint_family";
  "rv_maint_family_present";"rv_maint_present"]
let file fields latency c name body witness peak runtime : sys_file =
  {mhdr=[Printf.sprintf "# schedule d=2 react=%d factories=1" latency;
    Printf.sprintf "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=%d pauli_frame_update=100" latency];
   mblock=Rules2.machine_block fields;
   sblock=[Printf.sprintf "spec program:\n  resource { qubits: %d total, runtime: %d ns }" peak runtime];
   params=[name;"excluded"];witness;gadgets=[];body;
   ftotals={ (Rules2.bounds_of c (Lit 0)) with t_data=Mul(c.data_patches,Lit 4)}}
let emit stem output =
  Sys_scope.validate output;
  if Array.length Sys.argv=2 then Artifact_io.write_file
    (Filename.concat Sys.argv.(1) (stem^".sysprog")) (Sys_ast.render output)
let operations machine env body =
  Resource_schedule.collect (Rules2.hold_of machine) None [] [] env 0 body
  |> List.filter_map(fun (node:Resource_schedule.node) -> match node.body with Op op->Some op|_->None)
let reads ops=List.concat_map(fun op -> Resource_schedule.records [] op.reads) ops
let writes ops=List.concat_map(fun op -> Resource_schedule.records [] op.writes) ops

let () =
  List.iter(fun name ->
    let latency=if name="rv_maint_family_present" then 3500 else 2000 in
    let fields=fields latency in
    let m=Rules2.machine_of_kvs fields in
    let c=Rules2.ctx2_of ~m ~scalar_scope:[name;"excluded"] code in
    c.data_patches <- Lit 2;
    let body=Rules2.idle_addressed c (Var name) [RData,Var "excluded"] in
    let body=Rules2.release_at_last_use ~scalar_scope:c.scalar_scope ~scope_end:c.t m body in
    for n=0 to 3 do List.iter(fun excluded ->
      let ops=operations m [name,n;"excluded",excluded] body in
      let active=if excluded=0 || excluded=4 then 1 else 2 in
      check "all selected rounds are extracted and decoded" (reads ops=writes ops &&
        List.length(reads ops)=active*2*n);
      List.iter(fun op -> List.iter(fun site -> if site.sreg=RData then
        let keys=Resource_schedule.keys [] 1 [site] in
        check "excluded data block never touched"
          (not(List.exists(fun q -> List.mem q
            (List.init 4(fun j -> "data:"^string_of_int(excluded+j)))) keys))) op.sites) ops
    ) [0;4;8] done;
    emit ("data_"^name) (file fields latency c name body [name,1;"excluded",0] 9 (7700+latency));
    let c=Rules2.ctx2_of ~m ~scalar_scope:[name;"excluded"] code in
    let band : Qec_ast.band={lo=Lit 0;hi=Var name} in
    let alloc=Rules2.lower_stmt c (Qec_ast.Alloc(ALogical,band)) in
    let maintenance=Rules2.idle_addressed c (Lit 1) [RAncPatch,Var "excluded"] in
    let body=Rules2.release_at_last_use ~scalar_scope:c.scalar_scope ~scope_end:c.t m
      (Seq(alloc,maintenance)) in
    for n=0 to 3 do
      let ops=operations m [name,n;"excluded",64] body in
      check "family count and private records retain caller values"
        (reads ops=writes ops && List.length(reads ops)=2*n)
    done;
    emit ("family_"^name) (file fields latency c name body [name,2;"excluded",64] 10
      (1000+2*(7700+latency)))) names;
  let name="rv_maint_present" in
  let fields=fields 2000 in
  let m=Rules2.machine_of_kvs fields in
  let c=Rules2.ctx2_of ~m ~scalar_scope:[name;"excluded"] code in
  let alloc=Rules2.lower_stmt c (Qec_ast.Alloc(ALogical,{lo=Lit 0;hi=Lit 1})) in
  let maintenance=Rules2.idle_addressed c (Var name) [RAncPatch,Var "excluded"] in
  let body=Rules2.release_at_last_use ~scalar_scope:c.scalar_scope ~scope_end:c.t m
    (Seq(alloc,maintenance)) in
  for n=0 to 3 do List.iter(fun excluded ->
    let ops=operations m [name,n;"excluded",excluded] body in
    check "optional single block retains original rounds"
      (reads ops=writes ops && List.length(reads ops)=if excluded=0 then 0 else 2*n)
  ) [0;64] done;
  emit "block_rv_maint_present" (file fields 2000 c name body [name,1;"excluded",64] 6 10700);
  let c=Rules2.ctx2_of code in
  let factor : Qec_ast.lfactor={lfam="LogicData";patch=Var "rv_frame_logical";
    logical=Var "rv_frame_logical";lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let frame=Rules2.frame_circuit c [] [factor] in
  let framed=operations c.m ["rv_frame_logical",1] frame in
  check "logical-choice wrapper retains the original physical parent"
    (List.concat_map(fun op -> Resource_schedule.keys [] 1 op.sites) framed=
      ["data:4";"data:5"]);
  let s=site_at RAnc (Var "candidate") in
  let examples=[Op(mk Route ~consumes:[s]);Op(mk Route ~work:[s]);
    Op(mk (DecodeSyndrome(Var "candidate")));
    Op(mk Route ~writes:[{rreg=CSyn;rbase=Lit 0;rlen=Var "candidate"}]);
    Op(mk Route ~reads:[{rreg=CSyn;rbase=Var "candidate";rlen=Lit 1}]);
    Call("callee",[Var "candidate"],Lit 0);
    Guard([{rreg=CSyn;rbase=Lit 0;rlen=Var "candidate"}],Skip);
    ForRange("inner",Lit 0,Lit 1,Var "candidate",Skip);
    ForRange("candidate",Lit 0,Lit 0,Lit 1,Skip)] in
  List.iter(fun body -> check "whole-body wrapper freshness covers non-gate fields"
    (Rules2.wrapper_binder c "candidate" [] body="candidate_1")) examples;
  let spine=List.fold_left(fun p _ -> Seq(p,Skip)) (Op(mk Route ~at:(Var "candidate")))
    (List.init 100000(fun _ -> ())) in
  check "whole-body scope scan handles long sequences" (Sys_scope.mentions_name "candidate" spine);
  print_endline "idle scope: data exclusions, nested families, five colliding names and 100000-node scope scan passed"
