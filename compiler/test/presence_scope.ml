open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("presence scope: " ^ label)
let fields = Machine_decl.required_of_text
  "machine { qubits: 8 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 8 qubits/us, gate1q_ns: 125 ns, gate2q_ns: 350 ns, measure_ns: 750 ns, reset_ns: 1000 ns, route_latency_ns: 1300 ns, decoder_latency_ns: 2700 ns, magic_state_latency_ns: 9100 ns, pauli_frame_update_ns: 450 ns }"
let machine=Rules2.machine_of_kvs fields
let code=Code.of_name "surface" 1
let () =
  let count=Var "n" in
  let present=Sub(Lit 1,Sub(Lit 1,count)) in
  let request=Op(mk (RequestAncilla count) ~sites:[site_block RAnc (Lit 0) count]) in
  let wrapper=ForRange("user_optional",Lit 0,present,Lit 1000,request) in
  check "allocation recognition is independent of spelling"
    (Option.is_some(Rules2.allocation_presence wrapper));
  List.iter (fun bad -> check "ordinary repeated or captured allocation is not hoisted"
      (Rules2.allocation_presence bad=None))
    [ForRange("user_optional",Lit 0,Lit 2,Lit 1000,request);
     ForRange("n",Lit 0,present,Lit 1000,request);
     ForRange("user_optional",Lit 1,present,Lit 1000,request)];
  let use=Op(mk (Gate1q "H") ~at:(Lit 3000) ~sites:[site_at RAnc (Lit 0)]) in
  let released=Rules2.release_at_last_use ~scope_end:(Lit 3125) machine (Seq(wrapper,use)) in
  List.iter (fun n ->
    let ops=Resource_schedule.collect (Rules2.hold_of machine) None [] [] ["n",n] 0 released in
    let times=List.filter_map (fun (node:Resource_schedule.node) -> match node.body with
      | Op {kind=ReleaseAncilla _;at;_} -> Some(Resource_schedule.value [] at) | _ -> None) ops in
    check "renamed allocation lives through enclosing use" (times=[3125])) [1;3;5];
  let name="rv_decode_present" in
  let c=Rules2.ctx2_of ~m:machine ~scalar_scope:[name] code in
  c.t <- Var name;
  let body=Rules2.lower_stmt c (Qec_ast.Decode(Lit 1,Some(CRec,{lo=Lit 0;hi=Var name}))) in
  List.iter (fun n ->
    let ops=Resource_schedule.collect (Rules2.hold_of machine) None [] [] [name,n] 0 body in
    check "atomic decode presence has the original count" (List.length ops=if n=0 then 0 else 1);
    List.iter (fun (node:Resource_schedule.node) -> match node.body with
      | Op op -> check "atomic decode retains original reads and time"
          (List.length(Resource_schedule.records [] op.reads)=n && Resource_schedule.time node.body=n)
      | _ -> assert false) ops) [0;1;3;5];
  List.iter (fun name ->
    let band : Qec_ast.band={lo=Lit 0;hi=Var name} in
    let input : Qec_ast.qec_file={params=[name];witness=[name,3];codes=[code];fsurgery = []; merged_decls=[];
      gadgets=[];prog_formals=[FFam(code.name,Lit 0,"LogicData")];prog_q=Some(Lit 0);
      prog_c=Some(Lit 0);prog_anc=Some(Var name);
      ftotals={t_bits=Lit 0;t_anc=Var name;t_qubits=Lit 0};
      body=Seq(Stmt(Alloc(APhys,band)),Stmt(PrepPlus band))} in
    let contracts=System_contracts.of_text
      "spec program:\n  resource { qubits: 3 total, runtime: 1375 ns }\n" in
    let output=Rules2.compile ~m:machine ~mkvs:fields ~contracts code input in
    Sys_scope.validate output;
    if Array.length Sys.argv=2 then begin
      let stem=Filename.concat Sys.argv.(1) name in
      Artifact_io.write_file (stem^".qec") (Qec_print.render input);
      Artifact_io.write_file (stem^".sysprog") (Sys_ast.render output)
    end) ["rv_alloc_present";"rv_release_present"];
  print_endline "presence scope: structural allocation recognition, late retirement and atomic decode passed"
