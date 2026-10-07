open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("prep plus scope: " ^ label)
let code = Code.of_name "surface" 1
let machine_text =
  "machine { qubits: 8 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 7 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 8 qubits/us, gate1q_ns: 125 ns, gate2q_ns: 350 ns, measure_ns: 750 ns, reset_ns: 1000 ns, route_latency_ns: 1300 ns, decoder_latency_ns: 2700 ns, magic_state_latency_ns: 9100 ns, pauli_frame_update_ns: 450 ns }"
let fields = Machine_decl.required_of_text machine_text
let machine = Rules2.machine_of_kvs fields
let source parameter count =
  let left : Qec_ast.band = {lo=Lit 0;hi=Var parameter} in
  let right : Qec_ast.band = {lo=Var parameter;hi=Add(Var parameter,Lit count)} in
  let body=Qec_ast.Seq(Stmt(Alloc(APhys,left)),
    Seq(Stmt(Alloc(APhys,right)),Stmt(PrepPlus right))) in
  { Qec_ast.params=[parameter];witness=[parameter,3];codes=[code];fsurgery = []; merged_decls=[];
    gadgets=[];prog_formals=[FFam(code.name,Lit 0,"LogicData")];
    prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some right.hi;body;
    ftotals={t_bits=Lit 0;t_anc=right.hi;t_qubits=Lit 0} }

let () =
  (* Direct lowerer counterexample: the old binder addressed 2*j instead of base+j,
     and sampled a caller clock named rv_plus at j instead of its entry value. *)
  let c=Rules2.ctx2_of ~m:machine code in
  let band : Qec_ast.band={lo=Lit 0;hi=Lit 2} in
  Rules2.bind_physical c band (Var "rv_plus");
  c.t <- Add(Var "rv_plus_1",Var "rv_plus");
  let lowered=Rules2.lower_stmt c (Qec_ast.PrepPlus band) in
  (match lowered with
   | ForRange(v,Lit 0,Lit 2,Lit 125,Op op) ->
     check "avoid address and clock captures" (v="rv_plus_2");
     List.iter (fun j ->
       let env name = if name=v then j else if name="rv_plus" then 3
         else if name="rv_plus_1" then 2000 else failwith name in
       check "exact inherited physical address" (idx_eval env (List.hd op.sites).sidx=3+j);
       check "entry clock independent of generated iteration" (idx_eval env op.at=2003)) [0;1]
   | _ -> failwith "prep plus scope: wrong loop shape");
  let c=Rules2.ctx2_of ~m:machine ~scalar_scope:["rv_plus";"rv_plus_1"] code in
  Rules2.bind_physical c band (Lit 0);
  (match Rules2.lower_stmt c (Qec_ast.PrepPlus band) with
   | ForRange("rv_plus_2",_,_,_,_) -> ()
   | _ -> failwith "prep plus scope: unused ambient scalar was shadowed");
  let c=Rules2.ctx2_of ~m:machine code in
  let nested=Qec_ast.ForRange("rv_plus",Lit 0,Lit 2,
    Seq(Stmt(Alloc(APhys,band)),Stmt(PrepPlus band))) in
  let output=Rules2.lower c nested in
  let rec binders = function
    | ForRange(v,_,_,_,body) -> v :: binders body
    | Seq(a,b) -> binders a @ binders b
    | Guard(_,body) -> binders body
    | _ -> [] in
  check "source loop binder stays distinct from inner preparation binder"
    (binders output=["rv_plus";"rv_plus_1"]);
  List.iter (fun parameter ->
    let input=source parameter 2 in
    let contracts=System_contracts.of_text
      "spec program:\n  resource { qubits: 5 total, runtime: 2250 ns }\n" in
    let output=Rules2.compile ~m:machine ~mkvs:fields ~contracts code input in
    Sys_scope.validate output;
    if Array.length Sys.argv=2 then begin
      let stem=Filename.concat Sys.argv.(1) parameter in
      Artifact_io.write_file (stem^".qec") (Qec_print.render input);
      Artifact_io.write_file (stem^".sysprog") (Sys_ast.render output)
    end) ["rv_plus";"rv_plus_1";"ordinary"];
  List.iter (fun (name,reset,gate,bandwidth) ->
    let fields=List.map (fun (key,value) -> key,
      if key="request_ancilla" then reset else if key="gate1q" then gate
      else if key="ancilla_bandwidth" then bandwidth else value) fields in
    let machine=Rules2.machine_of_kvs fields in
    let contracts=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: 5 total, runtime: %d ns }\n" (2*reset+2*gate)) in
    let input=source "rv_plus" 2 in
    let output=Rules2.compile ~m:machine ~mkvs:fields ~contracts code input in
    Sys_scope.validate output;
    if Array.length Sys.argv=2 then begin
      let stem=Filename.concat Sys.argv.(1) name in
      Artifact_io.write_file (stem^".qec") (Qec_print.render input);
      Artifact_io.write_file (stem^".sysprog") (Sys_ast.render output)
    end) ["fast",500,70,6;"slow",1500,310,2];
  print_endline "prep plus scope: source parameter, inherited address and clock capture controls passed"

