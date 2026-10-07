open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("magic scope: " ^ label)
let code=Code.rotated_surface 1
let fields latency = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: 32 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 32 qubits/us, gate1q_ns: 125 ns, gate2q_ns: 350 ns, measure_ns: 750 ns, reset_ns: 1000 ns, route_latency_ns: 1300 ns, decoder_latency_ns: 2700 ns, magic_state_latency_ns: %d ns, pauli_frame_update_ns: 450 ns }" latency)
let specification width latency = Printf.sprintf
  "spec factory:\n  resource { output_qubits: %d total, workspace_qubits: 2 total, latency: %d ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }\nspec program:\n  resource { qubits: %d total, runtime: %d ns }\n"
  width latency (3*width+2) (1000+3*latency)

let () =
  let m=Rules2.machine_of_kvs(fields 500) in
  let factory=Factory_decl.of_text(specification 1 500) |> Option.get in
  let c=Rules2.ctx2_of ~m ~factory code in
  let band : Qec_ast.band={lo=Lit 0;hi=Lit 2} in
  c.pa_next <- Var "rv_m";
  ignore(Rules2.lower_stmt c (Qec_ast.Alloc(ALogical,band)));
  c.t <- Var "rv_m";
  let lowered=Rules2.lower_stmt c (Qec_ast.Magic(MTState,Lit 2,Some band)) in
  let draws=Resource_schedule.collect (Rules2.hold_of m) (Some factory) [] [] ["rv_m",5] 0 lowered in
  List.iteri(fun i (node:Resource_schedule.node) -> match node.body with
    | Op op ->
      check "direct inherited output base" (Resource_schedule.keys [] 1 op.sites=
        ["ancilla:"^string_of_int(5+i)]);
      check "direct inherited workspace base" (Resource_schedule.keys [] 1 op.work=
        List.init 2(fun j -> "ancilla:"^string_of_int(7+2*i+j)));
      check "direct inherited start" (Resource_schedule.value [] op.at=5+500*i)
    | _ -> assert false) draws;
  List.iter (fun (stem,name,species,width,latency) ->
    let fields=fields latency in
    let m=Rules2.machine_of_kvs fields in
    let text=specification width latency in
    let factory=Factory_decl.of_text text |> Option.get in
    let count=Var name in
    let extent=Mul(count,Lit width) in
    let band : Qec_ast.band={lo=Lit 0;hi=extent} in
    let input : Qec_ast.qec_file={params=[name];witness=[name,3];codes=[code];
      fsurgery = []; merged_decls=[];gadgets=[];
      prog_formals=[FFam(code.name,Lit 0,"LogicData");FFam(code.name,extent,"LogicalAncilla")];
      prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
      ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=extent};
      body=Seq(Stmt(Alloc(ALogical,band)),Stmt(Magic(species,count,Some band)))} in
    let output=Rules2.compile ~m ~mkvs:fields ~factory
      ~contracts:(System_contracts.of_text (Printf.sprintf
        "spec program:\n  resource { qubits: %d total, runtime: %d ns }\n"
        (3*width+2) (1000+3*latency))) code input in
    Sys_scope.validate output;
    for n=0 to 8 do
      let nodes=Resource_schedule.collect (Rules2.hold_of m) (Some factory) [] [] [name,n] 0 output.body in
      let draws=List.filter_map(fun (node:Resource_schedule.node) -> match node.body with
        | Op ({kind=RequestMagic _;_} as op) -> Some op | _ -> None) nodes in
      check "original request count" (List.length draws=n);
      List.iteri(fun i op ->
        check "original output band" (Resource_schedule.keys [] 1 op.sites=
          List.init width (fun j -> "ancilla:"^string_of_int(i*width+j)));
        check "private workspace retains original base" (Resource_schedule.keys [] 1 op.work=
          List.init 2 (fun j -> "ancilla:"^string_of_int(n*width+2*i+j)));
        check "entry time retained" (Resource_schedule.value [] op.at=1000+i*latency)) draws
    done;
    if Array.length Sys.argv=2 then begin
      let path=Filename.concat Sys.argv.(1) stem in
      Artifact_io.write_file(path^".qec") (Qec_print.render input);
      Artifact_io.write_file(path^".sysprog") (Sys_ast.render output)
    end)
    ["t_fast","rv_m",Qec_ast.MTState,1,500;
     "t_slow","rv_m_1",Qec_ast.MTState,1,1700;
     "ccz","rv_m",Qec_ast.MCczState,3,900];
  print_endline "magic scope: 27 repeated T/CCZ counts, original workspace and clock controls passed"
