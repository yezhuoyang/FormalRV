open Formalrv_compile
open Gexpr

let code = Code.rotated_surface 1
let family = Qec_ast.FFam(code.name,Lit 3,"LogicData")
let source () : Qec_ast.qec_file =
  let factor : Qec_ast.lfactor =
    {lfam="LogicData";patch=Var "p";logical=Lit 0;lkind=Qppm_ast.X;bound_depth=0; lsel = None} in
  let pulse : Qec_ast.gadget =
    {grequires=[]; gmagic_in = [];gname="pulse";gformals=[FIdx "p";FIdx "k";family];
     gbody=ForRange("j",Lit 0,Var "k",Stmt(Frame [factor]));
     gtotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 3}} in
  {params=["n"];witness=["n",3];codes=[code];fsurgery = []; merged_decls=[];gadgets=[pulse];
   prog_formals=[family];prog_q=Some(Lit 3);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
   body=ForRange("k",Lit 0,Var "n",
     Call("pulse",[Var "k";Add(Var "k",Lit 1);Var "LogicData"]));
   ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 3}}

let () = List.iter (fun (name,duration) ->
  let fields=Machine_decl.required_of_text (Printf.sprintf
    "machine { qubits: 3 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 110 ns, gate2q_ns: 270 ns, measure_ns: 830 ns, reset_ns: 1300 ns, route_latency_ns: 1700 ns, decoder_latency_ns: 2100 ns, magic_state_latency_ns: 9500 ns, pauli_frame_update_ns: %d ns }"
    duration) in
  let machine=Rules2.machine_of_kvs fields in
  let contracts=System_contracts.of_text (Printf.sprintf
    "spec pulse:\n  resource { qubits: 1 total, runtime: %d ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\nspec program:\n  resource { qubits: 3 total, runtime: %d ns }\n"
    (3*duration) (9*duration)) in
  let input=source () in
  let output=Rules2.compile ~m:machine ~mkvs:fields ~contracts code input in
  Sys_scope.validate output;
  for n=0 to 3 do
    let nodes=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles output)
      ~envelopes:(System_contracts.envelopes contracts) (Rules2.hold_of machine) None output.gadgets []
      ["n",n] 0 output.body in
    if List.length nodes<>n then failwith "frame materialization: caller loop lost a call"
  done;
  if Array.length Sys.argv=2 then begin
    let stem=Filename.concat Sys.argv.(1) name in
    Artifact_io.write_file (stem^".qec") (Qec_print.render input);
    Artifact_io.write_file (stem^".sysprog") (Sys_ast.render output);
    (* An explicit proof/audit candidate, not an automatic compiler optimization. *)
    let parallel_body=match output.body with
      | Sys_ast.ForRange(v,lo,hi,_,body) -> Sys_ast.ForRange(v,lo,hi,Lit 0,body)
      | _ -> failwith "frame materialization: expected retained outer loop" in
    let parallel_contracts=List.map (fun declaration ->
      if String.starts_with ~prefix:"spec program:" declaration then Printf.sprintf
        "spec program:\n  resource { qubits: 3 total, runtime: %d ns }" (3*duration)
      else declaration) output.sblock in
    let parallel={output with body=parallel_body;sblock=parallel_contracts} in
    Artifact_io.write_file (stem^"_parallel.sysprog")
      ("# Manually rescheduled candidate; separate Lean quantum/resource certificates.\n"^
       Sys_ast.render parallel)
  end) ["slow",700;"fast",250]
