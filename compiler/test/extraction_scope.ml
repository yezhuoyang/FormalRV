open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("extraction scope: " ^ label)
let small : Code.block = {name="FourTwoTwo";n=4;k=2;d=2;
  stabs=[Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII";Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI";Code.oper_of_word "ZZII"]; phases = []; tgates = []}
let machine_text latency = Printf.sprintf
  "machine { qubits: 32 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }" latency
let () =
  List.iter(fun (stem,code,latency,span) ->
    let text=machine_text latency in
    let fields=Machine_decl.required_of_text text in
    let m=Rules2.machine_of_kvs fields in
    let rounds=Var "rv_r" in
    let width=Mul(rounds,Lit(Code.check_count code)) in
    let band : Qec_ast.band={lo=rounds;hi=Add(rounds,width)} in
    let anc : Qec_ast.band={lo=Lit 0;hi=width} in
    let parent : Qec_ast.lfactor={lfam="LogicData";patch=Lit 0;logical=Lit 0;
      lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
    let site : Qec_ast.extract_site={eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;
      edst=band;eanc=Some anc;eparents=Some[parent]; ephase = None; erange = None} in
    let source : Qec_ast.qec_file={params=["rv_r"];witness=["rv_r",3];codes=[code];
      fsurgery = []; merged_decls=[];gadgets=[];prog_formals=[FFam(code.name,Lit 1,"LogicData")];
      prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some width;
      ftotals={t_bits=Add(rounds,width);t_anc=width;t_qubits=Lit 1};
      body=Seq(Stmt(Extract(rounds,Some site)),Stmt(Decode(rounds,Some(CSyn,band))))} in
    let spec=Printf.sprintf
      "spec surfaceRound:\n  resource { qubits: %d total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 1 qubits/us }\nspec surfaceRoundLogicalAncilla:\n  resource { qubits: %d total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 1 qubits/us }\nspec program:\n  resource { qubits: %d total, runtime: %d ns }\n"
      (code.n+1) span (code.n+2) span (code.n+1) (3*span+latency) in
    let output=Rules2.compile ~m ~mkvs:fields ~contracts:(System_contracts.of_text spec) code source in
    Sys_scope.validate output;
    List.iter(fun n ->
      let ops=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles output)
        (Rules2.hold_of m) None output.gadgets [] ["rv_r",n] 0 output.body in
      let calls=List.filter_map(fun (node:Resource_schedule.node) -> match node.body with
        | Call(_,args,at)->Some(args,at)|_->None) ops in
      check "retained source round count" (List.length calls=n);
      List.iteri(fun i (args,at) ->
        check "original syndrome base at every round"
          (List.map(Resource_schedule.value []) args=[0;i*Code.check_count code;n+i*Code.check_count code]);
        check "machine-derived round period" (Resource_schedule.value [] at=i*span)) calls
    ) [0;1;2;3;5];
    if Array.length Sys.argv=2 then begin
      let path=Filename.concat Sys.argv.(1) stem in
      Artifact_io.write_file(path^".qec") (Qec_print.render source);
      Artifact_io.write_file(path^".machine") text;
      Artifact_io.write_file(path^".sysspec") spec;
      Artifact_io.write_file(path^".sysprog") (Sys_ast.render output)
    end) ["four",small,2000,7700;"steane",Code.steane,3500,23100];
  let code=Code.rotated_surface 1 in
  let c=Rules2.ctx2_of code in
  c.pa_next <- Var "rv_s";
  c.mr_next <- Var "rv_s";
  c.t <- Var "rv_s";
  let target : Qec_ast.lfactor={lfam="LogicData";patch=Var "rv_s";logical=Lit 0;
    lkind=Qppm_ast.X;bound_depth=0; lsel = None} in
  let body=Rules2.merge_circuit c [target] in
  let ops=Resource_schedule.collect (Rules2.hold_of c.m) None [] [] ["rv_s",3] 0 body in
  List.iter(fun (node:Resource_schedule.node) -> match node.body with
    | Op op ->
      check "surgery entry clock" (Resource_schedule.value [] op.at>=3);
      List.iter(fun site -> if site.sreg=RData then
        check "original surgery data parent" (Resource_schedule.value [] site.sidx=3)) op.sites;
      List.iter(fun b -> check "original surgery record base" (Resource_schedule.value [] b.rbase>=3))
        (op.reads@op.writes)
    | _ -> ()) ops;
  print_endline "extraction scope: two codes, five round counts, source record bases and surgery inherited scope passed"
