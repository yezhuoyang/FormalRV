open Formalrv_compile
open Gexpr
open Sys_ast

let check name b = if not b then failwith ("maintenance scope: " ^ name)
let code : Code.block = {name="FourTwoTwo";n=4;k=2;d=2;
  stabs=[Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII";Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI";Code.oper_of_word "ZZII"]; phases = []; tgates = []}
let fields latency bandwidth = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: 5 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: %d bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }"
  bandwidth latency)

let () =
  let machine=Rules2.machine_of_kvs (fields 2000 2) in
  let context=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:2 code in
  context.t <- Var "rv_maint_round";
  let body=Rules2.maintain_block context RData (Var "rv_maint_round") (Lit 2) in
  let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] []
    ["rv_maint_round",5] 0 body in
  List.iter (fun (node:Resource_schedule.node) -> match node.body with
    | Op op ->
      check "nonzero inherited clock is not an iteration counter" (Resource_schedule.time node.body>=5);
      List.iter (fun site -> if site.sreg=RData then
        check "nonzero source data base is not an iteration counter"
          (Resource_schedule.value [] site.sidx>=5 && Resource_schedule.value [] site.sidx<9)) op.sites
    | _ -> ()) nodes;
  check "round clock preserves entry offset" (Resource_schedule.value ["rv_maint_round",5] context.t=17405);
  let shifted=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:2 code in
  shifted.t <- Var "rv_maint_decode";
  let streamed=Rules2.maintain_block shifted RData (Var "rv_maint_decode") (Lit 5) in
  let shifted_nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] []
    ["rv_maint_decode",7] 0 streamed in
  let decoder_starts=List.filter_map (fun (node:Resource_schedule.node) -> match node.body with
    | Op {kind=DecodeSyndrome _;_} -> Some (Resource_schedule.time node.body)
    | _ -> None) shifted_nodes in
  check "streamed batches preserve the inherited origin under a colliding name"
    (decoder_starts=[15407;32807;42507] &&
     Resource_schedule.value ["rv_maint_decode",7] shifted.t=44507);
  List.iter (fun (name,latency,bandwidth) ->
    let fields=fields latency bandwidth in
    let machine=Rules2.machine_of_kvs fields in
    let context=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:bandwidth
      ~scalar_scope:[name] code in
    let body=Rules2.maintain_block context RData (Lit 0) (Var name) in
    let body=Rules2.release_at_last_use ~scope_end:context.t machine body in
    let limit=match Decode_batch.rounds_per_job ~bits_per_us:bandwidth
      ~latency_ns:latency ~checks:2 with Ok n -> n | Error s -> failwith s in
    for rounds=0 to 23 do
      let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] [] [name,rounds] 0 body in
      let decodes=List.filter_map (fun (n:Resource_schedule.node) -> match n.body with
        | Op ({kind=DecodeSyndrome r;_} as op) ->
          check "positive bounded service" (Resource_schedule.value [] r>0 && n.demand.(3)<=bandwidth);
          Some op | _ -> None) nodes in
      let writes=List.concat_map (fun (n:Resource_schedule.node) -> match n.body with
        | Op op -> Resource_schedule.records [] op.writes | _ -> []) nodes in
      let reads=List.concat_map (fun op -> Resource_schedule.records [] op.reads) decodes in
      check "original round count and record order retained"
        (List.length decodes=Decode_batch.count rounds limit && reads=writes && List.length reads=2*rounds);
      List.iteri (fun index (op:op) ->
        let batch_start=index*(limit*7700+latency) in
        let size=Decode_batch.size rounds limit index in
        check "decode follows its own batch instead of all future rounds"
          (Resource_schedule.value [] op.at=batch_start+size*7700);
        List.iter (fun key ->
          let measured=List.find (fun (node:Resource_schedule.node) -> match node.body with
            | Op measurement -> List.mem key (Resource_schedule.records [] measurement.writes)
            | _ -> false) nodes in
          let ready=Resource_schedule.time measured.body+machine.measure_ns in
          let finish=Resource_schedule.value [] op.at+latency in
          check "measurement-to-decoder delay is bounded independently of round count"
            (ready<=finish && finish-ready<=limit*7700+latency))
          (Resource_schedule.records [] op.reads)) decodes;
      check "inherited completion independent of decoder binder"
        (Resource_schedule.value [name,rounds] context.t=7700*rounds+latency*Decode_batch.count rounds limit)
    done;
    let file : sys_file={mhdr=["# schedule d=2 react="^string_of_int latency^" factories=1";
      Printf.sprintf "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=%d pauli_frame_update=100" latency];
      mblock=Rules2.machine_block fields;
      sblock=[Printf.sprintf
        "spec program:\n  resource { qubits_min: 4 total, qubits: 5 total, runtime_min: 1700*%s ns, runtime: 7700*%s + %d*(1 - (1 - %s) + (%s - 1)/%d) ns }"
        name name latency name name limit];
      params=[name];witness=[name,5];gadgets=[];body;
      ftotals={t_data=Lit 4;t_anc=Mul(Lit 2,Var name);t_c=Lit 0;t_syn=Mul(Lit 2,Var name)}} in
    Sys_scope.validate file;
    if Array.length Sys.argv=2 then Artifact_io.write_file
      (Filename.concat Sys.argv.(1) (name^".sysprog")) (Sys_ast.render file))
    ["rv_maint_decode",2000,2;"rv_maint_round",1500,2;"ordinary",3000,2];
  print_endline "maintenance scope: 72 original-round, record coverage, bandwidth and clock controls passed"
