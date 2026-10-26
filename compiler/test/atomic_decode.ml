open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("atomic decode: " ^ label)
let code : Code.block = {name="FourTwoTwo";n=4;k=2;d=2;
  stabs=[Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII";Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI";Code.oper_of_word "ZZII"]; phases = []; tgates = []}
let fields = Machine_decl.required_of_text
  "machine { qubits: 4 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }"
let machine = Rules2.machine_of_kvs fields
let lower base count =
  let ctx = Rules2.ctx2_of ~m:machine ~decoder_bandwidth:2 code in
  ctx.t <- Lit 4000;
  let band : Qec_ast.band = {lo=base;hi=Add(base,count)} in
  Rules2.lower ctx (Qec_ast.Stmt (Qec_ast.Decode (Lit 2,Some(Qec_ast.CRec,band))))

let () =
  for bandwidth=1 to 9 do for latency=1 to 3001 do
    let capacity = bandwidth * latency / 1000 in
    check "exact boundary accepted"
      (Decode_batch.atomic ~bits_per_us:bandwidth ~latency_ns:latency ~records:capacity = Ok ());
    check "one extra bit refused"
      (Result.is_error (Decode_batch.atomic ~bits_per_us:bandwidth ~latency_ns:latency
        ~records:(capacity+1)))
  done done;
  let oversized = lower (Lit 7) (Lit 5) in
  check "oversized source input remains one job with explicit transfer"
    (match oversized with
     | Op {kind=DecodeSyndromeInput (Lit 2,Lit 2500);_} -> true
     | _ -> false);
  let body = lower (Var "base") (Var "count") in
  for base=0 to 5 do for count=0 to 4 do
    let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] []
      ["base",base;"count",count] 0 body in
    check "empty band skipped, nonempty band remains one job"
      (List.length nodes = if count=0 then 0 else 1);
    List.iter (fun (n:Resource_schedule.node) -> match n.body with
      | Op op -> check "exact source records preserved"
          (Resource_schedule.records [] op.reads =
            List.init count (fun i -> "c:" ^ string_of_int (base+i)))
      | _ -> failwith "atomic decode emitted a non-operation") nodes
  done done;
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let measurements = List.init 4 (fun i -> Op (mk (Measure BZ) ~at:(Lit (i*1000))
      ~sites:[site_at RData (Lit i)]
      ~writes:[{rreg=CRec;rbase=Lit (7+i);rlen=Lit 1}])) in
    let output : sys_file = {
      mhdr=["# schedule d=2 react=2000 factories=1";
        "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=100"];
      mblock=Rules2.machine_block fields;
      sblock=["spec program:\n  resource { qubits: 4 total, runtime: 6000 ns }"];
      params=[];witness=[];gadgets=[];body=seq_all (measurements@[lower (Lit 7) (Lit 4)]);
      ftotals={t_data=Lit 4;t_anc=Lit 0;t_c=Lit 11;t_syn=Lit 0} } in
    let channel=open_out_bin Sys.argv.(2) in
    Fun.protect ~finally:(fun () -> close_out channel)
      (fun () -> output_string channel (Sys_ast.render output));
    let scheduled=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fields
      ~factory:None output in
    let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] [] [] 0 scheduled.body in
    let finish=List.fold_left (fun time (n:Resource_schedule.node) ->
      max time (Resource_schedule.time n.body+n.duration)) 0 nodes in
    check "parallel measurements attain the 4000 ns work lower bound" (finish=4000);
    let scheduled={scheduled with
      sblock=["spec program:\n  resource { qubits: 4 total, runtime: 4000 ns }"]} in
    let channel=open_out_bin (Filename.remove_extension Sys.argv.(2)^"_scheduled.sysprog") in
    Fun.protect ~finally:(fun () -> close_out channel)
      (fun () -> output_string channel (Sys_ast.render scheduled))
  end;
  print_endline "atomic decode: bandwidth boundaries and symbolic source record bands passed"
