open Formalrv_compile
open Gexpr
open Sys_ast

let check label condition = if not condition then failwith ("decode batching: " ^ label)

let code : Code.block = { name="FourTwoTwo"; n=4; k=2; d=2;
  stabs=[Code.oper_of_word "XXXX"; Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII"; Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI"; Code.oper_of_word "ZZII"]; phases = []; tgates = [] }

let fields = Machine_decl.required_of_text
  "machine { qubits: 5 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }"
let machine = Rules2.machine_of_kvs fields

let () =
  check "two complete rounds fit each job"
    (Decode_batch.rounds_per_job ~bits_per_us:2 ~latency_ns:2000 ~checks:2 = Ok 2);
  check "one complete round cannot be fragmented silently"
    (Result.is_error (Decode_batch.rounds_per_job ~bits_per_us:1 ~latency_ns:500 ~checks:2));
  check "overflow is refused"
    (Result.is_error (Decode_batch.rounds_per_job ~bits_per_us:max_int ~latency_ns:2 ~checks:2));
  for rounds = 0 to 57 do
    for limit = 1 to 11 do
      let sizes = List.init (Decode_batch.count rounds limit) (Decode_batch.size rounds limit) in
      check "all rounds retained" (List.fold_left (+) 0 sizes = rounds);
      check "positive bounded batches" (List.for_all (fun n -> n > 0 && n <= limit) sizes)
    done
  done;
  let context = Rules2.ctx2_of ~m:machine code in
  let body = Rules2.maintain_block context RData (Lit 0) (Lit 5) in
  let ops = Resource_schedule.collect (Rules2.hold_of machine) None [] [] [] 0 body in
  let decoders = List.filter (fun (n:Resource_schedule.node) -> match n.body with
    | Op {kind=DecodeSyndrome _;_} -> true | _ -> false) ops in
  check "reproduction: original idle lowering has one oversized job" (List.length decoders = 1);
  let oversized = List.hd decoders in
  check "reproduction: five bits/us exceeds the authored two bits/us"
    (oversized.demand.(3) = 5);
  let fixed = Rules2.ctx2_of ~m:machine ~decoder_bandwidth:2 code in
  let body = Rules2.maintain_block fixed RData (Lit 0) (Var "rounds") in
  for rounds = 0 to 17 do
    let nodes = Resource_schedule.collect (Rules2.hold_of machine) None [] []
      ["rounds",rounds] 0 body in
    let reads = List.concat_map (fun (n:Resource_schedule.node) -> match n.body with
      | Op ({kind=DecodeSyndrome _;_} as op) ->
          check "every decoder batch fits bandwidth" (n.demand.(3) <= 2);
          Resource_schedule.records [] op.reads
      | _ -> []) nodes in
    let writes = List.concat_map (fun (n:Resource_schedule.node) -> match n.body with
      | Op op -> Resource_schedule.records [] op.writes | _ -> []) nodes in
    check "all records decoded exactly once and in order" (reads = writes);
    check "symbolic batch clock includes every decoder job"
      (Resource_schedule.value ["rounds",rounds] fixed.t =
        7700*rounds + 2000*Decode_batch.count rounds 2)
  done;
  List.iter (fun bandwidth -> List.iter (fun latency ->
    match Decode_batch.rounds_per_job ~bits_per_us:bandwidth ~latency_ns:latency ~checks:2 with
    | Error _ -> () (* The impossible one-round case is tested separately above. *)
    | Ok capacity ->
        let m = {machine with decoder_latency_ns=latency} in
        let context = Rules2.ctx2_of ~m ~decoder_bandwidth:bandwidth code in
        let body = Rules2.maintain_block context RData (Lit 0) (Var "rounds") in
        for rounds = 0 to 13 do
          let nodes = Resource_schedule.collect (Rules2.hold_of m) None [] []
            ["rounds",rounds] 0 body in
          let decoders = List.filter (fun (n:Resource_schedule.node) -> match n.body with
            | Op {kind=DecodeSyndrome _;_} -> true | _ -> false) nodes in
          check "machine-dependent number of jobs"
            (List.length decoders = Decode_batch.count rounds capacity);
          check "machine-dependent rate bound"
            (List.for_all (fun (n:Resource_schedule.node) -> n.demand.(3) <= bandwidth) decoders);
          check "machine-dependent elapsed time"
            (Resource_schedule.value ["rounds",rounds] context.t =
              7700*rounds + latency*Decode_batch.count rounds capacity)
        done) [1000;1500;2000;3000]) [1;2;3;7];
  if Array.length Sys.argv = 3 && Sys.argv.(1) = "--export" then begin
    let released = Rules2.release_at_last_use ~scope_end:fixed.t machine body in
    let out = open_out_bin Sys.argv.(2) in
    Fun.protect ~finally:(fun () -> close_out out) (fun () ->
      let lines = [
        "# Actual Rules2.maintain_block output; [[4,2,2]], +XXXX and +ZZZZ, five rounds.";
        "# schedule d=2 react=2000 factories=1";
        "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=100"] @
        Rules2.machine_block fields @ [
        "spec program:";
        "  resource { qubits: 5 total, runtime: 44500 ns }";
        "params  rounds"; "witness rounds=5";
        "program[data: 4, ancilla: 2*rounds, c: 0, syndrome: 2*rounds]:"] @
        Sys_ast.prog_lines 1 released in
      output_string out (String.concat "\n" lines ^ "\n"));
    let concrete = Rules2.ctx2_of ~m:machine ~decoder_bandwidth:2 code in
    let concrete_body = Rules2.maintain_block concrete RData (Lit 0) (Lit 5) in
    let concrete_body = Rules2.release_at_last_use ~scope_end:concrete.t machine concrete_body in
    let file : Sys_ast.sys_file = {
      mhdr=["# schedule d=2 react=2000 factories=1";
        "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=100"];
      mblock=Rules2.machine_block fields;
      sblock=["spec program:\n  resource { qubits: 5 total, runtime: 44500 ns }"];
      params=[];witness=[];gadgets=[];body=concrete_body;
      ftotals={t_data=Lit 4;t_anc=Lit 10;t_c=Lit 0;t_syn=Lit 10} } in
    let scheduled = Resource_schedule.optimize ~hold:(Rules2.hold_of machine)
      ~mkvs:fields ~factory:None file in
    let nodes = Resource_schedule.collect (Rules2.hold_of machine) None [] []
      scheduled.witness 0 scheduled.body in
    let finish = List.fold_left (fun time (n:Resource_schedule.node) ->
      max time (Resource_schedule.time n.body + n.duration)) 0 nodes in
    check "resource scheduler overlaps decoder work" (finish < 44500);
    Printf.printf "scheduled maintenance finishes at %d ns\n" finish;
    let out = open_out_bin (Filename.remove_extension Sys.argv.(2) ^ "_scheduled.sysprog") in
    Fun.protect ~finally:(fun () -> close_out out) (fun () ->
      output_string out (Sys_ast.render scheduled))
  end;
  print_endline "decode batching: oversized reproduction and symbolic round coverage passed"
