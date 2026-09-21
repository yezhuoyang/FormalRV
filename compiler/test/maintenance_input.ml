open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith("maintenance input: " ^ label)
let code=Code.two_logical
let fields=Machine_decl.required_of_text
  "machine { qubits: 7 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 500 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }"
let machine=Rules2.machine_of_kvs fields
let checks=Code.check_count code
let lower rounds =
  let context=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:1 code in
  context, Rules2.maintain_block context RData (Lit 0) rounds

let () =
  let context,body=lower(Var "rounds") in
  for rounds=0 to 11 do
    let env=["rounds",rounds] in
    let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] [] env 0 body in
    let decoders=List.filter(fun(n:Resource_schedule.node)->match n.body with
      | Op{kind=DecodeSyndromeInput _;_}->true | _->false) nodes in
    check "one complete syndrome per job" (List.length decoders=rounds);
    let reads=List.concat_map(fun(n:Resource_schedule.node)->match n.body with
      | Op op ->
          check "input duration charged at unchanged bandwidth" (n.demand.(3)=1);
          check "decoder input and compute both charged" (n.duration=checks*1000+500);
          Resource_schedule.records [] op.reads
      | _->assert false) decoders in
    let writes=List.concat_map(fun(n:Resource_schedule.node)->match n.body with
      | Op op->Resource_schedule.records [] op.writes | _->[]) nodes in
    check "every measurement decoded once in order" (reads=writes);
    let finish=List.fold_left(fun t(n:Resource_schedule.node)->
      max t (Resource_schedule.time n.body+n.duration)) 0 nodes in
    check "source clock includes full decode jobs"
      (Resource_schedule.value env context.t=finish)
  done;
  List.iter(fun bandwidth->
    let context=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:bandwidth code in
    let refused=try ignore(Rules2.maintain_block context RData (Lit 0) (Lit 1));false
      with Rules2.Refuse2 _ ->true in
    check "zero/overflow bandwidth still refused" refused) [0;max_int];
  if Array.length Sys.argv=2 then List.iter(fun(name,rounds,witness)->
    let context,body=lower rounds in
    let body=Rules2.release_at_last_use ~scope_end:context.t machine body in
    let file : sys_file={mhdr=[];mblock=Rules2.machine_block fields;
      sblock=["spec program:\n  resource { qubits_min: 0 total, qubits: 7 total, runtime_min: 0 ns, runtime: 1000000 ns }"];
      params=(if witness=[] then [] else ["rounds"]);witness;gadgets=[];body;
      ftotals={t_data=Lit code.n;t_anc=fold(Mul(rounds,Lit checks));t_c=Lit 0;
        t_syn=fold(Mul(rounds,Lit checks))}} in
    Artifact_io.write_file (Filename.concat Sys.argv.(1)(name ^ ".sysprog")) (render file))
    ["wide_idle_zero",Lit 0,[];"wide_idle_one",Lit 1,[];
     "wide_idle_five",Lit 5,[];"wide_idle_symbolic",Var "rounds",["rounds",5]];
  print_endline "maintenance input: 12 round counts, complete records, charged input/compute, zero and overflow refusals passed"
