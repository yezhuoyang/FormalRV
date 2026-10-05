open Formalrv_compile
open Gexpr
open Sys_ast

let code = Code.of_name "surface" 27
let gates count = List.init count (fun i ->
  (if i mod 3=0 then "CNOT" else if i mod 3=1 then "CZ" else "CY"),
  [site_at RData (Lit 0);site_at RData (Lit (i+1))])
let fields bandwidth latency = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 28 total, factories: 0 total, max_parallel_gates: 96 total, " ^^
   "decoders: 12 total, classical_data_bandwidth: 192 bits/us, " ^^
   "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: 20 qubits/us, " ^^
   "gate1q_ns: 40 ns, gate2q_ns: 80 ns, measure_ns: 700 ns, reset_ns: 400 ns, " ^^
   "route_latency_ns: %d ns, decoder_latency_ns: 12000 ns, " ^^
   "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 40 ns }") bandwidth latency)

(* Remove routing and timestamps, retaining every gate, loop and operand. *)
let rec quantum = function
  | Op {kind=Route;_} -> Skip
  | Op op -> Op {op with at=Lit 0}
  | Seq (a,b) -> mk_seq (quantum a) (quantum b)
  | ForRange(v,lo,hi,_,body) -> ForRange(v,lo,hi,Lit 0,quantum body)
  | Guard(s,body) -> Guard(s,quantum body)
  | p -> p

let () =
  let old_same a b = reg_pretty a.sreg=reg_pretty b.sreg &&
    fold a.sidx=fold b.sidx && a.shi=b.shi in
  let x=Var "x" and y=Var "y" in
  let terms=[Lit 0;Lit 1;x;y;Add(x,Lit 0);Sub(x,y);Add(x,y);Mul(x,y);
    Div(x,y);Mod(x,y);Pow(x,Lit 2);Arr("t",x);TableMax("t",y)] in
  let sites=List.concat_map(fun e->List.concat_map(fun reg->
    [site_at reg e;{(site_at reg e) with shi=Some e};
     {(site_at reg e) with shi=Some(Add(e,Lit 0))}]) [RData;RAnc;RAncPatch])terms in
  List.iter(fun a->List.iter(fun b->assert(Routing_ladder.same a b=old_same a b))sites)sites;
  (* Equal, independently allocated DAGs have billions of represented leaves.
     Equality and unequal offsets must not expand the common tree prefixes. *)
  let rec dag depth=if depth=0 then Var "clock" else
    let child=dag(depth-1) in Add(child,Sub(child,Var "offset")) in
  with_physical_fold_cache(fun()->
    let left=dag 32 and right=dag 32 in
    let a=site_at RData left and b=site_at RData right in
    assert(Routing_ladder.same a b);
    assert(not(Routing_ladder.same a (site_at RData (Add(right,Lit 1)))));
    assert(Routing_ladder.same {a with shi=Some left} {b with shi=Some right});
    assert(not(Routing_ladder.same {a with shi=Some left} {b with shi=Some(Add(right,Lit 0))})));
  let cases=["two",2,1000,27,29160,27000;
             "three",3,1000,27,16160,13667;
             "ge2021",12,1500,27,5160,2500;
             "latency",12,1000,27,5160,2500] in
  (* Bounds above are authored independently of scheduler output; no measurement
     of that output is used to fill the input contract. *)
  List.iter (fun (name,bandwidth,latency,count,upper,lower) ->
    let fields=fields bandwidth latency in
    let machine=Rules2.machine_of_kvs fields in
    let context=Rules2.ctx2_of ~m:machine ~routing_bandwidth:bandwidth code in
    let body=seq_all (Rules2.routed_ladder context (gates count)) in
    assert(context.t=Lit upper);
    let input : sys_file={mhdr=Rules2.machine_header 27 machine;
      mblock=Rules2.machine_block fields;
      sblock=[Printf.sprintf "spec program:\n  resource { qubits_min: 28 total, qubits: 28 total, runtime_min: %d ns, runtime: %d ns }" lower upper];
      params=[];witness=[];gadgets=[];body;
      ftotals={t_data=Lit 28;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}} in
    let output=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fields
      ~factory:None input in
    assert(output.body=input.body);
    if Array.length Sys.argv=2 then Artifact_io.write_file
      (Filename.concat Sys.argv.(1) (name^".sysprog")) (render output)) cases;
  for limit=2 to 30 do
    for count=0 to 80 do
      let original=gates count in
      let groups=Routing_ladder.groups ~limit ~sites:snd original in
      assert(List.concat_map snd groups=original);
      List.iter (fun (sites,body) ->
        assert(body<>[] && List.length sites<=limit);
        List.iter (fun (_,operands) -> List.iter (fun st ->
          assert(List.exists (Routing_ladder.same st) sites)) operands) body) groups
    done
  done;
  List.iter (fun (bandwidth,latency) ->
    assert(match Routing_ladder.capacity ~qubits_per_us:bandwidth ~latency_ns:latency with
      | Error _ -> true | _ -> false)) [0,1000;1,1000;12,0;max_int,max_int];
  let factor logical lkind : Qec_ast.lfactor =
    {lfam="LogicData";patch=Lit 0;logical;lkind;bound_depth=0; lsel = None} in
  List.iter (fun factors ->
    let context bandwidth=Rules2.ctx2_of ~routing_bandwidth:bandwidth code in
    let before=Rules2.merge_circuit (context 1000) factors in
    let after=Rules2.merge_circuit (context 12) factors in
    assert(quantum before=quantum after))
    [[factor (Lit 0) Qppm_ast.Z];[factor (Lit 0) Qppm_ast.Y];
     [factor (Lit 0) Qppm_ast.X;factor (Lit 0) Qppm_ast.Z]];
  List.iter (fun row -> List.iter (fun dreg ->
    let lower bandwidth=Rules2.check_round ~dreg
      (Rules2.ctx2_of ~routing_bandwidth:bandwidth code) (Lit 0) (Lit 100) (Lit 0) 0 row in
    assert(quantum (lower 2)=quantum (lower 1000))) [RData;RAncPatch])
    [Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ";
     Code.oper_of_word ~negative:true "XYZYX"];
  Printf.printf "routing ladders: 2349 ordered partitions, four machine schedules, capacity refusals and unchanged surgery gates/loops passed\n"
