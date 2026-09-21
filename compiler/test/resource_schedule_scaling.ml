open Formalrv_compile
open Sys_ast
open Gexpr

let () =
  let count=100000 in
  let body=List.init count (fun i -> Op (mk (Gate1q "H") ~at:(Lit(100*i))
    ~sites:[site_at RData (Lit 0)])) |> seq_all in
  let hold = function Gate1q _ -> 100 | _ -> 0 in
  let nodes=Resource_schedule.collect hold None [] [] [] 0 body in
  assert(List.length nodes=count);
  let peaks=Resource_schedule.service_peaks nodes in
  assert(peaks=[|1;0;0;0;0;0|]);
  let finish,peak,_=Resource_schedule.search [|1;0;0;0;0;0;1|] 1 nodes 0 in
  assert(finish=100*count && peak=1);
  let route=Resource_schedule.primitive (fun _ -> 1000) None
    (mk Route ~sites:[site_at RData (Lit 0);site_at RData (Lit 1)]) in
  let opaque={route with body=Call("opaque",[],Lit 0)} in
  let gate=Resource_schedule.primitive (fun _ -> 200) None
    (mk (Gate2q "CNOT") ~sites:[site_at RData (Lit 0);site_at RData (Lit 1)]) in
  (match Resource_schedule.search [|1;0;0;0;4;0;2|] 2 [opaque;gate] 0 with
   | _ -> failwith "mixed call/routing region guessed an unexported route protocol"
   | exception Resource_schedule.Unsupported
       "two-qubit gate needs a caller-owned route across opaque boundaries" -> ());
  Printf.printf "scalable scheduler: 100000 instructions, exact 10000000 ns causal chain, peak 1\n";
  let repetitions=33333 in
  let pulse={gname="pulse";gformals=[];gspan=Lit 1000;
    gtotals={t_data=Lit 1;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0};
    gbody=seq_all (List.map (fun t -> Op (mk (Gate1q "H") ~at:(Lit t)
      ~sites:[site_at RData (Lit 0)])) [0;900])} in
  let mixed=List.init repetitions (fun i ->
    [Call("pulse",[],Lit (2200*i));
     Op (mk Route ~at:(Lit (2200*i+1000))
       ~sites:[site_at RData (Lit 1);site_at RData (Lit 2)]);
     Op (mk (Gate2q "CNOT") ~at:(Lit (2200*i+2000))
       ~sites:[site_at RData (Lit 1);site_at RData (Lit 2)])])
    |> List.concat |> seq_all in
  let hold=function Gate1q _ -> 100 | Gate2q _ -> 200 | Route -> 1000 | _ -> 0 in
  let nodes=Resource_schedule.collect ~profiles:["pulse",[|1;0;0;0;0;0|]]
    hold None [pulse] [] [] 0 mixed in
  assert(List.length nodes=3*repetitions);
  let finish,peak,_=Resource_schedule.search [|2;0;0;0;4;0;3|] 3 nodes 0 in
  assert(finish=1200*repetitions && peak=3);
  Printf.printf
    "scalable opaque routing: 99999 caller nodes, 33333 cached gadget calls, 39999600 ns, peak 3\n"
