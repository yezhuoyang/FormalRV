open Formalrv_compile
let expect label condition = if not condition then failwith label
let refused label action =
  match (try action (); false with Machine_decl.Bad _ | Gexpr.Refused _ -> true) with
  | true -> () | false -> failwith (label ^ " was accepted")
let spec runtime = "spec program:\n  resource { qubits_min: 1 total, qubits: 1 total, runtime_min: 0 ns, runtime: " ^ runtime ^ " }"
let () =
  let read text = List.hd (System_contracts.parse (spec text)) in
  let value text env = List.assoc "runtime" (System_contracts.evaluate env (read text)) in
  expect "right associative power" (value "2^3^2 ns" [] = 512);
  expect "parenthesized power" (value "(2^3)^2 ns" [] = 64);
  expect "natural division by zero" (value "7/0 ns" [] = 0);
  expect "natural remainder by zero" (value "7%0 ns" [] = 7);
  expect "monus" (value "2-7 ns" [] = 0);
  expect "unit conversion" (value "(3+2*n) us" ["n",5] = 13000);
  expect "equivalent carried constant units"
    (not (System_contracts.carry [spec "1 us"] (spec "1000 ns")));
  List.iter (fun n -> expect "parametric bound"
    (value "3000+800*n ns" ["n",n] = 3000+800*n)) [0;2;17;50000];
  expect "Unicode product" (value "3\xc2\xb7n ns" ["n",7] = 21);
  refused "missing unit" (fun () -> ignore (read "3+n"));
  refused "wrong dimension" (fun () -> ignore (read "3+n total"));
  refused "negative" (fun () -> ignore (read "-3 ns"));
  refused "unbound parameter" (fun () -> ignore (value "n ns" []));
  refused "constant-only envelope API" (fun () -> ignore (System_contracts.envelopes [spec "n ns"]));
  refused "overflow" (fun () -> ignore (read "2^64 ns"));
  refused "different symbolic carried contract" (fun () -> ignore
    (System_contracts.carry [spec "3+n ns"] (spec "4+n ns")));
  let open Gexpr in
  let open Sys_ast in
  let pulse = {gname="pulse";gformals=["q";"n"];gspan=Mul(Lit 100,Var "n");
    gtotals={t_data=Lit 1;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0};
    gbody=ForRange("i",Lit 0,Var "n",Lit 100,
      Op(mk (Gate1q "H") ~sites:[site_at RData (Var "q")]))} in
  let contract = "spec pulse:\n  resource { qubits: n-n+1 total, runtime: 100*n ns, " ^
    "gates: n total, factories: 0 total, decoders: 0 total, " ^
    "classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, " ^
    "ancilla_bandwidth: 0 qubits/us }" in
  let contracts = System_contracts.parse contract in
  let body = seq_all [Call("pulse",[Lit 0;Lit 1],Lit 0);Call("pulse",[Lit 1;Lit 3],Lit 0)] in
  let nodes = Resource_schedule.collect ~contracts (fun _ -> 100) None [pulse] [] ["n",0] 0 body in
  expect "per-instance contract duration" (List.map (fun n -> n.Resource_schedule.duration) nodes = [100;300]);
  expect "per-instance contract service" (List.map (fun n -> n.Resource_schedule.demand.(0)) nodes = [1;3]);
  let too_small = System_contracts.parse ("spec pulse:\n  resource { qubits: n-n+1 total, " ^
    "runtime: 100*(n-1) ns, gates: 1 total, factories: 0 total, decoders: 0 total, " ^
    "classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, " ^
    "ancilla_bandwidth: 0 qubits/us }") in
  refused "gadget symbolic runtime" (fun () -> ignore
    (Resource_schedule.collect ~contracts:too_small (fun _ -> 100) None [pulse] [] [] 0 body));
  print_endline "symbolic resource contracts: PASS"
