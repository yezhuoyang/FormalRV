open Formalrv_compile

let expect label condition = if not condition then failwith label

let refused label action =
  match
    try
      action ();
      false
    with Machine_decl.Bad _ | Gexpr.Refused _ -> true
  with
  | true -> ()
  | false -> failwith (label ^ " was accepted")

let spec runtime =
  "spec program:\n  resource { qubits_min: 1 total, qubits: 1 total, runtime_min: 0 ns, runtime: " ^ runtime
  ^ " }"

let () =
  let read text = List.hd (System_contracts.parse (spec text)) in
  let value text env =
    Resource_expr.eval
      (fun name -> List.assoc name env)
      (List.assoc "runtime" (read text).System_contracts.expressions)
  in
  expect "right associative power" (value "2^3^2 ns" [] = 512);
  expect "parenthesized power" (value "(2^3)^2 ns" [] = 64);
  expect "natural division by zero" (value "7/0 ns" [] = 0);
  expect "natural remainder by zero" (value "7%0 ns" [] = 7);
  expect "monus" (value "2-7 ns" [] = 0);
  expect "unit conversion" (value "(3+2*n) us" [ ("n", 5) ] = 13000);
  List.iter
    (fun n -> expect "parametric bound" (value "3000+800*n ns" [ ("n", n) ] = 3000 + (800 * n)))
    [ 0; 2; 17; 50000 ];
  expect "Unicode product" (value "3\xc2\xb7n ns" [ ("n", 7) ] = 21);
  refused "missing unit" (fun () -> ignore (read "3+n"));
  refused "wrong dimension" (fun () -> ignore (read "3+n total"));
  refused "negative" (fun () -> ignore (read "-3 ns"));
  refused "overflow" (fun () -> ignore (read "2^64 ns"));
  print_endline "symbolic resource contracts: PASS"
