open Gap_attribution

let expect name actual wanted = if not (Q.equal actual wanted) then failwith name

let rejects name f =
  let raised =
    try
      ignore (f ());
      false
    with Invalid_argument _ -> true
  in
  if not raised then failwith (name ^ " should reject")

let () =
  expect "negative fractional decimal" (decimal "-0.25") (Q.make (Z.of_int (-1)) (Z.of_int 4));
  expect "large runtime exact" (add (integer "99992048350300762000") Q.one) (integer "99992048350300762001");
  let rows =
    [
      item "a" "cost" (of_int 30);
      item "credit" "baseline credit" (of_int (-10));
      item "b" "remaining" (of_int 60);
    ]
  in
  let ss = staircase ~baseline:(of_int 20) ~full:(of_int 100) rows in
  let last = List.hd (List.rev ss) in
  expect "signed staircase closes" last.after (of_int 100);
  if abs_float (List.fold_left (fun a s -> a +. s.gap_percent) 0. ss -. 100.) > 1e-12 then
    failwith "gap percentages reconcile";
  if abs_float ((List.hd ss).gap_percent -. 37.5) > 1e-12 then failwith "gap denominator not runtime";
  rejects "unallocated remainder" (fun () -> staircase ~baseline:(of_int 20) ~full:(of_int 101) rows);
  rejects "overlapping named component" (fun () ->
      reconcile ~expected:(of_int 60) [ item "a" "first" (of_int 30); item "a" "second" (of_int 30) ]);
  rejects "zero denominator" (fun () -> percent ~denominator:Q.zero Q.one);
  let removals =
    removal_chain ~baseline:(of_int 20) ~full:(of_int 100)
      [ ("first", "first", of_int 70); ("second", "second", of_int 75) ]
  in
  expect "removal includes a slowdown interaction" (List.nth removals 1).ns (of_int (-5));
  expect "unexplained excess retained" (List.nth removals 2).ns (of_int 55);
  rejects "negative experiment time" (fun () ->
      removal_chain ~baseline:(of_int 20) ~full:(of_int 100) [ ("bad", "bad", of_int (-1)) ]);
  let ns = List.map of_int in
  expect "ordered interval accounting"
    (sum (ordered_spans ~expected_end:(of_int 100) (ns [ 0; 20; 70; 100 ])))
    (of_int 100);
  rejects "compensating backwards interval" (fun () ->
      ordered_spans ~expected_end:(of_int 100) (ns [ 0; 70; 20; 100 ]));
  rejects "wrong interval endpoint" (fun () -> ordered_spans ~expected_end:(of_int 100) (ns [ 0; 20; 99 ]));
  rejects "missing time origin" (fun () -> ordered_spans ~expected_end:(of_int 100) (ns [ 20; 70; 100 ]));
  print_endline "exact gap attribution cases passed"
