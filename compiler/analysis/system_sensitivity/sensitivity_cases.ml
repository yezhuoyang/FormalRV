open Service_model

let near name actual expected =
  if abs_float (actual -. expected) > 1e-10 *. max 1. (abs_float expected) then
    failwith (Printf.sprintf "%s: got %.15g expected %.15g" name actual expected)
let rejects name f =
  let raised = try ignore (f ()); false with Invalid_argument _ -> true in
  if not raised then failwith (name ^ ": invalid input accepted")

let () =
  let ge,g25,cx = match papers with [a;b;c] -> a,b,c | _ -> assert false in
  (* Independent numeric examples: checks/cycle, decimal byte units, and exact
     plotted 0.5/1/2 TB/s choices. These catch bit/byte and us/ms mistakes. *)
  near "GE21 bytes/s" (syndrome_bits_per_s ge /. 8.) 1_117_116_000_000.;
  near "GE21 0.5 TB/s gap" (supply_gap ~required:(bandwidth_reference ge) ~supplied:0.5) 2.234232;
  near "GE21 1 TB/s gap" (supply_gap ~required:(bandwidth_reference ge) ~supplied:1.) 1.117116;
  near "GE21 2 TB/s plateau" (supply_gap ~required:(bandwidth_reference ge) ~supplied:2.) 1.;
  near "G25 hot-only GB/s" (bandwidth_reference g25) 20.046;
  near "CX26 processor-only MB/s" (bandwidth_reference cx) 1.2375;
  near "10 to 100 us" (latency_gap ~budget:10. ~latency:100.) 10.;
  near "faster latency plateau" (latency_gap ~budget:10. ~latency:5.) 1.;
  near "CX26 routing scenario" cx.route_budget (40./.3.);
  near "GE21 1q gates in one H layer" (gate_reference ge) 4.468464;
  near "GE21 5000 parallel 1q gates" (gate_layer_gap ~required:4_468_464. ~capacity:5_000.) 23.325;
  near "G25 1000 parallel 1q gates" (gate_layer_gap ~required:80_184. ~capacity:1_000.) 3.;
  near "CX26 10 parallel 1q gates" (gate_layer_gap ~required:4_950. ~capacity:10.) 13.35;
  near "one gate layer at capacity" (gate_layer_gap ~required:100. ~capacity:100.) 1.;
  near "two gate waves" (gate_layer_gap ~required:100. ~capacity:50.) 1.025;
  near "integer gate capacity" (gate_layer_gap ~required:100. ~capacity:49.9) 1.05;
  near "GE21 decoder Tcheck/s" (decoder_reference ge) 8.936928;
  near "G25 decoder Gcheck/s" (decoder_reference g25) 160.368;
  near "CX26 decoder Mcheck/s" (decoder_reference cx) 9.9;
  near "GE21 route 54 us" (latency_gap ~budget:ge.route_budget ~latency:54.) 2.;
  rejects "sub-gate capacity" (fun () -> gate_layer_gap ~required:100. ~capacity:0.5);
  rejects "zero capacity" (fun () -> supply_gap ~required:1. ~supplied:0.);
  rejects "negative latency" (fun () -> latency_gap ~budget:10. ~latency:(-1.));
  rejects "nonfinite capacity" (fun () -> supply_gap ~required:1. ~supplied:infinity);
  List.iter (fun p ->
    let d=bandwidth_reference p in
    let h=float_of_int p.checks /. 2. in
    near (p.id ^ " gate knee") (gate_layer_gap ~required:h ~capacity:(gate_reference p *. p.gate_scale)) 1.;
    near (p.id ^ " decoder knee") (supply_gap ~required:(decoder_reference p) ~supplied:(decoder_reference p)) 1.;
    near (p.id ^ " routing knee") (latency_gap ~budget:p.route_budget ~latency:p.route_budget) 1.;
    near (p.id ^ " half capacity") (supply_gap ~required:d ~supplied:(d/.2.)) 2.;
    near (p.id ^ " knee") (supply_gap ~required:d ~supplied:d) 1.;
    near (p.id ^ " surplus") (supply_gap ~required:d ~supplied:(2.*.d)) 1.) papers;
  print_endline "conditional sensitivity cases passed"
