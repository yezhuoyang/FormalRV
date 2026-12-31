open Service_model

let near name actual expected =
  if abs_float (actual -. expected) > 1e-10 *. max 1. (abs_float expected) then
    failwith (Printf.sprintf "%s: got %.15g expected %.15g" name actual expected)

let rejects name f =
  let raised =
    try
      ignore (f ());
      false
    with Invalid_argument _ -> true
  in
  if not raised then failwith (name ^ ": invalid input accepted")

let () =
  let ge, g25, cx = match papers with [ a; b; c ] -> (a, b, c) | _ -> assert false in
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
  near "CX26 routing scenario" cx.route_budget (40. /. 3.);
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
  List.iter
    (fun p ->
      let d = bandwidth_reference p in
      let h = float_of_int p.checks /. 2. in
      near (p.id ^ " gate knee") (gate_layer_gap ~required:h ~capacity:(gate_reference p *. p.gate_scale)) 1.;
      near (p.id ^ " decoder knee")
        (supply_gap ~required:(decoder_reference p) ~supplied:(decoder_reference p))
        1.;
      near (p.id ^ " routing knee") (latency_gap ~budget:p.route_budget ~latency:p.route_budget) 1.;
      near (p.id ^ " half capacity") (supply_gap ~required:d ~supplied:(d /. 2.)) 2.;
      near (p.id ^ " knee") (supply_gap ~required:d ~supplied:d) 1.;
      near (p.id ^ " surplus") (supply_gap ~required:d ~supplied:(2. *. d)) 1.)
    papers;
  print_endline "conditional sensitivity cases passed"

let () =
  let open Cain_xu_replay in
  let timing = { parallelism = 10; injection_batches = 2; distance = 20; cycle_ms = 1. } in
  (* Hand traces: [6;6] consumes 6+4+2 from two reservoirs, not two
     independent per-layer batches. Every chunk in the wide second layer
     incurs all three PPMs, even though its last chunk has only two gates. *)
  let r = replay timing [ 6; 6 ] in
  near "reservoir batches" (float_of_int r.factory_batches) 2.;
  near "reservoir consumption steps" (float_of_int r.consumption_steps) 3.;
  near "wide remainder keeps fixups" (float_of_int r.ppm_layers) 9.;
  near "remaining reservoir" (float_of_int r.unused_states) 8.;
  near "reservoir example cycles" r.total_cycles 600.;
  (* A small layer retains its teleportation. Later full fixups absorb its
     correction; a trailing small layer must instead flush before return. *)
  let small = replay timing [ 3; 6 ] in
  near "small teleport retained" (float_of_int small.ppm_layers) 4.;
  near "absorbed fixup has no final flush" (float_of_int small.final_flush_layers) 0.;
  near "small then wide cycles" small.total_cycles (240. +. (160. /. 3.));
  let trailing = replay timing [ 6; 3 ] in
  near "trailing correction flush" (float_of_int trailing.final_flush_layers) 2.;
  near "trailing correction cycles" trailing.total_cycles 320.;
  near "exactly five convention" (float_of_int (replay timing [ 5 ]).ppm_layers) 3.;
  near "empty profile" (replay timing []).total_cycles 0.;
  let slower = replay { timing with cycle_ms = 2. } [ 6; 6 ] in
  near "clock scaling" slower.seconds (2. *. r.seconds);
  near "clock does not change cycles" slower.total_cycles r.total_cycles;
  let more_injection = replay { timing with injection_batches = 4 } [ 6; 6 ] in
  near "batch latency scaling" more_injection.distillation_cycles (2. *. r.distillation_cycles);
  near "batch latency leaves PPMs" more_injection.ppm_cycles r.ppm_cycles;
  let farther = replay { timing with distance = 40 } [ 6; 6 ] in
  near "distance scales PPMs" farther.ppm_cycles (2. *. r.ppm_cycles);
  near "distance leaves distillation" farther.distillation_cycles r.distillation_cycles;
  (* Independently published Draper modulo-adder count and depth formulae:
     10n-6wt(n-1)-6floor(log2(n-1))-12, and 46 Toffoli layers at n=2048.
     The short n=8 case catches shifted P/G/C endpoints without fitting a
     paper headline. No 97-day or 102k target participates in this test. *)
  let n8 = draper_modular_profile 8 in
  let expected8 = [ 7; 2; 3; 1; 1; 3; 2; 2; 3; 1; 1; 3; 2; 7 ] in
  if n8 <> expected8 then failwith "Draper n=8 P/G/C profile";
  let profile = draper_modular_profile 2048 in
  let paper_timing = { timing with parallelism = 1160 } in
  let u = replay paper_timing profile in
  near "Draper modulo-2048 gate count" (float_of_int u.toffolis) 20_342.;
  near "Draper modulo-2048 layers" (float_of_int u.logical_layers) 46.;
  near "RSA factory batches" (float_of_int u.factory_batches) 18.;
  near "RSA consumption steps" (float_of_int u.consumption_steps) 63.;
  near "RSA total cycles" u.total_cycles (19_880. /. 3.);
  let base, speed, days = proxy_days ~n:2048 ~baseline_toffolis:6.5e9 paper_timing profile profile in
  near "expected-factoring baseline" base (812_500. /. 81.);
  near "mean speedup" speed (112_640. /. 994.);
  near "equal-profile proxy days" days (base /. speed);
  let s = space ~n:2048 ~original_logicals:6144 ~parallelism:1160 ~injection_batches:2 ~gamma:2. in
  near "processor logicals with QCLA" (float_of_int s.processor_logicals) 8170.;
  near "factory footprint" s.one_factory_footprint 5220.;
  near "cultivation footprint" s.cultivation_footprint 42_340.;
  near "resource-space reuse" s.physical_qubits 105_205.;
  let s3 = space ~n:2048 ~original_logicals:6144 ~parallelism:1160 ~injection_batches:2 ~gamma:3. in
  near "operation-dominated peak" s3.physical_qubits 122_025.;
  let masked_space =
    space ~n:2048 ~original_logicals:(6144 + 4096) ~parallelism:1160 ~injection_batches:2 ~gamma:2.
  in
  near "masked control includes its ancillas" masked_space.physical_qubits 123_637.;
  rejects "zero parallelism" (fun () -> replay { timing with parallelism = 0 } [ 1 ]);
  rejects "zero layer" (fun () -> replay timing [ 0 ]);
  rejects "unsupported QCLA width" (fun () -> draper_modular_profile 7);
  rejects "zero injection batches" (fun () -> replay { timing with injection_batches = 0 } [ 1 ]);
  rejects "negative gamma" (fun () ->
      space ~n:2048 ~original_logicals:6144 ~parallelism:1160 ~injection_batches:2 ~gamma:(-1.));
  print_endline "Cain-Xu conditional contract replay cases passed"
