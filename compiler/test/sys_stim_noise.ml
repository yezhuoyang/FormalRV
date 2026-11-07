(* The noise core of the Stim exporter (docs/design/STIM_LER_EXPORT.md, sections 3 to 5): the
   Pauli-Lindblad calculus against closed forms, and the profile reader's acceptances and refusals. *)
open Formalrv_compile
module PL = Pauli_lindblad
module P = Noise_profile

let check name ok = if not ok then failwith ("sys_stim_noise: " ^ name)
let close ?(tol = 1e-12) a b = Float.abs (a -. b) <= tol *. Float.max 1. (Float.abs b)

let refuses name f = check name (match f () with _ -> false | exception _ -> true)

let machine = [ ("gate1q_ns", "25 ns"); ("gate2q_ns", "50 ns"); ("measure_ns", "550 ns"); ("reset_ns", "250 ns");
                ("route_latency_ns", "1000 ns"); ("qubits", "100 total") ]

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir "FormalRV.lean") then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "sys_stim_noise: repository root not found" else find_root parent

let fixture name = P.read (Filename.concat (find_root (Sys.getcwd ())) ("compiler/test/fixtures/sys_stim/" ^ name))

let () =
  (* relax: f_X = f_Y = exp(-t/T2), f_Z = exp(-t/T1) *)
  let t1 = 100_000. and t2 = 80_000. and t = 353_800. in
  let fx, fy, fz = PL.fidelities (PL.channel (PL.weights (PL.of_relax ~t1_ns:t1 ~t2_ns:t2) t)) in
  check "relax f_X" (close fx (exp (-. t /. t2)));
  check "relax f_Y" (close fy (exp (-. t /. t2)));
  check "relax f_Z" (close fz (exp (-. t /. t1)));
  refuses "T2 above 2 T1" (fun () -> PL.of_relax ~t1_ns:10. ~t2_ns:30.);
  (* depolarize1 p per D integrates to p over D *)
  let px, py, pz = PL.channel (PL.weights (PL.of_depolarize_per 0.003 ~duration_ns:25.) 25.) in
  check "depolarize per D" (close px 0.001 && close py 0.001 && close pz 0.001);
  (* windows add: idle for t then t' is idle for t + t' *)
  let r = PL.of_relax ~t1_ns:t1 ~t2_ns:t2 in
  let a = PL.channel (PL.weights r 1000.) and b = PL.channel (PL.weights r 2500.) in
  let ax, ay, az = PL.compose a b and cx, cy, cz = PL.channel (PL.weights r 3500.) in
  check "composition" (close ax cx && close ay cy && close az cz);
  (* a Pauli channel per D round-trips through its rates *)
  let q = (0.002, 0.0005, 0.004) in
  let qx, qy, qz = PL.channel (PL.weights (PL.of_pauli_per q ~duration_ns:40.) 40.) in
  let ex, ey, ez = q in
  check "pauli per D round trip" (close ~tol:1e-9 qx ex && close ~tol:1e-9 qy ey && close ~tol:1e-9 qz ez);
  refuses "fully depolarizing is not a Markovian rate" (fun () -> PL.of_pauli_per (0.25, 0.25, 0.25) ~duration_ns:1.);
  refuses "negative rate" (fun () -> PL.of_pauli_per (0.1, 0.1, 0.) ~duration_ns:1. |> fun r ->
    if r.PL.rz < 0. then failwith "negative" else r);

  (* profiles *)
  let si = fixture "si1000.noise" in
  let b = P.bind si ~machine in
  let state _ = 0. in
  let w = PL.weights (P.idle_rates b ~state) 25. in
  let ix, iy, iz = PL.channel w in
  check "si1000 idle per layer" (close ix (0.0001 /. 3.) && close iy (0.0001 /. 3.) && close iz (0.0001 /. 3.));
  let ds, _ = P.after_op b ~state ~tau:1000. P.Route None in
  check "si1000 route = 20 two-qubit gate times"
    (match ds with [ P.D_depolarize1 p ] -> close p (0.75 *. (1. -. ((1. -. 0.004 /. 3.) ** 20.))) | _ -> false);
  let ds, _ = P.before b ~state ~tau:550. P.Measure None in
  check "si1000 measurement flip" (ds = [ P.D_flip 0.005 ]);
  let ion = P.bind (fixture "trapped_ion_qccd.noise") ~machine in
  let ds0, _ = P.after_op ion ~state:(fun _ -> 0.) ~tau:50. P.Gate2q (Some "CNOT") in
  let ds6, _ = P.after_op ion ~state:(fun _ -> 6.) ~tau:50. P.Gate2q (Some "CNOT") in
  check "heating raises gate error"
    (match ds0, ds6 with [ P.D_depolarize2 a ], [ P.D_depolarize2 c ] -> close a 0.0011 && close c 0.0023 | _ -> false);
  let _, us = P.after_op ion ~state ~tau:1000. P.Route None in
  check "route heats" (us = [ P.U_incr ("n", 6.) ]);
  ignore (P.bind (fixture "uniform_depolarizing.noise") ~machine);

  let base = "noise t:\n  idle: dephase t2=1 ms\n" in
  refuses "no route rule" (fun () -> P.parse base);
  refuses "no idle rule" (fun () -> P.parse "noise t:\n  after route: depolarize1 0.001\n");
  refuses "leakage is phase 2" (fun () -> P.parse (base ^ "  after route: leak 0.001\n"));
  refuses "one rule per trigger" (fun () -> P.parse (base ^ "  after route: depolarize1 0.001\n  after route: flip 0.001\n"));
  refuses "continuous channel on an event" (fun () -> P.parse (base ^ "  after route: dephase t2=1 ms\n"));
  refuses "a two-qubit channel on a one-qubit kind" (fun () -> P.parse (base ^ "  after route: depolarize1 0.001\n  after gate1q: depolarize2 0.001\n"));
  refuses "comments" (fun () -> P.parse (base ^ "  after route: depolarize1 0.001 # transport\n"));
  refuses "a route without effect" (fun () -> P.bind (P.parse (base ^ "  after route: depolarize1 0\n")) ~machine);
  refuses "an idle rule without effect" (fun () -> P.bind (P.parse "noise t:\n  idle: depolarize1 0 per 1 us\n  after route: flip 0.01\n") ~machine);
  refuses "unknown name" (fun () -> P.bind (P.parse (base ^ "  after route: depolarize1 q\n")) ~machine);
  let replacing = P.bind (P.parse (base ^ "  after route: depolarize1 0.001\n  spectator measure all_live: depolarize1 0.002 per measure_ns; replaces idle\n")) ~machine in
  check "a spectator window can replace idle" (P.spectator_replaces_idle replacing P.Measure None P.All_live);
  check "only where it says so" (not (P.spectator_replaces_idle replacing P.Reset None P.All_live));
  refuses "replaces idle belongs to spectator rules" (fun () -> P.parse (base ^ "  after route: depolarize1 0.001; replaces idle\n"));
  check "si1000's readout windows replace idle" (P.spectator_replaces_idle b P.Measure None P.All_live);
  let gate_rule = P.parse (base ^ "  after route: depolarize1 0.001\n  after gate2q: depolarize2 0.001\n  after CZ: depolarize2 0.002\n") in
  let g = P.bind gate_rule ~machine in
  check "a gate-name rule takes precedence"
    (fst (P.after_op g ~state ~tau:50. P.Gate2q (Some "CZ")) = [ P.D_depolarize2 0.002 ]
     && fst (P.after_op g ~state ~tau:50. P.Gate2q (Some "CNOT")) = [ P.D_depolarize2 0.001 ]);
  (* loss as a rate: heralded, its own weight, 1 - (1 - p)^k over k windows; unheralded, the fully
     mixing process, X, Y and Z each p/4 over one window *)
  let lh = PL.of_erase_per 0.01 ~duration_ns:1000. ~heralded:true in
  check "heralded loss over one window" (close (PL.erasure (PL.weights lh 1000.)) 0.01);
  check "heralded loss composes" (close (PL.erasure (PL.weights lh 3000.)) (1. -. (0.99 ** 3.)));
  check "heralded loss is no Pauli" (PL.channel (PL.weights lh 1000.) = (0., 0., 0.));
  let ux, uy, uz = PL.channel (PL.weights (PL.of_erase_per 0.01 ~duration_ns:1000. ~heralded:false) 1000.) in
  check "unheralded loss mixes fully" (close ux 0.0025 && close uy 0.0025 && close uz 0.0025);
  refuses "loss needs p < 1" (fun () -> PL.of_erase_per 1. ~duration_ns:1. ~heralded:true);
  let lossy = P.bind (P.parse (base ^ "  busy route: erase 0.001 per 1 ms heralded\n")) ~machine in
  check "a heralded loss rate in a window" ((P.busy_rates lossy ~state ~tau:1000. P.Route None).PL.re > 0.);
  refuses "a loss rate on an event" (fun () -> P.parse (base ^ "  after route: erase 0.001 per 1 ms heralded\n"));
  (* the neutral-atom preset on a neutral-atom machine: a route is the move's 0.1% and idle over its
     latency; the idle rule loses atoms at the trap lifetime *)
  let atoms = [ ("gate1q_ns", "1000 ns"); ("gate2q_ns", "100000 ns"); ("measure_ns", "500000 ns"); ("reset_ns", "1000 ns");
                ("route_latency_ns", "500000 ns"); ("qubits", "100 total") ] in
  let na = P.bind (fixture "neutral_atom.noise") ~machine:atoms in
  check "a move: depolarizing and loss, 0.05% each"
    (fst (P.after_op na ~state ~tau:500_000. P.Route None) = [ P.D_depolarize1 0.0005; P.D_erase (0.0005, false) ]);
  let px, _, pz = PL.channel (PL.weights (P.idle_rates na ~state) 1e9) in
  check "a second idle: loss mixes, dephasing at T2 = 1.5 s"
    (close ~tol:1e-6 px (0.000725 /. 4.) && pz > px);
  check "a CZ at 1.25 r" (fst (P.after_op na ~state ~tau:100_000. P.Gate2q (Some "CZ")) = [ P.D_depolarize2 0.00625 ]);
  print_endline "sys_stim_noise: ok"
