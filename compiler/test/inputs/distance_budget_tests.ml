(* The distance a run's error budget needs, and the machine at a distance (Distance_budget). *)
open Formalrv_compile

let checks = ref 0

let check label ok =
  incr checks;
  if not ok then failwith ("distance_budget: " ^ label)

(* Beverland2022's model: P(d) = 0.03·(10⁻⁴/10⁻²)^((d+1)/2), logical share ε/3 of ε = 1/3, a 400-ns
   round, 2d² qubits a tile. *)
let paper : Distance_budget.model =
  {
    a = Q.of_string "3/100";
    p = Q.of_string "1/10000";
    p_th = Q.of_string "1/100";
    budget = Q.of_string "1/9";
    round_ns = 400;
    tile_per_d2 = 2;
  }

let () =
  check "P(13) = 3e-16" (Q.equal (Distance_budget.rate paper 13) (Q.of_string "3/10000000000000000"));
  (* the paper's own estimate: 25,481 tiles for 1.23e10 logical steps of 13 rounds; it picks d = 13 *)
  let runtime_ns = 12_300_000_000 * 13 * 400 and qubits = 25_481 * 338 in
  (match Distance_budget.pick paper ~runtime_ns ~qubits ~at:13 with
  | Some p ->
      check "paper picks 13" (p.needed = 13 && p.fixed);
      check "paper fails 0.094"
        (Q.lt (Q.of_string "93/1000") p.fails_needed && Q.lt p.fails_needed (Q.of_string "95/1000"))
  | None -> check "paper picks a distance" false);
  (* a run 100 times longer needs 15; one 670 times longer, as our System row is, needs 17 *)
  (match Distance_budget.pick paper ~runtime_ns:(runtime_ns * 100) ~qubits ~at:13 with
  | Some p -> check "longer run needs 15" (p.needed = 15 && not p.fixed)
  | None -> check "longer run picks" false);
  (match Distance_budget.pick paper ~runtime_ns:(runtime_ns * 670) ~qubits ~at:13 with
  | Some p -> check "x670 needs 17" (p.needed = 17)
  | None -> check "x670 picks" false);
  (match Distance_budget.pick paper ~runtime_ns:8_410_220 ~qubits:112_665 ~at:13 with
  | Some p -> check "small run needs less" (p.needed < 13 && p.needed mod 2 = 1)
  | None -> check "small run picks" false);
  (* the needed distance is monotone in the run's length *)
  let needed r =
    match Distance_budget.pick paper ~runtime_ns:r ~qubits ~at:13 with Some p -> p.needed | None -> max_int
  in
  let rs = List.init 20 (fun i -> runtime_ns / 1000 * (1 lsl i)) in
  check "monotone"
    (List.for_all2 (fun a b -> needed a <= needed b) (List.rev (List.tl (List.rev rs))) (List.tl rs));
  (* the exact boundary: the smallest odd d whose failure is within the budget, and d − 2 is not *)
  (match Distance_budget.pick paper ~runtime_ns:(runtime_ns * 100) ~qubits ~at:13 with
  | Some p ->
      check "within" (Q.leq p.fails_needed paper.budget);
      check "d - 2 is not"
        (Q.gt
           (Distance_budget.fails paper ~runtime_ns:(runtime_ns * 100) ~qubits ~at:13 (p.needed - 2))
           paper.budget)
  | None -> ());
  check "above threshold refused"
    (try
       ignore (Distance_budget.pick { paper with p = Q.of_string "1/50" } ~runtime_ns ~qubits ~at:13);
       false
     with Invalid_argument _ -> true);
  (* the machine at d = 17 from d₀ = 13 *)
  let m =
    "machine { qubits: 8720000 total, decoders: 25481 total, factories: 18 total, route_latency_ns: 400 ns, \
     decoder_latency_ns: 10000 ns, magic_state_latency_ns: 72800 ns, pauli_frame_update_ns: 40 ns }\n\
     spec factory:\n\
    \  resource { output_qubits: 169 total, workspace_qubits: 5760 total, latency: 72800 ns, output_period: \
     72800 ns, delivery: 400 ns }\n\
     spec factory_y:\n\
    \  resource { output_qubits: 169 total, workspace_qubits: 100 total, latency: 5000 ns }\n\
     spec inputs.maintenance@X:\n\
    \  resource { logical_ancilla: 1 total, latency: 7 ns }"
  in
  let s = Distance_budget.scale_machine ~cultivated:[ "factory_y" ] ~d0:13 ~d:17 m in
  let has sub =
    let n = String.length s and k = String.length sub in
    let rec f i = i + k <= n && (String.sub s i k = sub || f (i + 1)) in
    f 0
  in
  check "decode cube" (has "decoder_latency_ns: 22363 ns");
  (* ⌈10000·17³/13³⌉ *)
  check "magic linear" (has "magic_state_latency_ns: 95200 ns");
  check "factory latency" (has "latency: 95200 ns, output_period: 95200 ns");
  check "factory output patch" (has "output_qubits: 289 total, workspace_qubits: 5760");
  check "route and frames kept"
    (has "route_latency_ns: 400 ns" && has "pauli_frame_update_ns: 40 ns" && has "delivery: 400 ns");
  check "board kept" (has "qubits: 8720000 total, decoders: 25481 total, factories: 18 total");
  check "cultivated kept" (has "output_qubits: 169 total, workspace_qubits: 100 total, latency: 5000 ns");
  check "non-factory kept" (has "logical_ancilla: 1 total, latency: 7 ns");
  check "identity at d0" (Distance_budget.scale_machine ~d0:13 ~d:13 m = m);
  (* the VM verdict's figures *)
  let v =
    "{\"status\": \"RESOURCE_VALIDATED\", \"runtime_upper_bound_ns\": 8410220, \"peak_qubits_upper_bound\": \
     112665}"
  in
  check "json runtime" (Distance_budget.json_int "runtime_upper_bound_ns" v = Some 8410220);
  check "json qubits" (Distance_budget.json_int "peak_qubits_upper_bound" v = Some 112665);
  check "validated"
    (Distance_budget.validated v && not (Distance_budget.validated "{\"status\": \"REFUSED\"}"));
  check "model file"
    (Distance_budget.model_of_text "a=3/100 p=1/10000\np_th=1/100 budget=1/9 round_ns=400 tile_per_d2=2"
    = paper);
  Printf.printf "distance_budget: %d checks pass\n" !checks
