open Pinnacle

let num n = `Int n
let real x = if Float.is_finite x then `Float x else `Null

let params p =
  `Assoc
    [
      ("bits", num p.bits);
      ("s", num p.s);
      ("f", num p.f);
      ("ell", num p.ell);
      ("w3", num p.w3);
      ("w4", num p.w4);
    ]

let result r =
  `Assoc
    [
      ("input_logicals", num r.m);
      ("working_logicals_per_stream", num r.kappa);
      ("w1", num r.w1);
      ("prime_count", num r.primes);
      ("batches", num r.batches);
      ("input_memories", num r.memories);
      ("logical_qubits", num r.logical_qubits);
      ("physical_qubits", num r.physical_qubits);
      ("Sigma", num r.sigma_cycles);
      ("Lambda", num r.lambda_cycles);
      ("final_uncompute_cycles", num r.final_uncompute);
      ("ideal_logical_cycles", num r.ideal_cycles);
      ("adjusted_logical_cycles", real r.adjusted_cycles);
      ("T_count_upper_bound", real r.t_upper);
      ("logical_error_per_qubit_cycle", real r.p_logical);
      ("log_no_logical_or_magic_error", real r.log_no_error);
      ("deviation_keep", real r.deviation_keep);
      ("expected_shots", real r.expected_shots);
      ("expected_days", real r.expected_days);
    ]

let architecture a =
  `Assoc
    [
      ("physical_error", real a.physical_error);
      ("processing_code", `List (List.map num [ a.processing.n; a.processing.k; a.processing.distance ]));
      ("engine_code", `List (List.map num [ a.engine.n; a.engine.k; a.engine.distance ]));
      ("engine_qubits", num (magic_engine a));
      ("rejection_probability", real a.rejection);
      ("magic_error", real a.magic_error);
    ]

let fixed a =
  let p = { bits = 2048; s = 8; f = 33; ell = 21; w3 = 3; w4 = 5 } in
  `Assoc
    [
      ("architecture", architecture a);
      ("parameters", params p);
      ( "selection",
        `String
          "Gidney Table-5 algorithm parameters, except w1=k/2 as required by Pinnacle; not a Pinnacle \
           optimizer witness" );
      ( "runs",
        `List
          (List.concat_map
             (fun policy ->
               List.map
                 (fun rho ->
                   `Assoc
                     [
                       ("prime_rounding", `String (policy_name policy));
                       ("rho", num rho);
                       ("cycle_us", real 1.);
                       ("result", result (evaluate ~policy ~cycle_us:1. ~rho a p));
                     ])
                 [ 1; 2; 8; 81 ])
             [ Continuous_ceiling; Window_ceiling ]) );
    ]

let serial a policy =
  let witness = best_serial ~policy ~cycle_us:1. ~deadline_days:30. a in
  `Assoc
    [
      ("architecture", architecture a);
      ("prime_rounding", `String (policy_name policy));
      ("rho", num 1);
      ("cycle_us", real 1.);
      ("deadline_days", real 30.);
      ("search", `String "only rho=1; published ranges for s,f,ell,w3,w4; no actual prime list");
      ( "witness",
        match witness with
        | None -> `Null
        | Some (p, r) -> `Assoc [ ("parameters", params p); ("result", result r) ] );
    ]

let () =
  if Array.length Sys.argv <> 2 then (
    prerr_endline "usage: export_pinnacle OUTPUT.json";
    exit 2);
  let engine_first, engine_second =
    engine_error_variants ~rotation_error:0.000053 ~physical_error:1e-4 ~rounds:1
  in
  let evidence =
    `Assoc
      [
        ("source", `String "https://arxiv.org/html/2602.11457v2");
        ("evidence_kind", `String "conditional author-equation replay; not compiled program or VM admission");
        ( "assumptions",
          `List
            (List.map
               (fun x -> `String x)
               [
                 "N_RSA in the shot equation interpreted as bit length 2048, not the integer modulus";
                 "m uses Gidney's separate x/y register ceilings; both plausible prime-count roundings \
                  reported";
                 "prime availability uses the paper's asymptotic formula, not actual residue primes";
                 "N uses kappa for the working width; published p_L fit, independent-error product and \
                  p_T=1e-11 retained";
                 "tau upper bound substituted into failure probability; expected time remains conditional on \
                  this model";
                 "factory rejection rate taken from the stated 10%/2%, not the ambiguous cultivation footnote";
                 "no physical syndrome/gadget schedule, decoder throughput, routing, or magic-state fidelity \
                  proof";
               ]) );
        ("fixed_parameter_runs", `List (List.map fixed [ high_error; low_error ]));
        ( "serial_month_searches",
          `List
            (List.concat_map
               (fun a -> List.map (serial a) [ Continuous_ceiling; Window_ceiling ])
               [ high_error; low_error ]) );
        ( "engine_equation_diagnostic",
          `Assoc
            [
              ("rotation_error", real 0.000053);
              ("p", real 1e-4);
              ("r", num 1);
              ("first_line_35prot3_plus_6prot_pm_squared", real engine_first);
              ("second_printed_line_35prot3_plus_6prot_pm", real engine_second);
              ( "status",
                `String
                  "internal substitution discrepancy; neither expression independently certifies factory \
                   fidelity" );
            ] );
      ]
  in
  Yojson.Safe.to_file Sys.argv.(1) evidence;
  Printf.printf "Wrote conditional Pinnacle replay to %s\n" Sys.argv.(1)
