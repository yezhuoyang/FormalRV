open Pinnacle

let require name condition = if not condition then failwith name

let rejects name f =
  let rejected =
    try
      ignore (f ());
      false
    with Invalid_argument _ -> true
  in
  require name rejected

let p = { bits = 2048; s = 8; f = 33; ell = 21; w3 = 3; w4 = 5 }
let run ?(a = high_error) ?(p = p) ?(policy = Continuous_ceiling) rho = evaluate ~policy ~cycle_us:1. ~rho a p

let () =
  (* Published Table I checks, independent of the RSA equation composition. *)
  require "five distinct GB blocks" (List.map processing_block codes = [ 140; 244; 452; 860; 1620 ]);
  require "memory data plus syndrome qubits" (code_block (code 24) = 1020);
  require "engine uses its own distance at low p" (magic_engine low_error = 1807);
  require "RSA high-p engine" (magic_engine high_error = 5430);
  require "high-p engine fits logical cycle" (magic_period ~postselection_rounds:2 high_error = 26);
  require "low-p engine fits logical cycle" (magic_period ~postselection_rounds:1 low_error = 18);
  require "ports" ((code 16).gadget + (code 16).bridge = 88);
  let r = run 1 in
  require "fixed-tuple arithmetic width" (r.m = 1280 && r.kappa = 153);
  require "fixed-tuple prime rounding" (r.primes = 15604);
  require "sum of ten independently transcribed subroutine rows" (r.sigma_cycles = 358009);
  require "rho1 has no reduction/uncompute of ancillary streams" (r.lambda_cycles = 0);
  require "processing rounding, engine, input memory and port" (r.physical_qubits = 103380);
  require "memory sharing boundary" ((run 160).memories = 1 && (run 161).memories = 2);
  require "non-power-of-two tree depth" ((run 3).lambda_cycles = (run 4).lambda_cycles);
  require "partial last batch" ((run 3).batches = 5202);
  require "clock scaling"
    (abs_float
       ((evaluate ~policy:Continuous_ceiling ~cycle_us:10. ~rho:1 high_error p).expected_days
        /. r.expected_days
       -. 10.)
    < 1e-12);
  (* Do not silently equate the two plausible integer prime conventions. *)
  let odd = { p with s = 7 } in
  require "prime-count ambiguity remains observable"
    ((run ~p:odd ~policy:Continuous_ceiling 1).primes < (run ~p:odd ~policy:Window_ceiling 1).primes);
  let low = run ~a:low_error 1 in
  require "low-p exposure is not rounded to zero" (low.p_logical > 0. && low.log_no_error < 0.);
  let first, second = engine_error_variants ~rotation_error:0.000053 ~physical_error:1e-4 ~rounds:1 in
  require "printed engine lines disagree substantially" (second > 1000. *. first);
  rejects "rho0" (fun () -> run 0);
  rejects "too many streams" (fun () -> run 20000);
  rejects "prime shortage" (fun () -> run ~p:{ p with ell = 18 } 1);
  rejects "unsupported RSA size" (fun () -> run ~p:{ p with bits = 1024 } 1);
  rejects "negative error rate" (fun () -> run ~a:{ high_error with magic_error = -1e-11 } 1);
  rejects "reject-all factory" (fun () -> run ~a:{ high_error with rejection = 1. } 1);
  rejects "unapproved code substitution" (fun () -> run ~a:{ high_error with processing = code 10 } 1);
  Printf.printf
    "Pinnacle: geometry, ten subroutine rows, batching, rounding, rates and rejection tests passed\n"
