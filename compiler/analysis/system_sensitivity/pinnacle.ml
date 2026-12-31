(* Conditional equation replay of arXiv:2602.11457v2, Tables I, II, IV and
   Section VI.2. This is not a compiled schedule, QEC proof, or VM verdict.
   The paper's approximations and missing optimizer witnesses remain explicit.
   No compiler syntax, evaluator rule, or existing paper contract is changed. *)

type code = {
  n : int;
  k : int;
  distance : int;
  lift : int;
  a : int list;
  b : int list;
  gadget : int;
  bridge : int;
}

let codes =
  [
    { n = 30; k = 8; distance = 4; lift = 15; a = [ 0; 6; 13 ]; b = [ 0; 1; 4 ]; gadget = 13; bridge = 7 };
    { n = 62; k = 10; distance = 6; lift = 31; a = [ 0; 6; 15 ]; b = [ 0; 5; 7 ]; gadget = 19; bridge = 11 };
    {
      n = 126;
      k = 12;
      distance = 10;
      lift = 63;
      a = [ 0; 4; 37 ];
      b = [ 0; 29; 49 ];
      gadget = 31;
      bridge = 19;
    };
    {
      n = 254;
      k = 14;
      distance = 16;
      lift = 127;
      a = [ 0; 32; 100 ];
      b = [ 0; 28; 49 ];
      gadget = 57;
      bridge = 31;
    };
    {
      n = 510;
      k = 16;
      distance = 24;
      lift = 255;
      a = [ 0; 39; 55 ];
      b = [ 0; 70; 127 ];
      gadget = 99;
      bridge = 51;
    };
  ]

let fail s = invalid_arg ("Pinnacle: " ^ s)

let ceil_div a b =
  if a < 0 || b <= 0 then fail "invalid ceiling division";
  (a / b) + if a mod b = 0 then 0 else 1

let bit_length a =
  if a <= 0 then fail "nonpositive bit length argument";
  let rec loop x n = if x = 0 then n else loop (x lsr 1) (n + 1) in
  loop a 0

let ceil_log2 a =
  if a <= 0 then fail "nonpositive log argument";
  if a = 1 then 0 else bit_length (a - 1)

let pow2 n =
  if n < 0 || n > 60 then fail "power outside audited integer domain";
  1 lsl n

let code distance = List.find (fun c -> c.distance = distance) codes
let code_block c = 2 * c.n
let processing_block c = code_block c + (4 * c.gadget) + (4 * c.bridge)

type architecture = {
  processing : code;
  engine : code;
  physical_error : float;
  ancilla_distance : int;
  cultivation_qubits : int;
  rejection : float;
  magic_error : float;
}

let high_error =
  {
    processing = code 24;
    engine = code 24;
    physical_error = 1e-3;
    ancilla_distance = 9;
    cultivation_qubits = 750;
    rejection = 0.10;
    magic_error = 1e-11;
  }

let low_error =
  {
    processing = code 16;
    engine = code 10;
    physical_error = 1e-4;
    ancilla_distance = 5;
    cultivation_qubits = 375;
    rejection = 0.02;
    magic_error = 1e-11;
  }

let probability name x = if (not (Float.is_finite x)) || x < 0. || x >= 1. then fail (name ^ " outside [0,1)")

let validate_arch a =
  probability "physical error" a.physical_error;
  probability "rejection" a.rejection;
  probability "magic error" a.magic_error;
  if a.processing <> high_error.processing && a.processing <> low_error.processing then
    fail "RSA processing code outside paper's two instantiations";
  if a.ancilla_distance <= 0 || a.cultivation_qubits < 0 then fail "invalid engine"

let magic_engine a =
  let da = a.ancilla_distance in
  code_block a.engine + (10 * a.engine.gadget) + (30 * ((da * da) + da - 1)) + a.cultivation_qubits

(* Eq. for t_me, in code cycles, at the paper's t_r=10*t_c. *)
let magic_period ~postselection_rounds a =
  if postselection_rounds < 1 then fail "nonpositive postselection rounds";
  let da = a.ancilla_distance and r = postselection_rounds in
  max ((2 * da) + (4 * r)) (max (10 + (4 * r)) (da + 10 + (3 * r)))

let logical_error a =
  6.2 /. float a.processing.k
  *. ((a.physical_error /. 0.0158) ** ((float a.processing.distance /. 2.) +. 0.47))

type algorithm = { bits : int; s : int; f : int; ell : int; w3 : int; w4 : int }
type prime_policy = Continuous_ceiling | Window_ceiling

let policy_name = function
  | Continuous_ceiling -> "ceil(n*m/(ell*w1))"
  | Window_ceiling -> "ceil(n*ceil(m/w1)/ell)"

let validate_algorithm p =
  if
    p.bits <> 2048 || p.s < 1 || p.s > 16 || p.f < 24 || p.f > 59 || p.ell < 18 || p.ell > 25 || p.w3 < 2
    || p.w3 > 6 || p.w4 < 2 || p.w4 > 6
  then fail "outside the published RSA-2048 parameter ranges"

(* Gidney's x/y exponent-register ceiling convention. Pinnacle cites it but
   does not state integer rounding for m or its approximate prime count. *)
let input_width p = ceil_div (p.bits * (p.s + 1)) (2 * p.s) + ceil_div p.bits (2 * p.s)

let work_width p =
  let len = bit_length (input_width p) in
  p.f + (2 * p.ell) + len + (2 * max p.f (p.ell + len)) + 1

let prime_count policy p w1 =
  let m = input_width p in
  match policy with
  | Continuous_ceiling -> ceil_div (p.bits * m) (p.ell * w1)
  | Window_ceiling -> ceil_div (p.bits * ceil_div m w1) p.ell

(* This is only the paper's prime-number-theorem feasibility approximation,
   not an actual prime list or a proof of residue-system capacity. *)
let prime_capacity p = float (pow2 (p.ell - 1)) /. (float p.ell *. log 2.)

type subroutine = { label : string; t_states : int; logical_cycles : int }

let subroutines p w1 =
  let len = bit_length (input_width p) and c1 = ceil_div (input_width p) w1 in
  let c3 = ceil_div p.ell p.w3 and c4 = ceil_div p.ell p.w4 in
  let row label t_states logical_cycles = { label; t_states; logical_cycles } in
  let lookup w = pow2 w - w - 1 in
  let phase w = pow2 (ceil_div w 2) + pow2 (w / 2) - w - 2 in
  [
    row "lookup_loop1" (4 * c1 * lookup w1) (c1 * ((6 * lookup w1) + (2 * w1)));
    row "addition_loop1" (4 * c1 * (p.ell + len - 1)) (6 * c1 * (p.ell + len - 1));
    row "addition_loop2" (8 * len * ((2 * p.ell) + len - 1)) (12 * len * ((2 * p.ell) + len - 1));
    row "lookup_loop3"
      (4 * ((4 * c3 * c3) - (8 * c3) + 1) * lookup (2 * p.w3))
      (6 * ((4 * c3 * c3) - (8 * c3) + 1) * lookup (2 * p.w3));
    row "addition_loop3"
      (28 * ((c3 * c3) - (2 * c3)) * (p.ell - 1))
      (42 * (p.ell - 1) * ((c3 * c3) - (2 * c3)));
    row "lookup_loop4" (6 * c4 * lookup p.w4) (9 * c4 * lookup p.w4);
    row "addition_loop4" (10 * (p.f - 1) * c4) (15 * (p.f - 1) * c4);
    row "phaseup_loop4" (4 * c4 * phase p.w4) (6 * c4 * phase p.w4);
    row "phaseup_loop3_2" (6 * ((c3 * c3) - (2 * c3)) * phase p.w3) (9 * ((c3 * c3) - (2 * c3)) * phase p.w3);
    row "phaseup_loop3_1" (4 * (pow2 (p.w3 + 1) - (2 * p.w3) - 2)) (6 * (pow2 (p.w3 + 1) - (2 * p.w3) - 2));
  ]

let reduction_cycles p rho =
  if rho <= 0 then fail "nonpositive rho";
  if rho = 1 then 0
  else (27 * p.f * ceil_log2 rho) - (4 * p.f) + (9 * ceil_div p.ell p.w4 * (pow2 p.w4 - p.w4 - 1))

type result = {
  m : int;
  kappa : int;
  w1 : int;
  primes : int;
  batches : int;
  memories : int;
  logical_qubits : int;
  physical_qubits : int;
  sigma_cycles : int;
  lambda_cycles : int;
  final_uncompute : int;
  ideal_cycles : int;
  adjusted_cycles : float;
  t_upper : float;
  p_logical : float;
  log_no_error : float;
  deviation_keep : float;
  expected_shots : float;
  expected_days : float;
}

let evaluate ~policy ~cycle_us ~rho a p =
  validate_arch a;
  validate_algorithm p;
  Service_model.positive "code cycle (us)" cycle_us;
  let w1 = a.processing.k / 2 in
  let m = input_width p and kappa = work_width p in
  let primes = prime_count policy p w1 in
  if rho < 1 || rho > primes then fail "rho outside [1, prime_count]";
  if p.ell < w1 || float primes > prime_capacity p then fail "prime capacity approximation fails";
  let batches = ceil_div primes rho and memories = ceil_div rho (ceil_div m w1) in
  let logical_qubits = (memories * m) + (rho * kappa) in
  let physical_qubits =
    rho
    * ((processing_block a.processing * ceil_div kappa a.processing.k)
      + magic_engine a + a.processing.gadget + a.processing.bridge)
    + (code_block a.processing * memories * ceil_div m a.processing.k)
  in
  let sigma_cycles = List.fold_left (fun s r -> s + r.logical_cycles) 0 (subroutines p w1) in
  let lambda_cycles = reduction_cycles p rho in
  let final_uncompute = ceil_div m w1 * ((6 * (pow2 w1 - w1 + p.ell + bit_length m - 2)) + (2 * w1)) in
  let ideal_cycles = (batches * (sigma_cycles + lambda_cycles)) + final_uncompute in
  let adjusted_cycles = ((2. /. (3. *. (1. -. a.rejection))) +. (1. /. 3.)) *. float ideal_cycles in
  let t_upper = 2. /. 3. *. float ((primes * (sigma_cycles + lambda_cycles)) + final_uncompute) in
  let p_logical = logical_error a in
  (* log1p is necessary: 1-p rounds to 1 at the low-error point. *)
  let log_no_error =
    (float logical_qubits *. adjusted_cycles *. log1p (-.p_logical)) +. (t_upper *. log1p (-.a.magic_error))
  in
  (* Explicit interpretation: the printed N_RSA in Eq. (shots) is taken as
     bit length n=2048, not the 2048-bit modulus. Literal modulus gives a
     negative bound. No semantic success theorem is asserted here. *)
  let deviation_keep =
    1. -. (2. *. float p.bits *. sqrt (float (p.s + 2) /. (float (pow2 (p.f + 1)) *. float p.s *. float w1)))
  in
  if deviation_keep <= 0. then fail "nonpositive deviation success factor";
  let expected_shots = float (p.s + 1) /. (0.99 *. deviation_keep) *. exp (-.log_no_error) in
  let expected_days =
    expected_shots *. adjusted_cycles *. float (a.processing.distance + 2) *. cycle_us /. 86400e6
  in
  {
    m;
    kappa;
    w1;
    primes;
    batches;
    memories;
    logical_qubits;
    physical_qubits;
    sigma_cycles;
    lambda_cycles;
    final_uncompute;
    ideal_cycles;
    adjusted_cycles;
    t_upper;
    p_logical;
    log_no_error;
    deviation_keep;
    expected_shots;
    expected_days;
  }

(* Serial-only parameter search. It is not the paper's full rho optimization.
   This establishes a conditional witness, never the published argmin. *)
let best_serial ~policy ~cycle_us ~deadline_days a =
  Service_model.positive "deadline days" deadline_days;
  let best = ref None in
  for s = 1 to 16 do
    for f = 24 to 59 do
      for ell = 18 to 25 do
        for w3 = 2 to 6 do
          for w4 = 2 to 6 do
            let p = { bits = 2048; s; f; ell; w3; w4 } in
            let result = try Some (evaluate ~policy ~cycle_us ~rho:1 a p) with Invalid_argument _ -> None in
            match result with
            | Some r when Float.is_finite r.expected_days && r.expected_days <= deadline_days ->
                let better =
                  match !best with
                  | None -> true
                  | Some (_, old) ->
                      r.physical_qubits < old.physical_qubits
                      || (r.physical_qubits = old.physical_qubits && r.expected_days < old.expected_days)
                in
                if better then best := Some (p, r)
            | _ -> ()
          done
        done
      done
    done
  done;
  !best

(* Two printed lines of Eq. (engine-condition), retained separately. *)
let engine_error_variants ~rotation_error ~physical_error ~rounds =
  probability "rotation error" rotation_error;
  probability "physical error" physical_error;
  if rounds < 1 then fail "nonpositive postselection rounds";
  let pm = physical_error ** float rounds in
  ( (35. *. (rotation_error ** 3.)) +. (6. *. rotation_error *. pm *. pm),
    (35. *. (rotation_error ** 3.)) +. (6. *. rotation_error *. pm) )
