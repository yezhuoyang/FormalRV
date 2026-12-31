(* Replay of the closed-form parts of Zhou et al. 2025 (arXiv:2505.15907v1) for RSA-2048.

   Every input is a value the paper states (Table I, Table II, Secs. 3.4, 3.6, 4.2) or a choice it
   leaves open (the Ekera-Hastad exponent length, the coset padding). Three counting conventions for
   the same arithmetic are evaluated side by side: the source's Toffoli defines
   (GE2021.shared.prog, reused unchanged by Zhou2025.prog; the Lean module
   FormalRV/Audit/Zhou2025/Resource/Logical/ToffoliCount.lean proves this count from the parse),
   the Toffoli formula of Gidney and Ekera's estimator `estimate_costs.py` (which the paper used for
   its baselines, Sec. 4.2), and their printed formulas (FormalRV/Arithmetic/Windowed/
   WindowedCostModel.lean, parametric form). No atoms, decoders or schedules are simulated. *)

type params = { n : int; w_exp : int; w_mul : int; r_sep : int; r_pad : int; n_e : int }

(** Table II with the Ekera-Hastad exponent length 3029 (s = 1, Delta = 20, as GE2021). *)
let table_two = { n = 2048; w_exp = 3; w_mul = 4; r_sep = 96; r_pad = 43; n_e = 3029 }

let ceil_div x y = (x + y - 1) / y
let pow2 k = 1 lsl k

type source_counts = {
  pieces : int;
  piece_len : int;
  num_mults : int;
  num_win_mul : int;
  lookup_additions : int;
  per_lookup_addition : int;
  fold_pair : int;
  multiplications : int;
  preparation : int;
  total : int;
}

(** The Toffoli defines of GE2021.shared.prog: toffLookupAdd, toffFoldPair, toffLaChain and toffPrepRunways,
    with the coset padding equal to r_pad. *)
let source p =
  let pieces = ceil_div p.n p.r_sep and piece_len = p.r_sep + p.r_pad in
  let vw_width = ((pieces - 1) * (p.r_sep + 1)) + piece_len in
  let num_mults = ceil_div p.n_e p.w_exp and num_win_mul = ceil_div vw_width p.w_mul in
  let w = p.w_exp + p.w_mul in
  let toff_pp k = pow2 k - k - 1 in
  let per = pow2 w - 1 + (pieces * 2 * piece_len) + toff_pp (w / 2) + toff_pp (w - (w / 2)) in
  let fold_pair = 2 * (pieces - 1) * 2 * (piece_len - p.r_sep + 1) in
  let multiplications = 2 * num_mults * ((num_win_mul * per) + fold_pair) in
  let b = p.n + p.r_pad in
  let coset = (p.r_pad * 2 * b) + (b * 2 * b) + (2 * b) in
  let insert =
    List.fold_left ( + ) 0 (List.init (pieces - 1) (fun q -> 2 * (((pieces - q - 1) * p.r_sep) + p.r_pad)))
  in
  let preparation = 2 * (coset + insert) in
  {
    pieces;
    piece_len;
    num_mults;
    num_win_mul;
    lookup_additions = 2 * num_mults * num_win_mul;
    per_lookup_addition = per;
    fold_pair;
    multiplications;
    preparation;
    total = multiplications + preparation;
  }

type estimator_counts = { inner_loop_count : int; adder_depth : int; estimator_toffoli : float }

(** `compute_deviation_properties` and the Toffoli line of `estimate_algorithm_cost` in estimate_costs.py
    (1905.09749 ancillary file). *)
let estimator p =
  let mul_in_bits = p.n + p.r_pad + 2 in
  let inner = ceil_div (p.n_e * 2 * mul_in_bits) (p.w_exp * p.w_mul) in
  let pieces = ceil_div p.n p.r_sep and adder_depth = (2 * (p.r_sep + p.r_pad)) - 1 in
  let lookup = float_of_int (pow2 (p.w_exp + p.w_mul) - 1) in
  {
    inner_loop_count = inner;
    adder_depth;
    estimator_toffoli =
      (float_of_int (adder_depth * pieces) +. lookup +. (2. *. sqrt lookup)) *. float_of_int inner;
  }

(** Gidney and Ekera's printed accounting with free parameters: LookupAdditionCount and the per-lookup Toffoli
    cost, as in WindowedCostModel.toffoliCountAt. *)
let printed p =
  let n = float_of_int p.n and ne = float_of_int p.n_e in
  let sep = float_of_int p.r_sep in
  let additions = 2. *. n *. ne /. float_of_int (p.w_exp * p.w_mul) *. (sep +. 1.) /. sep in
  let per = (2. *. n) +. (n *. float_of_int p.r_pad /. sep) +. float_of_int (pow2 (p.w_exp + p.w_mul)) in
  (additions, per, additions *. per)

(* Stated values (arXiv:2505.15907v1). *)
let stated_ccz = 3e9 (* Sec. 3.6 *)
let ccz_budget = 0.05 (* Sec. 3.6 *)
let ccz_target = 1.6e-11 (* Sec. 3.6 *)
let stated_lookup_additions = 1.07e6 (* Sec. 4.2 *)

let t_lookup = 0.17
and t_add = 0.28 (* Sec. 4.2, seconds *)

let reaction = 1e-3 (* Sec. 4.2 *)
let p_out_coefficient = 28. (* Eq. (8) *)

type budget = {
  count : float;
  failure_at_target : float;
  target_for_budget : float;
  t_input_for_budget : float;
}

let budget count =
  let target = ccz_budget /. count in
  {
    count;
    failure_at_target = count *. ccz_target;
    target_for_budget = target;
    t_input_for_budget = sqrt (target /. p_out_coefficient);
  }

(** Eq. (1): a move over distance L at constant acceleration takes 2 sqrt(L/a). Table I: 55 um in 200 us gives
    a = 4 * 55e-6 / (200e-6)^2. *)
let acceleration = 4. *. 55e-6 /. (200e-6 *. 200e-6)

let move_time l = 2. *. sqrt (l /. acceleration)
let site_spacing = 12e-6 (* Table I *)

(* Sec. 3.4: C = 0.1, p_th = 1%, Lambda = 10, alpha = 1/6. *)
let c_prefactor = 0.1
and lambda = 10.
and p_th = 0.01

(** Eq. (5). *)
let effective_threshold alpha x = p_th /. ((alpha *. x) +. 1.)

(** Eq. (4) at distance d. *)
let p_l_cnot alpha d x =
  2. *. c_prefactor /. x *. ((((alpha *. x) +. 1.) /. lambda) ** (float_of_int (d + 1) /. 2.))

(** Eq. (6) over x (CNOTs per SE round) at p_targ = 1e-12. [printed] uses the printed denominator log^2((alpha
    x + 1) Lambda); otherwise log^2(Lambda / (alpha x + 1)), which follows from Eq. (4). Returns the
    minimising x on a log grid and whether it sits at the grid's edge. *)
let eq6_optimum ~printed alpha =
  let grid = List.init 601 (fun k -> 10. ** (float_of_int (k - 300) /. 200.)) in
  let value x =
    let denom =
      if printed then log (((alpha *. x) +. 1.) *. lambda) else log (lambda /. ((alpha *. x) +. 1.))
    in
    if denom <= 0. then infinity
    else (log (x *. 1e-12 /. (2. *. c_prefactor)) ** 2.) /. (denom ** 2.) *. ((4. /. x) +. 1.)
  in
  let best =
    List.fold_left
      (fun (bv, bx) x ->
        let v = value x in
        if v < bv then (v, x) else (bv, bx))
      (infinity, nan) grid
  in
  let x = snd best in
  (x, x = List.hd grid || x = List.nth grid 600)
