(* Replay of the closed-form resource estimate of Pappalardo et al., "Shor's algorithm compiled on
   cat qubits: 22 593 qubits for RSA-2048 in 3.14 days" (arXiv:2610.37839v1), for RSA-2048 on the
   repetition-cat and the LDPC-cat architectures.

   Every input is a value the paper states: the algorithmic parameters (Table
   `tab:algo_parameter_value`), the calls and sizes of the operations (Table
   `tab:operation_count_recap`), the duration and footprint of an operation (Secs.
   `ssec:factories`, `sec:adder`, `ssec:lookup_and_phaseup`), the two chip layouts (Eqs.
   `eq:ntotal`, `eq:ntotal-ldpc`), the factories (Table `tab:adder_reference_factories`) and the
   logical error fits (Eqs. `eq:plogical`, `eq:plogical-ldpc`). Labels are those of the arXiv
   source. Counts, qubits and cycles are exact integers; probabilities are floats. No circuit, code,
   decoder or schedule is simulated: this is the authors' arithmetic evaluated again, and
   `alicebob_cases.ml` pins it against the published figures. *)

type instance = {
  n : int;
  s : int;
  n_e : int;
  primes : int;
  ell : int;
  kappa : int;
  w1 : int;
  w3 : int;
  w4 : int;
}

(** Table `tab:algo_parameter_value`. *)
let rsa_2048 = { n = 2048; s = 8; n_e = 1280; primes = 22658; ell = 20; kappa = 33; w1 = 6; w3 = 3; w4 = 5 }

let ceil_div x y = (x + y - 1) / y
let pow2 k = 1 lsl k

let ceil_log2 x =
  let rec go k = if pow2 k >= x then k else go (k + 1) in
  go 0

(** An operation of Table `tab:operation_count_recap`. A comparison of size m is an adder of size m + 1 (Sec.
    `sssec:global_layout_routing`, Duration). *)
type op = Adder of int | Lookup of int * int | Phaseup of int

type slice = {
  subroutine : string;
  operation : string;
  calls : int;
  op : op;
  halved : bool; (* part of a phase correction applied half of the time *)
  storage : int; (* logical qubits outside the operation, Table `tab:rep-code-columns` *)
  storage_symbolic : int; (* the same from Table `tab:logical_qubit_count` *)
}

let halves w = (ceil_div w 2, w / 2)

(** Toffoli gates of one call: n - 1 per n-bit adder, 2^w - w - 1 per lookup, 2^h + 2^l - w - 2 per phaseup
    (Sec. `sec:C7-budget`). *)
let toffoli = function
  | Adder m -> m - 1
  | Lookup (w, _) -> pow2 w - w - 1
  | Phaseup w ->
      let h, l = halves w in
      pow2 h + pow2 l - w - 2

(** |i> states of one call, catalyst seeds included (Sec. `sec:C7-budget`, Eq. `eq:phaseup_istates`); the
    phaseup's count is its average. *)
let i_states ~adder_buffers ~lookup_buffers = function
  | Adder m -> (4 * (m - 1)) + adder_buffers
  | Lookup (w, _) -> (2 * (pow2 w - w - 1)) + lookup_buffers
  | Phaseup w ->
      let h, l = halves w in
      (3 * (pow2 h + pow2 l - w - 2)) + (2 * (pow2 l - 1)) + lookup_buffers

(** Cycles of one call (Eqs. `eq:Tadder`, `eq:T-lookup-general`, `eq:phaseup_cost`). The lookup is the general
    form, which is Eq. `eq:Tlookup` when the cadence is at most two surgeries. *)
let duration ~t_surg ~t_cad = function
  | Adder m -> 2 * m * t_cad
  | Lookup (w, _) -> ((pow2 (w - 1) - w) * t_cad) + t_surg + ((pow2 (w - 1) - 1) * max (2 * t_surg) t_cad)
  | Phaseup w ->
      let h, l = halves w in
      ((pow2 h + pow2 l - w - 2) * t_cad) + ((pow2 l - 1) * t_surg)

(** The rows of Tables `tab:physical_cycle_breakdown` and `tab:rep-code-columns`, in their order. [storage]
    follows the numbers of Table `tab:rep-code-columns`; [storage_symbolic] adds the "subroutine scope" and
    "out of scope" entries of Table `tab:logical_qubit_count`, which count one qubit more for the two lookups
    that precede a subtraction. The lookup and the comparison that correct the phase of an underflow qubit are
    applied when a measurement asks for it; their rows are [halved]: [calls] is half the number of places
    where they stand. *)
let slices i =
  let lg = ceil_log2 i.n_e and c = ceil_div i.ell i.w3 and a4 = ceil_div i.ell i.w4 in
  let w1n = ceil_div i.n_e i.w1 in
  let ce = (i.primes + 1) * w1n and re = i.primes * lg in
  let cr = i.primes * (c - 2) * c and ar = i.primes * a4 in
  if ar mod 2 <> 0 then invalid_arg "Alicebob_model.slices: odd number of accumulation steps";
  let out_ce = i.kappa and out_re = i.n_e + i.kappa in
  let out_cr = i.n_e + lg + i.kappa and out_ar = i.n_e + lg + i.ell in
  let row ?(halved = false) subroutine operation calls op scope ?(symbolic = scope) out =
    { subroutine; operation; calls; op; halved; storage = scope + out; storage_symbolic = symbolic + out }
  in
  let sz = Printf.sprintf in
  let dl = i.ell + lg and w33 = 2 * i.w3 in
  let residue name calls double =
    [
      row name
        (sz "Lookup(%d,%d)" w33 (i.ell + 1))
        (double * calls)
        (Lookup (w33, i.ell + 1))
        ((3 * i.ell) - w33)
        ~symbolic:((3 * i.ell) - w33 + 1)
        out_cr;
      row name (sz "Q-Q Adder^(%d)" (i.ell + 1)) (double * calls) (Adder (i.ell + 1)) (2 * i.ell) out_cr;
      row name (sz "Q-Q Adder(%d)" i.ell) (double * calls) (Adder i.ell) ((2 * i.ell) + 1) out_cr;
    ]
  in
  let reduce name =
    [
      row name (sz "Q-C Adder(%d)" (i.ell + 1)) re (Adder (i.ell + 1)) (lg - 1) out_re;
      row name (sz "Q-Q Adder(%d)" i.ell) re (Adder i.ell) lg out_re;
    ]
  in
  [
    row "ComputeExponent" (sz "Lookup(%d,%d)" i.w1 dl) ce (Lookup (i.w1, dl)) (i.n_e + dl - i.w1) out_ce;
    row "ComputeExponent" (sz "Q-Q Adder(%d)" dl) ce (Adder dl) i.n_e out_ce;
  ]
  @ reduce "ReduceExponent"
  @ [
      row "ComputeResidue"
        (sz "Lookup(%d,%d) (loading)" w33 i.ell)
        i.primes
        (Lookup (w33, i.ell))
        (i.ell - w33) out_cr;
    ]
  @ residue "ComputeResidue" cr 1
  @ [
      row "AccumulateResidue"
        (sz "Lookup(%d,%d)" i.w4 (i.kappa + 1))
        ar
        (Lookup (i.w4, i.kappa + 1))
        (i.ell - i.w4 + i.kappa)
        ~symbolic:(i.ell - i.w4 + i.kappa + 1)
        out_ar;
      row "AccumulateResidue" (sz "Q-Q Adder^(%d)" (i.kappa + 1)) ar (Adder (i.kappa + 1)) i.ell out_ar;
      row "AccumulateResidue" (sz "Q-Q Adder(%d)" i.kappa) ar (Adder i.kappa) (i.ell + 1) out_ar;
      row ~halved:true "AccumulateResidue" (sz "Lookup(%d,%d)" i.w4 i.kappa) (ar / 2)
        (Lookup (i.w4, i.kappa))
        (i.ell - i.w4 + i.kappa)
        out_ar;
      row ~halved:true "AccumulateResidue" (sz "Q-Q Comparison(%d)" i.kappa) (ar / 2)
        (Adder (i.kappa + 1))
        i.ell out_ar;
      row "AccumulateResidue" (sz "Phaseup(%d)" i.w4) ar (Phaseup i.w4) (i.ell - i.w4 + i.kappa) out_ar;
    ]
  @ residue "ComputeResidue^" cr 2
  @ [
      row ~halved:true "ComputeResidue^" (sz "Lookup(%d,%d)" w33 i.ell) cr
        (Lookup (w33, i.ell))
        ((3 * i.ell) - w33)
        out_cr;
      row ~halved:true "ComputeResidue^" (sz "Q-Q Comparison(%d)" i.ell) cr
        (Adder (i.ell + 1))
        (2 * i.ell) out_cr;
      row "ComputeResidue^" (sz "Phaseup(%d)" w33) (2 * cr) (Phaseup w33) ((3 * i.ell) - w33) out_cr;
      row "ComputeResidue^" (sz "Phaseup(%d) (unload)" w33) i.primes (Phaseup w33) i.ell out_cr;
    ]
  @ reduce "ReduceExponent^"
  @ [ row "Last Phaseup" (sz "Phaseup(%d)" i.w1) w1n (Phaseup i.w1) (i.n_e - i.w1) out_ce ]

let sum f l = List.fold_left (fun acc x -> acc + f x) 0 l
let sum_float f l = List.fold_left (fun acc x -> acc +. f x) 0. l
let is_adder s = match s.op with Adder _ -> true | _ -> false
let is_lookup s = match s.op with Lookup _ -> true | _ -> false
let is_phaseup s = match s.op with Phaseup _ -> true | _ -> false

(** Peak number of logical qubits: the 3(kappa+1) slots of the subtraction of AccumulateResidue, the residue,
    and what the subroutine leaves outside (Table `tab:logical_qubit_count`). *)
let logical_qubits i = (3 * (i.kappa + 1)) + i.ell + (i.n_e + ceil_log2 i.n_e + i.ell)

(** Slices without a row in the cycle tables (Eqs. `eq:NCX`, `eq:NMX`, `eq:Nprep`): parity-CNOT gates, Z-basis
    measurements and |+> preparations. *)
type other = { n_pcx : int; n_mz : int; n_prep : int }

let other i =
  let lg = ceil_log2 i.n_e and c = ceil_div i.ell i.w3 and a4 = ceil_div i.ell i.w4 in
  {
    n_pcx = i.primes * ((4 * lg) + (6 * (c - 2) * c) + (2 * a4));
    n_mz =
      ((i.primes + 1) * ceil_div i.n_e i.w1)
      + (i.primes * ((5 * (c - 2) * c) + (c - 2)))
      + (3 * i.primes * a4 / 2);
    n_prep = i.primes * (c - 2);
  }

(* Factories (Table `tab:adder_reference_factories`; the second layout of the |CxCxX> factory is
   that of Sec. `sssec:rsa_smaller`). Lengths are in half columns, so that 10.5 is exact. *)
type factory = { half_columns : int; footprint : int; production : int; error_1e3 : float; error_5e4 : float }

let ccx_third =
  { half_columns = 58; footprint = 1566; production = 21; error_1e3 = 1.48e-11; error_5e4 = 2.02e-13 }

let ccx_second =
  { half_columns = 16; footprint = 560; production = 62; error_1e3 = 1.32e-11; error_5e4 = 1.81e-13 }

let i_factory =
  { half_columns = 21; footprint = 153; production = 7; error_1e3 = 3.1e-12; error_5e4 = 9.43e-13 }

type noise = Pz_1e3 | Pz_5e4

let p_z = function Pz_1e3 -> 1e-3 | Pz_5e4 -> 5e-4
let output_error f = function Pz_1e3 -> f.error_1e3 | Pz_5e4 -> f.error_5e4

let t_react = 10
and t_meas = 1
and t_init = 1

let prep_auto_and = 9
and prep_delayed_cz = 5 (* Sec. `sssec:resource_states` *)

let adder_buffers = 3
and lookup_buffers = 2 (* Sec. `sec:C7-inputs` *)

let h_routing_fac = 10
and h_routing_buf = 4

let base_shots = 9.2 (* Eq. `eq:Rshots` at s = 8, from Gidney 2025 *)

type factories = { n_ccx : int; n_i : int; l_fac : int; n_fac : int }

(** Eq. `eq:factory_counts` and the factory zone (Eq. `eq:adder_factory_footprint`). *)
let factories ~ccx ~t_cad =
  let n_ccx = ceil_div ccx.production t_cad and n_i = 2 * ceil_div i_factory.production t_cad in
  let half = (n_ccx * ccx.half_columns) + (n_i * i_factory.half_columns) in
  if half mod 2 <> 0 then invalid_arg "Alicebob_model.factories: half column";
  { n_ccx; n_i; l_fac = half / 2; n_fac = (n_ccx * ccx.footprint) + (n_i * i_factory.footprint) }

(** One minus (1 - p)^v, without cancellation. *)
let at_least_one p v = -.Float.expm1 (v *. Float.log1p (-.p))

type counts = {
  toffoli_adders : int;
  toffoli_lookups : int;
  toffoli_phaseups : int;
  toffoli_total : int;
  i_adders : int;
  i_lookups : int;
  i_phaseups : int;
  i_total : int;
  i_seeds : int;
}

let counts i =
  let rows = slices i in
  let tof p = sum (fun s -> if p s then s.calls * toffoli s.op else 0) rows in
  let ist p = sum (fun s -> if p s then s.calls * i_states ~adder_buffers ~lookup_buffers s.op else 0) rows in
  let seeds = sum (fun s -> s.calls * if is_adder s then adder_buffers else lookup_buffers) rows in
  let ta = tof is_adder and tl = tof is_lookup and tp = tof is_phaseup in
  let ia = ist is_adder and il = ist is_lookup and ip = ist is_phaseup in
  {
    toffoli_adders = ta;
    toffoli_lookups = tl;
    toffoli_phaseups = tp;
    toffoli_total = ta + tl + tp;
    i_adders = ia;
    i_lookups = il;
    i_phaseups = ip;
    i_total = ia + il + ip;
    i_seeds = seeds;
  }

(** Toffoli gates of one shot when every phase correction of an underflow qubit is applied. *)
let toffoli_every_correction i =
  sum (fun s -> (if s.halved then 2 else 1) * s.calls * toffoli s.op) (slices i)

(** Toffoli gates of `FormalRV/Audit/AliceBob/AliceBob.prog` at an instance, every phase correction taken: the
    resource rows of its gadgets, which are Gidney2025.prog's loops with the paper's exponent reduction on a
    window of ell + 1 qubits. [per_prime] and [tail] are the two terms. Against the paper's rows, the add-back
    of a modular addition and each comparison are one qubit wider: one more Toffoli gate in each of the (c -
    2) c steps of ComputeResidue, two in each of the 2 (c - 2) c steps of its inverse and two in each step of
    AccumulateResidue. *)
type program_count = { per_prime : int; tail : int; total : int; wider : int }

let program_toffoli i =
  let lg = ceil_log2 i.n_e and c = ceil_div i.ell i.w3 and a4 = ceil_div i.ell i.w4 in
  let w1n = ceil_div i.n_e i.w1 and d = i.ell + ceil_log2 i.n_e in
  let lookup w = toffoli (Lookup (w, 0)) and phaseup w = toffoli (Phaseup w) in
  let loop1 = w1n * (lookup i.w1 + d - 1) in
  let reduce = lg * ((2 * i.ell) - 1) in
  let residue = lookup (2 * i.w3) + ((c - 2) * c * (lookup (2 * i.w3) + (2 * i.ell))) in
  let accumulate = a4 * ((2 * lookup i.w4) + (3 * i.kappa) + 1 + phaseup i.w4) in
  let unresidue =
    ((c - 2) * 2 * c * ((2 * lookup (2 * i.w3)) + (3 * i.ell) + 1 + phaseup (2 * i.w3))) + phaseup (2 * i.w3)
  in
  let per_prime = loop1 + (2 * reduce) + residue + accumulate + unresidue in
  let tail = loop1 + (w1n * phaseup i.w1) in
  {
    per_prime;
    tail;
    total = (i.primes * per_prime) + tail;
    wider = ((c - 2) * c) + (2 * (2 * (c - 2) * c)) + (2 * a4);
  }

type failure = { eps_ccx : float; eps_i : float }

let factory_failure i ~ccx noise =
  let c = counts i in
  {
    eps_ccx = at_least_one (output_error ccx noise) (float_of_int c.toffoli_total);
    eps_i = at_least_one (output_error i_factory noise) (float_of_int c.i_total);
  }

(** Eq. `eq:plogical`: repetition code, per logical qubit and per d cycles. *)
let p_logical_rep pz d = 0.12 *. float_of_int d *. ((23. *. pz) ** (0.99 *. float_of_int ((d + 1) / 2)))

type estimate = {
  physical_qubits : int;
  t_surg : int;
  t_cad : int;
  adder_buffers_needed : int;
  fac : factories;
  gamma_global : int;
  t_operations : int;
  t_measurements : int;
  t_moves : int;
  t_other : int;
  t_shot : int;
  t_adders : int;
  t_lookups : int;
  t_phaseups : int;
  volume_rep : float; (* effective logical volume of the repetition codes *)
  volume_ldpc : float; (* of the LDPC layer; 0 on the repetition-cat architecture *)
  p_rep : float;
  p_ldpc : float;
  eps_rep : float;
  eps_ldpc : float;
  eps_logical : float;
  failure : failure;
  eps : float;
  shots : float;
  hours_per_shot : float;
  days : float;
}

let finish ~physical_qubits ~t_surg ~t_cad ~adder_buffers_needed ~fac ~gamma_global ~t_adders ~t_lookups
    ~t_phaseups ~t_measurements ~t_moves ~t_other ~volume_rep ~volume_ldpc ~p_rep ~p_ldpc ~failure =
  let t_operations = t_adders + t_lookups + t_phaseups in
  let t_shot = t_operations + t_measurements + t_moves + t_other in
  let eps_rep = at_least_one p_rep volume_rep and eps_ldpc = at_least_one p_ldpc volume_ldpc in
  let eps_logical = 1. -. ((1. -. eps_rep) *. (1. -. eps_ldpc)) in
  let eps = 1. -. ((1. -. eps_logical) *. (1. -. failure.eps_ccx) *. (1. -. failure.eps_i)) in
  let shots = base_shots /. (1. -. eps) and hours_per_shot = float_of_int t_shot *. 1e-6 /. 3600. in
  {
    physical_qubits;
    t_surg;
    t_cad;
    adder_buffers_needed;
    fac;
    gamma_global;
    t_operations;
    t_measurements;
    t_moves;
    t_other;
    t_shot;
    t_adders;
    t_lookups;
    t_phaseups;
    volume_rep;
    volume_ldpc;
    p_rep;
    p_ldpc;
    eps_rep;
    eps_ldpc;
    eps_logical;
    failure;
    eps;
    shots;
    hours_per_shot;
    days = shots *. hours_per_shot /. 24.;
  }

(** Active repetition-code columns of an operation on the repetition-cat chip (caption of Table
    `tab:rep-code-columns`). *)
let active_columns = function
  | Adder m -> (3 * m) + (9 * adder_buffers)
  | Lookup (w, m) -> (2 * w) + (3 * ceil_div m 2) + (6 * lookup_buffers)
  | Phaseup w ->
      let h, l = halves w in
      pow2 h + pow2 l - 2 + (6 * lookup_buffers)

type rep_layout = { l_comp : int; l_mem : int; l_buf : int; l_tot : int; l_exp1 : int; n_e2 : int }

(** Sec. `sec:C7-global`, Eq. `eq:ltot`. *)
let rep_layout i =
  let l_comp = (3 * (i.kappa + 1)) + 1 and l_mem = (2 * i.ell) + ceil_log2 i.n_e in
  let l_buf = 9 * adder_buffers in
  let l_tot = ceil_div (l_buf + l_comp + l_mem + i.n_e) 2 in
  let l_exp1 = l_tot - (l_buf + l_comp + l_mem) in
  { l_comp; l_mem; l_buf; l_tot; l_exp1; n_e2 = i.n_e - l_exp1 }

(** Repetition-cat architecture at distance d (Sec. `ssec:repetition_cat_architecture`): Eqs. `eq:cadence`,
    `eq:adder_shared_buffer_count`, `eq:Gglobal`, `eq:ntotal`, `eq:Tshot`, `eq:Tother`, `eq:Volphys`,
    `eq:Voleff`. Register moves and the final transform are left out, as in the paper. *)
let repetition ?(ccx = ccx_third) i noise ~d =
  let t_surg = d in
  let t_cad = max t_surg (max ccx.production i_factory.production) in
  let t_buf = (2 * t_surg) + max prep_auto_and prep_delayed_cz + t_react + t_meas in
  let fac = factories ~ccx ~t_cad and y = rep_layout i in
  let work = y.l_buf + y.l_comp + y.l_mem in
  let routing = (2 * 2 * y.l_exp1) + (2 * 4 * work) + (2 * h_routing_fac * fac.l_fac) in
  let gamma_global = routing + (2 * d) in
  let physical_qubits = (2 * d * 2 * y.l_tot) + routing - y.l_tot + fac.n_fac in
  let rows = slices i and o = other i in
  let dur s = s.calls * duration ~t_surg ~t_cad s.op in
  let t_other = (o.n_pcx * t_surg) + (o.n_prep * t_init) + (o.n_mz * t_meas) in
  let columns s = s.storage + active_columns s.op in
  let peak = List.fold_left (fun m s -> max m (columns s)) 0 rows in
  let per_cycle col = float_of_int ((2 * d * col) - y.n_e2 + gamma_global) in
  let physical =
    sum_float (fun s -> per_cycle (columns s) *. float_of_int (dur s)) rows
    +. (per_cycle peak *. float_of_int t_other)
  in
  finish ~physical_qubits ~t_surg ~t_cad ~adder_buffers_needed:(ceil_div t_buf t_cad) ~fac ~gamma_global
    ~t_adders:(sum (fun s -> if is_adder s then dur s else 0) rows)
    ~t_lookups:(sum (fun s -> if is_lookup s then dur s else 0) rows)
    ~t_phaseups:(sum (fun s -> if is_phaseup s then dur s else 0) rows)
    ~t_measurements:0 ~t_moves:0 ~t_other
    ~volume_rep:(physical /. float_of_int (d * ((2 * d) - 1)))
    ~volume_ldpc:0.
    ~p_rep:(p_logical_rep (p_z noise) d)
    ~p_ldpc:0. ~failure:(factory_failure i ~ccx noise)

(** Peak repetition-code columns of the repetition-cat chip (Table `tab:rep-code-columns`). *)
let rep_peak_columns i = List.fold_left (fun m s -> max m (s.storage + active_columns s.op)) 0 (slices i)

(* Open-boundary LDPC-cat codes [H L + delta, 2 L, d] (Table `tab:adder_ldpc_codes`) with the
   constant B of their logical error fit (Eq. `eq:plogical-ldpc`). The paper states the width
   e_R of the right end of the access zone only for d = 16, where it is the right padding p_r;
   with e_R = p_r the count of the pair (17, 22) reproduces as well. *)
type ldpc_code = {
  d_ldpc : int;
  height : int;
  delta : int;
  l_min : int;
  p_left : int;
  p_right : int;
  fit_b : float;
}

let ldpc_codes =
  [
    { d_ldpc = 12; height = 6; delta = 17; l_min = 13; p_left = 3; p_right = 4; fit_b = 25.8 };
    { d_ldpc = 16; height = 7; delta = 26; l_min = 17; p_left = 4; p_right = 5; fit_b = 29.8 };
    { d_ldpc = 22; height = 8; delta = 29; l_min = 17; p_left = 5; p_right = 4; fit_b = 42.5 };
  ]

let ldpc_code d = List.find (fun c -> c.d_ldpc = d) ldpc_codes

(** Eq. `eq:plogical-ldpc`: per logical qubit and per d_LDPC cycles. *)
let p_logical_ldpc pz c =
  0.1 *. float_of_int c.d_ldpc *. ((c.fit_b *. pz) ** float_of_int ((c.d_ldpc + 1) / 2))

(** Buffer-zone positions of an operation on the LDPC-cat chip (caption of Table `tab:ldpc-layout`). *)
let buffer_positions = function
  | Adder _ -> 9 * adder_buffers
  | Lookup (w, _) -> (6 * lookup_buffers) + w - 1
  | Phaseup w ->
      let h, l = halves w in
      (6 * lookup_buffers) + pow2 h - h + pow2 l - l - 2

type ldpc_layout = {
  l_exp : int;
  l_mem_l : int;
  l_comp_l : int;
  width : int;
  n_l : int;
  k_l : int;
  gamma_ldpc : int;
  gamma_addr : int;
  gamma_work : int;
  gamma_qft : int;
  factory_routing : int;
}

let n_lane = 10 (* Sec. `sec:ldpc-cat-zaccess` *)

(** LDPC-cat architecture at distances (d_rep, d_LDPC) (Sec. `ssec:ldpc_cat_layout`): Eqs. `eq:Tsurg-ldpc`,
    `eq:Tcad-ldpc`, `eq:Tbuf-ldpc`, `eq:ldpc-zones`, `eq:Gamma-ldpc`, `eq:Gamma-qft`, `eq:ntotal-ldpc`,
    `eq:Gamma-global-ldpc`, `eq:Gamma-work`, `eq:TMZ`, `eq:TReshuffle`, `eq:T-moves-cr`, `eq:Tshot-ldpc`,
    `eq:Tother-ldpc`, `eq:vol-phys-rep-ldpc` to `eq:eps-total-ldpc`. The Z-basis measurements and the moves
    within subroutines are the rows of Table `tab:ldpc-cycles`; moves between subroutines ([transit]) and the
    final transform are left out of the shot, as in the paper.

    Two quantities the paper bounds or assumes can be given as the code's own: [groups k], the number of steps
    in which a register on one column in [k] is reached (the paper's bound is 2 ceil((2 H - 1) / k), Eq.
    `eq:TMZ`), and [left_cells], the qubits of the left staircase (the paper assumes half of the staircases'
    qubits, Sec. `sec:ldpc-cat-layout`). *)
let ldpc ?(ccx = ccx_third) ?groups ?left_cells i noise ~d_rep ~d_ldpc =
  let c = ldpc_code d_ldpc in
  let h = c.height and lg = ceil_log2 i.n_e in
  let t_surg = max d_rep d_ldpc in
  let t_cad = max t_surg (max ccx.production i_factory.production) in
  let t_buf = d_rep + t_surg + max prep_auto_and prep_delayed_cz + t_react + t_meas in
  let fac = factories ~ccx ~t_cad in
  let l_exp = i.n_e / 2 and l_mem = ceil_div ((2 * i.ell) + lg) 2 in
  let l_comp = ceil_div (3 * (i.kappa + 1)) 2 in
  let l_work = l_mem + l_comp in
  let width = l_exp + l_work in
  let n_l = (h * width) + c.delta and k_l = 2 * width in
  let gamma_ldpc = (2 * n_l) - k_l in
  let e_r = c.p_right and l_buf = 9 * adder_buffers in
  let l_routing_buf = l_work + 2 + e_r + (9 * (adder_buffers - 1)) in
  let factory_routing = (2 * h_routing_fac * fac.l_fac) - max (fac.l_fac - l_buf) 0 in
  let access cols = (2 * h * cols) - cols in
  (* 2 Delta_L is the left staircase, with Delta_L = delta / 2 *)
  let ends = (2 * (l_work + 2)) + match left_cells with Some cells -> 2 * cells | None -> c.delta in
  let physical_qubits =
    gamma_ldpc
    + access (width + e_r)
    + ends
    + (2 * h_routing_buf * l_routing_buf)
    + (2 * d_rep * l_buf)
    + factory_routing + fac.n_fac
  in
  let gamma_addr = 4 * l_exp in
  let gamma_qft = access l_exp - gamma_addr in
  let gamma_work = access (l_work + e_r) + ends + (2 * h_routing_buf * l_routing_buf) in
  let gamma_global = factory_routing + gamma_addr + gamma_work in
  let groups = Option.value groups ~default:(fun k -> 2 * ceil_div ((2 * h) - 1) k) in
  let t_mz nq k = min (groups k) nq * t_surg in
  let t_move ?(swap = false) nq k = t_mz nq k + (ceil_div nq (if swap then n_lane else nq) * t_surg) in
  let cc = ceil_div i.ell i.w3 and a4 = ceil_div i.ell i.w4 in
  let ce = (i.primes + 1) * ceil_div i.n_e i.w1 and re = i.primes * lg in
  let cr = i.primes * (cc - 2) * cc and ar = i.primes * a4 and n_out = i.primes * (cc - 2) in
  let dl = i.ell + lg in
  let t_measurements =
    (ce * t_mz dl 3)
    + (cr * (t_mz (i.ell + 1) 3 + t_mz 1 1))
    + (n_out * t_mz i.ell 3)
    + (ar * t_mz (i.kappa + 1) 3)
    + (ar / 2 * t_mz i.kappa 3)
    + (2 * cr * t_mz (i.ell + 1) 3)
    + (cr * t_mz i.ell 3)
  in
  let t_moves =
    (ce * t_move dl 3)
    + (2 * re * (t_move (i.ell + 1) 3 + t_move 2 1))
    + (n_out * (((cc - 1) * t_move i.ell 3) + t_move ~swap:true i.ell 3))
    + (ar * t_move i.kappa 3)
    + (n_out * ((((2 * cc) - 1) * t_move i.ell 3) + t_move ~swap:true i.ell 3 + t_move ~swap:true i.ell 1))
  in
  let o = other i in
  let t_other = (o.n_pcx + o.n_prep) * t_surg in
  let rows = slices i in
  let dur s = s.calls * duration ~t_surg ~t_cad s.op in
  let per_cycle col = float_of_int ((2 * d_rep * col) + gamma_global) in
  let physical_rep =
    sum_float (fun s -> per_cycle (buffer_positions s.op) *. float_of_int (dur s)) rows
    +. (per_cycle l_buf *. float_of_int (t_measurements + t_moves + t_other))
  in
  let t_adders = sum (fun s -> if is_adder s then dur s else 0) rows in
  let t_lookups = sum (fun s -> if is_lookup s then dur s else 0) rows in
  let t_phaseups = sum (fun s -> if is_phaseup s then dur s else 0) rows in
  let t_shot = t_adders + t_lookups + t_phaseups + t_measurements + t_moves + t_other in
  let est =
    finish ~physical_qubits ~t_surg ~t_cad ~adder_buffers_needed:(ceil_div t_buf t_cad) ~fac ~gamma_global
      ~t_adders ~t_lookups ~t_phaseups ~t_measurements ~t_moves ~t_other
      ~volume_rep:(physical_rep /. float_of_int (d_rep * ((2 * d_rep) - 1)))
      ~volume_ldpc:(float_of_int k_l *. float_of_int t_shot /. float_of_int d_ldpc)
      ~p_rep:(p_logical_rep (p_z noise) d_rep)
      ~p_ldpc:(p_logical_ldpc (p_z noise) c)
      ~failure:(factory_failure i ~ccx noise)
  in
  let transit =
    i.primes
    * ((3 * t_move ~swap:true i.kappa 1)
      + t_move ~swap:true i.kappa 3
      + (2 * t_move ~swap:true i.ell 1)
      + t_move ~swap:true i.ell 3)
  in
  let n_phi = 25 in
  let qft = i.n_e * ((2 * n_phi * t_cad) + (3 * t_surg) + t_react) in
  ( {
      l_exp;
      l_mem_l = l_mem;
      l_comp_l = l_comp;
      width;
      n_l;
      k_l;
      gamma_ldpc;
      gamma_addr;
      gamma_work;
      gamma_qft;
      factory_routing;
    },
    est,
    transit,
    qft )

(** The paper's criterion (Sec. `sec:C7-budget`): among the candidates whose failure per shot is below 10 %,
    the one with the fewest physical qubits. *)
let select candidates =
  List.fold_left
    (fun best (key, e) ->
      if e.eps >= 0.1 then best
      else
        match best with Some (_, b) when b.physical_qubits <= e.physical_qubits -> best | _ -> Some (key, e))
    None candidates

(** Requirement on bit flips (Eq. `eq:bitflip_requirement`) for a budget of 10 % per shot: qubit-cycles of a
    shot, largest bit-flip probability per qubit and cycle, smallest bit-flip time in years, and the photon
    number of the rough guide (Eq. `eq:cnot_bitflip`). *)
let bit_flip e =
  let q = float_of_int e.physical_qubits *. float_of_int e.t_shot in
  let p_max = 0.1 /. q in
  (q, p_max, q *. 1e-6 /. 0.2 /. (365.25 *. 86400.), 0.5 *. log (1. /. (2. *. p_max)))
