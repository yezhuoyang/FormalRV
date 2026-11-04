(* Single-qubit Pauli-Lindblad rates and the Pauli channels they integrate to
   (docs/design/STIM_LER_EXPORT.md, section 3.2).

   A rate triple (r_X, r_Y, r_Z), per ns, generates independent X, Y and Z flips. Over a window the
   integrated weights w_P give the Pauli fidelities f_X = exp(-2(w_Y + w_Z)) (and cyclically), and the
   channel p_X = (1 + f_X - f_Y - f_Z)/4 (and cyclically). Windows compose by adding weights, which is
   exact, so the channel of a qubit idle for t1 then t2 is the channel of t1 + t2.

   Entry points: [of_relax], [of_dephase], [of_depolarize_per], [of_pauli_per] build rates;
   [weights] integrates rates over a duration; [channel] turns weights into (p_X, p_Y, p_Z);
   [fidelities] and [of_fidelities] convert between a Pauli channel and its fidelities. *)

exception Not_representable of string

type rates = { rx : float; ry : float; rz : float }
type weights = { wx : float; wy : float; wz : float }

let zero_rates = { rx = 0.; ry = 0.; rz = 0. }
let zero_weights = { wx = 0.; wy = 0.; wz = 0. }
let add_rates a b = { rx = a.rx +. b.rx; ry = a.ry +. b.ry; rz = a.rz +. b.rz }
let add_weights a b = { wx = a.wx +. b.wx; wy = a.wy +. b.wy; wz = a.wz +. b.wz }
let is_zero_weights w = w.wx = 0. && w.wy = 0. && w.wz = 0.

let weights (r : rates) (duration_ns : float) : weights =
  if duration_ns < 0. then invalid_arg "Pauli_lindblad.weights: negative duration";
  { wx = r.rx *. duration_ns; wy = r.ry *. duration_ns; wz = r.rz *. duration_ns }

let check_rates what (r : rates) =
  let ok x = Float.is_finite x && x >= 0. in
  if not (ok r.rx && ok r.ry && ok r.rz) then
    raise (Not_representable (Printf.sprintf "%s: rates (%g, %g, %g) per ns are not all finite and non-negative"
      what r.rx r.ry r.rz));
  r

(* Pauli-twirled amplitude and phase damping: f_X = f_Y = exp(-t/T2), f_Z = exp(-t/T1). *)
let of_relax ~t1_ns ~t2_ns : rates =
  if not (t1_ns > 0. && t2_ns > 0.) then raise (Not_representable "relax: T1 and T2 must be positive");
  if t2_ns > 2. *. t1_ns then
    raise (Not_representable (Printf.sprintf "relax: T2 = %g ns exceeds 2 T1 = %g ns" t2_ns (2. *. t1_ns)));
  let a = 1. /. (4. *. t1_ns) in
  check_rates "relax" { rx = a; ry = a; rz = (1. /. (2. *. t2_ns)) -. a }

let of_dephase ~t2_ns : rates =
  if not (t2_ns > 0.) then raise (Not_representable "dephase: T2 must be positive");
  { rx = 0.; ry = 0.; rz = 1. /. (2. *. t2_ns) }

let fidelities_of_weights (w : weights) =
  (exp (-2. *. (w.wy +. w.wz)), exp (-2. *. (w.wx +. w.wz)), exp (-2. *. (w.wx +. w.wy)))

let pauli_of_fidelities (fx, fy, fz) =
  ((1. +. fx -. fy -. fz) /. 4., (1. -. fx +. fy -. fz) /. 4., (1. -. fx -. fy +. fz) /. 4.)

(* The channel (p_X, p_Y, p_Z) of integrated weights. *)
let channel (w : weights) : float * float * float =
  let px, py, pz = pauli_of_fidelities (fidelities_of_weights w) in
  (* rounding can leave -1e-17 where the exact value is 0 *)
  let clamp x = if x < 0. && x > -1e-15 then 0. else x in
  (clamp px, clamp py, clamp pz)

let fidelities (px, py, pz) =
  (1. -. 2. *. (py +. pz), 1. -. 2. *. (px +. pz), 1. -. 2. *. (px +. py))

let of_fidelities = pauli_of_fidelities

(* The rates whose integral over [duration_ns] is the Pauli channel (px, py, pz). Refused when the
   channel is not the integral of a Markovian Pauli process (a negative rate, or a fidelity <= 0). *)
let of_pauli_per (px, py, pz) ~duration_ns : rates =
  if not (duration_ns > 0.) then raise (Not_representable "per: the duration must be positive");
  let fx, fy, fz = fidelities (px, py, pz) in
  if not (fx > 0. && fy > 0. && fz > 0.) then
    raise (Not_representable (Printf.sprintf "pauli (%g, %g, %g) has a non-positive fidelity" px py pz));
  let l f = -. log f /. (2. *. duration_ns) in
  let lx = l fx and ly = l fy and lz = l fz in
  check_rates (Printf.sprintf "pauli (%g, %g, %g) per %g ns" px py pz duration_ns)
    { rx = (ly +. lz -. lx) /. 2.; ry = (lx +. lz -. ly) /. 2.; rz = (lx +. ly -. lz) /. 2. }

(* Depolarizing with probability p (each Pauli p/3) over [duration_ns]. *)
let of_depolarize_per p ~duration_ns : rates =
  if not (p >= 0. && p < 0.75) then raise (Not_representable (Printf.sprintf "depolarize1 %g: needs 0 <= p < 3/4" p));
  of_pauli_per (p /. 3., p /. 3., p /. 3.) ~duration_ns

(* Sequential composition of two single-qubit Pauli channels. *)
let compose a b =
  let ax, ay, az = fidelities a and bx, by, bz = fidelities b in
  of_fidelities (ax *. bx, ay *. by, az *. bz)
