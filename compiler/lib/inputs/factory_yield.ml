(* The yield of a factory service: failures, rejections and buffers against a demand.

   A machine's factory contract never rejects: each request is served at the contract's latency.
   A paper's factory rejects a share of its attempts (GidneyEkera2021 F28, Pinnacle F25, Jacinto2026
   F19), and may buffer finished states.  The VM's schedule does not see this; this evaluator takes
   the contract's figures and a demand and judges whether the supply holds.

   Each factory runs attempts one after another.  An accepted attempt takes `latency_ns`, a rejected
   one `reject_ns`, and an attempt is rejected with probability `reject_ppm` / 10^6, independently.
   A phase asks `states` within `window_ns`, `repeats` times; `buffer` finished states wait at each
   factory when it starts, and a buffered state occupies `output_qubits` of the machine.

   Judged, in exact integers: the mean production of a phase against its demand.  Judged in floats,
   as a bound, not a value: Hoeffding's bound on a phase ending short of its demand, summed over its
   repeats, against `stall_ppm`.  The rejection-free case is exact, and a phase within the buffer
   cannot stall.  The production rate at the listing's peak (the demand itself) is an input: this
   module does not read a listing. *)

type phase = { name : string; states : int; window_ns : int; repeats : int }

type t = {
  factories : int;
  latency_ns : int;
  reject_ns : int;
  reject_ppm : int;
  buffer : int;
  output_qubits : int;
  spare_qubits : int option;
  stall_ppm : int;
  phases : phase list;
}

type phase_result = {
  phase : phase;
  attempts : int;
  needed : int;
  mean_ok : bool; (* the phase's mean production covers what the buffer does not *)
  stall_bound : float; (* the bound over all the phase's repeats, capped at 1 *)
}

type result = {
  per_state_ns : float; (* the expected time of one accepted state at one factory *)
  states_per_s : float; (* the service's expected rate *)
  buffer_qubits : int;
  results : phase_result list;
  refusals : string list;
}

let million = 1_000_000

let check_input (m : t) =
  if m.factories <= 0 then invalid_arg "factory_yield: factories must be positive";
  if m.latency_ns <= 0 || m.reject_ns <= 0 then invalid_arg "factory_yield: latencies must be positive";
  if m.reject_ppm < 0 || m.reject_ppm >= million then invalid_arg "factory_yield: reject_ppm is below 10^6";
  if m.buffer < 0 then invalid_arg "factory_yield: buffer is not negative";
  List.iter
    (fun p ->
      if p.states < 0 || p.window_ns <= 0 || p.repeats <= 0 then
        invalid_arg ("factory_yield: phase " ^ p.name ^ " needs states >= 0, a window and repeats"))
    m.phases

(* The attempts a phase's window holds for certain: each is charged the longer of the two times, so
   the bound below never counts on an attempt that may not fit. *)
let attempts_in (m : t) (window_ns : int) : int = m.factories * (window_ns / max m.latency_ns m.reject_ns)

let eval_phase (m : t) (p : phase) : phase_result =
  let attempts = attempts_in m p.window_ns in
  let needed = max 0 (p.states - (m.buffer * m.factories)) in
  let accept = million - m.reject_ppm in
  (* needed <= attempts * accept / 10^6, without a division *)
  let mean_ok = float_of_int needed *. float_of_int million <= float_of_int attempts *. float_of_int accept in
  let stall_bound =
    if needed = 0 then 0.
    else if needed > attempts then 1.
    else if m.reject_ppm = 0 then 0.
    else if not mean_ok then 1.
    else begin
      let a = float_of_int attempts in
      let t = (float_of_int accept /. float_of_int million) -. (float_of_int needed /. a) in
      min 1. (float_of_int p.repeats *. exp (-2. *. a *. t *. t))
    end
  in
  { phase = p; attempts; needed; mean_ok; stall_bound }

let eval (m : t) : result =
  check_input m;
  let rejects = float_of_int m.reject_ppm /. float_of_int (million - m.reject_ppm) in
  let per_state_ns = float_of_int m.latency_ns +. (rejects *. float_of_int m.reject_ns) in
  let states_per_s = float_of_int m.factories *. 1e9 /. per_state_ns in
  let buffer_qubits = m.buffer * m.factories * m.output_qubits in
  let results = List.map (eval_phase m) m.phases in
  let total = List.fold_left (fun a r -> a +. r.stall_bound) 0. results in
  let refusals =
    List.filter_map
      (fun r ->
        if r.mean_ok then None
        else
          Some
            (Printf.sprintf
               "phase %s: %d states beyond the buffer, %d attempts in its window produce fewer on average"
               r.phase.name r.needed r.attempts))
      results
    @ (if
         List.for_all (fun r -> r.mean_ok) results && total > float_of_int m.stall_ppm /. float_of_int million
       then [ Printf.sprintf "the bound on a stall, %.3g, is above the target %d ppm" total m.stall_ppm ]
       else [])
    @
    match m.spare_qubits with
    | Some s when buffer_qubits > s ->
        [ Printf.sprintf "the buffer holds %d qubits, above the %d the machine has spare" buffer_qubits s ]
    | _ -> []
  in
  { per_state_ns; states_per_s; buffer_qubits; results; refusals }

(* A reserve against rejections, over a run the VM checked under the supply rule

   The VM's supply rule (`FormalRV/Resource/Runtime/FactorySupply.lean`) has each of `factories` slots
   make one state per period P = `latency_ns` and never reject; request i takes slot i mod F, so a slot
   serves at most ⌈N/F⌉ of the run's N requests, and its takes are at least P apart (`windows_spaced`).
   A rejecting factory meets the same schedule if each slot keeps a reserve: it works whenever it holds
   fewer than k + 1 finished states, starts (k + 1) attempts before the run instead of the rule's one
   latency, and every attempt, accepted or rejected, takes at most c = max(latency_ns, reject_ns) ≤ P.

   Claim: if at most k of a slot's attempts are rejected, every take finds a state.  Take m of the slot
   at τ_m; s the last instant at or before τ_m with a full reserve, or the slot's start.  From s the slot
   works without a pause, at least ⌊(τ_m − s)/c⌋ attempts.  From the start: τ_m ≥ (k+1)c + (m−1)P, so
   the slot has made at least k + m attempts by τ_m and at least m states.  From a full reserve: it
   held D(s) + k + 1 states then, the m − D(s) takes up to τ_m are P apart, so it has made at least
   m − D(s) − 1 attempts since, and at least m states.  A slot makes at most ⌈N/F⌉ + k + 1 states, so it
   needs at most ⌈N/F⌉ + 2k + 1 attempts; the event fails with probability at most
   P(Bin(⌈N/F⌉ + 2k + 1, r) ≥ k + 1), over F slots by union.

   The price: k more attempts of warm-up, k·c more of the run, and k more finished states held at each
   slot.  `reserve` gives the smallest k whose failure stays within `stall_ppm`: an exact binomial tail
   (zarith) when the attempts are at most `exact_limit`, Chernoff's bound in floats otherwise, a bound,
   not a value. *)

type reserve = {
  per_slot : int; (* ⌈N/F⌉ *)
  k : int;
  extra_ns : int; (* k·c, added to the VM's runtime bound *)
  extra_qubits : int; (* F·k·output_qubits, added to the VM's qubit bound *)
  stall_bound : float; (* F · P(Bin(per_slot + 2k + 1, r) ≥ k + 1) *)
  exact : bool;
}

let exact_limit = 4000

(* P(Bin(n, r) ≥ j), r = ppm/10^6, exactly *)
let binomial_tail_exact (n : int) (ppm : int) (j : int) : Q.t =
  if j <= 0 then Q.one
  else if j > n then Q.zero
  else begin
    let r = Q.make (Z.of_int ppm) (Z.of_int million) in
    let s = Q.sub Q.one r in
    (* terms C(n,i) r^i s^(n-i) for i = j..n, by the ratio of successive terms *)
    let rec pw x e = if e = 0 then Q.one else Q.mul x (pw x (e - 1)) in
    let rec binom n i =
      if i = 0 then Z.one else Z.div (Z.mul (binom n (i - 1)) (Z.of_int (n - i + 1))) (Z.of_int i)
    in
    let t0 = Q.mul (Q.of_bigint (binom n j)) (Q.mul (pw r j) (pw s (n - j))) in
    let rec go i t acc =
      if i > n then acc
      else
        let t' =
          if i = j then t else Q.mul t (Q.div (Q.mul (Q.of_int (n - i + 1)) r) (Q.mul (Q.of_int i) s))
        in
        go (i + 1) t' (Q.add acc t')
    in
    go j t0 Q.zero
  end

(* Chernoff: P(Bin(n, r) ≥ j) ≤ exp(−n·KL(j/n ‖ r)) for j/n > r *)
let binomial_tail_chernoff (n : int) (ppm : int) (j : int) : float =
  if j <= 0 then 1.
  else if j > n then 0.
  else begin
    let r = float_of_int ppm /. float_of_int million and a = float_of_int j /. float_of_int n in
    if a <= r then 1.
    else if r = 0. then 0.
    else
      let kl = (a *. log (a /. r)) +. if a < 1. then (1. -. a) *. log ((1. -. a) /. (1. -. r)) else 0. in
      min 1. (exp (-.float_of_int n *. kl))
  end

let reserve (m : t) ~(requests : int) : reserve option =
  check_input m;
  if requests < 0 then invalid_arg "factory_yield: requests are not negative";
  let c = max m.latency_ns m.reject_ns in
  if c > m.latency_ns then None
    (* the slot rule's period is the latency: a longer rejection does not fit it *)
  else begin
    let per_slot = (requests + m.factories - 1) / m.factories in
    let target = float_of_int m.stall_ppm /. float_of_int million in
    let tail k =
      let n = per_slot + (2 * k) + 1 in
      if m.reject_ppm = 0 then (0., true)
      else if n <= exact_limit then (Q.to_float (binomial_tail_exact n m.reject_ppm (k + 1)), true)
      else (binomial_tail_chernoff n m.reject_ppm (k + 1), false)
    in
    let total k =
      let b, exact = tail k in
      (min 1. (float_of_int m.factories *. b), exact)
    in
    let ok k = fst (total k) <= target in
    let result k =
      let b, exact = total k in
      Some
        {
          per_slot;
          k;
          extra_ns = k * c;
          extra_qubits = m.factories * k * m.output_qubits;
          stall_bound = b;
          exact;
        }
    in
    (* the tail falls as k grows while r < 1/2 (two more attempts, one more allowed rejection); a
       doubling search then bisection, each answer checked again at its own k *)
    if per_slot = 0 then result 0
    else if 2 * m.reject_ppm >= million then None
    else if ok 0 then result 0
    else begin
      let rec up hi = if hi > 4 * (per_slot + 1) then None else if ok hi then Some hi else up (2 * hi) in
      match up 1 with
      | None -> None
      | Some hi ->
          let rec bisect lo hi =
            if hi - lo <= 1 then hi
            else
              let mid = (lo + hi) / 2 in
              if ok mid then bisect lo mid else bisect mid hi
          in
          result (bisect (hi / 2) hi)
    end
  end
