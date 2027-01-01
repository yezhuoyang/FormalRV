(* The classical service evaluators on small examples (Factory_yield, Table_delivery, Factory_batch). *)
open Formalrv_compile

let checks = ref 0

let check label ok =
  incr checks;
  if not ok then failwith ("service_models: " ^ label)

let close a b = Float.abs (a -. b) <= 1e-6 *. Float.max 1. (Float.abs b)

let base : Factory_yield.t =
  {
    factories = 2;
    latency_ns = 1000;
    reject_ns = 1000;
    reject_ppm = 0;
    buffer = 0;
    output_qubits = 10;
    spare_qubits = None;
    stall_ppm = 1000;
    phases = [ { name = "p"; states = 2000; window_ns = 1_000_000; repeats = 1 } ];
  }

let () =
  (* no rejection: the contract's rate, exact; exactly enough attempts admit, one short refuses *)
  let r = Factory_yield.eval base in
  check "rate" (close r.states_per_s 2e6);
  check "exact fit" (r.refusals = [] && (List.hd r.results).stall_bound = 0.);
  let short = { base with phases = [ { name = "p"; states = 2001; window_ns = 1_000_000; repeats = 1 } ] } in
  check "one state short" (List.length (Factory_yield.eval short).refusals = 1);
  (* a buffer covers what the window does not, and is charged its qubits *)
  let buffered = { short with buffer = 1 } in
  let b = Factory_yield.eval buffered in
  check "buffer admits" (b.refusals = [] && b.buffer_qubits = 20);
  check "buffer needs room" ((Factory_yield.eval { buffered with spare_qubits = Some 19 }).refusals <> []);
  (* Pinnacle's engine shape: 2% rejected, a rejection idles one cycle *)
  let p =
    { base with factories = 1; latency_ns = 18000; reject_ns = 1000; reject_ppm = 20_000; phases = [] }
  in
  check "2% retries cost little"
    (close (Factory_yield.eval p).per_state_ns (18000. +. (1000. *. 0.02 /. 0.98)));
  (* retries at full latency: the expected time of a geometric number of attempts *)
  let half = { base with factories = 1; reject_ppm = 500_000; phases = [] } in
  check "half rejected doubles the time" (close (Factory_yield.eval half).per_state_ns 2000.);
  (* the mean decides first: 10% rejected cannot make 95% of the attempts *)
  let tight =
    {
      base with
      reject_ppm = 100_000;
      phases = [ { name = "p"; states = 1900; window_ns = 1_000_000; repeats = 1 } ];
    }
  in
  check "mean refused" (not (List.hd (Factory_yield.eval tight).results).mean_ok);
  (* with room the Hoeffding bound is small, and it scales with the repeats *)
  let room n repeats =
    {
      base with
      reject_ppm = 100_000;
      phases = [ { name = "p"; states = n; window_ns = 1_000_000; repeats } ];
    }
  in
  let one = List.hd (Factory_yield.eval (room 1700 1)).results in
  check "bound"
    (one.mean_ok && one.stall_bound > 0. && one.stall_bound < exp (-2. *. 2000. *. 0.05 *. 0.05) *. 1.0001);
  let many = List.hd (Factory_yield.eval (room 1700 10)).results in
  check "bound over repeats" (close many.stall_bound (10. *. one.stall_bound));
  (* above the target: refused, though the mean holds *)
  check "stall refused" ((Factory_yield.eval { (room 1790 1) with stall_ppm = 1 }).refusals <> []);
  (* the longer attempt bounds the count *)
  check "attempts"
    ( (Factory_yield.eval { base with reject_ns = 2000; reject_ppm = 1; stall_ppm = 1_000_000 }).results
      |> List.hd
    |> fun r -> r.attempts = 1000 )

let family : Table_delivery.family =
  {
    name = "t";
    tables = 3;
    entries = 4;
    word_bits = 8;
    reads = 5;
    entry_ns = 1000;
    concurrent = 2;
    stored = true;
  }

let () =
  let m : Table_delivery.t =
    {
      families = [ family ];
      memory_bits = Some 96;
      bandwidth_bits_per_us = 16;
      run_ns = 30_000;
      generator_bits_per_us = None;
    }
  in
  let r = Table_delivery.eval m in
  check "stored tables" (r.held_bits = 96);
  check "delivered" (r.delivered_bits = 480);
  check "rate" (r.peak_bits_per_us = 16);
  check "fits exactly" (r.refusals = []);
  check "memory refused" ((Table_delivery.eval { m with memory_bits = Some 95 }).refusals <> []);
  check "rate refused" ((Table_delivery.eval { m with bandwidth_bits_per_us = 15 }).refusals <> []);
  check "run refused" ((Table_delivery.eval { m with run_ns = 29_999 }).refusals <> []);
  (* generated per use: only the entries in use are held *)
  let g = Table_delivery.eval { m with families = [ { family with stored = false } ] } in
  check "generated holds entries" (g.held_bits = 16);
  (* a fractional rate rounds up *)
  let f =
    Table_delivery.eval { m with families = [ { family with word_bits = 1; entry_ns = 3; concurrent = 1 } ] }
  in
  check "rate rounds up" (f.peak_bits_per_us = 334);
  (* generation: stored tables take their bits over the generator's rate before the run; tables generated
     per use load the generator at their read rate *)
  let gs = Table_delivery.eval { m with generator_bits_per_us = Some 8 } in
  check "stored: generated before the run"
    (gs.precompute_ns = 12_000 && gs.generated_bits_per_us = 0 && gs.refusals = []);
  let gu = { m with families = [ { family with stored = false } ]; generator_bits_per_us = Some 16 } in
  check "per use: within the generator"
    ((Table_delivery.eval gu).generated_bits_per_us = 16 && (Table_delivery.eval gu).refusals = []);
  check "per use: above the generator, refused"
    ((Table_delivery.eval { gu with generator_bits_per_us = Some 15 }).refusals <> []);
  check "no generator: no generation judged"
    ((Table_delivery.eval { gu with generator_bits_per_us = None }).refusals = []);
  (* the reserve against rejections (Factory_yield.reserve) *)
  check "exact tail" (Q.equal (Factory_yield.binomial_tail_exact 3 500_000 2) (Q.of_string "1/2"));
  check "exact tail edges"
    (Q.equal (Factory_yield.binomial_tail_exact 5 20_000 0) Q.one
    && Q.equal (Factory_yield.binomial_tail_exact 5 20_000 6) Q.zero);
  List.iter
    (fun (n, j) ->
      check
        (Printf.sprintf "Chernoff bounds the tail n=%d j=%d" n j)
        (Factory_yield.binomial_tail_chernoff n 20_000 j
        >= Q.to_float (Factory_yield.binomial_tail_exact n 20_000 j) *. (1. -. 1e-9)))
    [ (100, 5); (300, 12); (1000, 40); (1000, 25) ];
  let engine =
    {
      base with
      factories = 1;
      latency_ns = 18000;
      reject_ns = 18000;
      reject_ppm = 20_000;
      output_qubits = 254;
      stall_ppm = 1;
      phases = [];
    }
  in
  check "no rejection, no reserve"
    (match Factory_yield.reserve { engine with reject_ppm = 0 } ~requests:36 with
    | Some v -> v.k = 0
    | None -> false);
  (match Factory_yield.reserve engine ~requests:36 with
  | Some v ->
      let tail k = Q.to_float (Factory_yield.binomial_tail_exact (36 + (2 * k) + 1) 20_000 (k + 1)) in
      check "pinnacle point: smallest k" (tail v.k <= 1e-6 && tail (v.k - 1) > 1e-6 && v.exact);
      check "pinnacle point: priced" (v.extra_ns = v.k * 18000 && v.extra_qubits = v.k * 254)
  | None -> check "pinnacle point: a reserve" false);
  check "rejection longer than the period refused"
    (Factory_yield.reserve { engine with reject_ns = 18001 } ~requests:36 = None);
  (match Factory_yield.reserve { engine with factories = 4 } ~requests:2_000_000_000 with
  | Some v ->
      check "large run: Chernoff, near the mean"
        ((not v.exact) && v.k > 10_000_000 && v.k < 11_000_000 && v.stall_bound <= 1e-6)
  | None -> check "large run: a reserve" false);
  (* the claim behind the reserve, exhaustively on small runs: a slot of attempts one period long that
     works while it holds fewer than k + 1 states and starts k + 1 periods early serves every take,
     takes a period or more apart, whenever at most k attempts are rejected; and k + 1 rejections can
     starve it *)
  let serves k gaps rejected =
    (* times in periods; takes at k + 1, then by the gaps (each >= 1) *)
    let takes =
      List.rev (snd (List.fold_left (fun (t, acc) g -> (t + g, (t + g) :: acc)) (k + 1, [ k + 1 ]) gaps))
    in
    let last = List.fold_left max 0 takes in
    let stock = ref 0 and attempt = ref 0 and busy_until = ref (-1) and ok = ref true in
    for u = 0 to last do
      if !busy_until = u then begin
        if not (List.mem !attempt rejected) then incr stock;
        incr attempt;
        busy_until := -1
      end;
      List.iter (fun t -> if t = u then if !stock = 0 then ok := false else decr stock) takes;
      if !busy_until < 0 && !stock < k + 1 then busy_until := u + 1
    done;
    !ok
  in
  let rec subsets n s =
    if s = 0 then [ [] ]
    else if n = 0 then []
    else List.map (fun l -> (n - 1) :: l) (subsets (n - 1) (s - 1)) @ subsets (n - 1) s
  in
  let gap_patterns = [ [ 1; 1; 1; 1; 1 ]; [ 1; 3; 1; 1; 2 ]; [ 4; 1; 1; 1; 1 ]; [ 2; 2; 2; 1; 1 ] ] in
  List.iter
    (fun k ->
      List.iter
        (fun gaps ->
          let horizon = List.length gaps + 1 + (2 * k) + 1 in
          for s = 0 to k do
            List.iter
              (fun rej -> check (Printf.sprintf "reserve k=%d serves" k) (serves k gaps rej))
              (subsets horizon s)
          done)
        gap_patterns;
      check
        (Printf.sprintf "reserve k=%d: k+1 early rejections starve" k)
        (not (serves k [ 1; 1; 1; 1; 1 ] (List.init (k + 1) (fun i -> i)))))
    [ 0; 1; 2; 3 ];
  (* the consumed-batch factory: one pause of T before each batch after the first, none within one batch *)
  let cb = { Factory_batch.runtime_ns = 1_000; requests = 1; batch = 1160; batch_ns = 240 } in
  check "batch: one request, no pause"
    ((Factory_batch.eval cb).bound_ns = 1_000 && (Factory_batch.eval cb).batches = 1);
  check "batch: a full batch, no pause" ((Factory_batch.eval { cb with requests = 1160 }).pauses = 0);
  check "batch: one more, one pause"
    (let r = Factory_batch.eval { cb with requests = 1161 } in
     r.pauses = 1 && r.bound_ns = 1_240);
  check "batch: three batches, two pauses"
    (let r = Factory_batch.eval { cb with requests = 3 * 1160 } in
     r.batches = 3 && r.pauses = 2);
  check "batch: no request, no pause" ((Factory_batch.eval { cb with requests = 0 }).bound_ns = 1_000);
  check "batch: a zero batch is refused" ((Factory_batch.eval { cb with batch = 0 }).refusals <> []);
  Printf.printf "service_models: %d checks passed\n" !checks
