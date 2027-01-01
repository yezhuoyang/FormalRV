(* Conditional service curves for the ResourceVC Evaluation figure.
   This is an analytical scenario model, not a listing evaluator, VM verdict,
   schedule lower bound, or whole-paper resource result. Other services are
   assumed sufficient; no queueing or extra decoherence is charged.

   Source pins (vendored paper LaTeX):
   GE21: Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md, section 6.4:
         12,276 d=27 tiles, one bit/check, 1 us cycle.
   G25: Library/Gidney2025/source/main.tex, physical costs:
        131 hot + 7*18 compute tiles at d=25; 1,280 cold logicals omitted.
   CX26: Library/CainXu2026/source/main.tex, processor code [[1122,148,<=20]];
         ten blocks for the retained representative 1,400-logical workload.
         990 checks/block is the audit reconstruction, not a full-machine census.
         Its nominal d=20 surgery scale is 2*d/3 cycles at 1 ms/cycle.
   Routing latency is not stated by these papers. Its scenario allows an
   overlapping virtual routing service within one logical-operation budget:
   27 us (GE21), 25 us (G25), or 2*d/3 = 13.333 ms (CX26).
   In planar architectures this is corridor/setup service, not atom motion.
   Gate parallelism uses a chosen one-H-layer profile; neither it nor the
   routing budget is labeled as an author's stated machine specification. *)

type paper = {
  id : string;
  name : string;
  workload : string;
  checks : int;
  cycle_us : float;
  bytes_per_unit : float;
  bandwidth_unit : string;
  bandwidth_ticks : float list;
  gate_scale : float;
  gate_unit : string;
  gate_ticks : float list;
  route_budget : float;
  route_unit : string;
  route_ticks : float list;
  decoder_scale : float;
  decoder_unit : string;
  decoder_ticks : float list;
}

let positive name value =
  if (not (Float.is_finite value)) || value <= 0. then invalid_arg (name ^ " must be positive and finite")

let supply_gap ~required ~supplied =
  positive "required supply" required;
  positive "installed supply" supplied;
  max 1. (required /. supplied)

let latency_gap ~budget ~latency =
  positive "latency budget" budget;
  positive "service latency" latency;
  max 1. (latency /. budget)

let syndrome_bits_per_s p =
  positive "QEC cycle" p.cycle_us;
  if p.checks <= 0 then invalid_arg "checks must be positive";
  float_of_int p.checks *. 1e6 /. p.cycle_us

let bandwidth_reference p = syndrome_bits_per_s p /. 8. /. p.bytes_per_unit

(* One X-ancilla Hadamard layer contains checks/2 gates for the balanced
   CSS workloads here. The conditional primitive profile allocates 2.5% of
   a native cycle to this layer (25 ns/1 us; 25 us/1 ms). A smaller integer
   gate limit serializes only this layer, not the rest of the cycle.
   This chosen profile is not a published hardware concurrency limit. *)
let gate_layer_fraction = 0.025

let gate_layer_gap ~required ~capacity =
  positive "gate demand" required;
  positive "gate capacity" capacity;
  if capacity < 1. then invalid_arg "gate capacity must allow one gate";
  let waves = ceil (required /. floor capacity) in
  1. +. (gate_layer_fraction *. (max 1. waves -. 1.))

let gate_reference p = float_of_int p.checks /. 2. /. p.gate_scale
let decoder_reference p = syndrome_bits_per_s p /. p.decoder_scale

let papers =
  [
    {
      id = "GE21";
      name = "Gidney-Ekera 2021";
      workload = "12,276 surface-code tiles | d = 27 | 1 us cycle";
      checks = 12_276 * ((27 * 27) - 1);
      cycle_us = 1.;
      bytes_per_unit = 1e12;
      bandwidth_unit = "TB/s";
      bandwidth_ticks = [ 0.125; 0.5; 1.; 2.; 4. ];
      gate_scale = 1e6;
      gate_unit = "M gates";
      gate_ticks = [ 0.005; 0.05; 0.5; 5. ];
      route_budget = 27.;
      route_unit = "us";
      route_ticks = [ 3.375; 13.5; 54.; 216. ];
      decoder_scale = 1e12;
      decoder_unit = "Tcheck/s";
      decoder_ticks = [ 0.5; 2.; 8.; 32. ];
    };
    {
      id = "G25";
      name = "Gidney 2025";
      workload = "257 hot/compute tiles | d = 25 | cold storage excluded";
      checks = (131 + (7 * 18)) * ((25 * 25) - 1);
      cycle_us = 1.;
      bytes_per_unit = 1e9;
      bandwidth_unit = "GB/s";
      bandwidth_ticks = [ 1.25; 5.; 20.; 80. ];
      gate_scale = 1e3;
      gate_unit = "k gates";
      gate_ticks = [ 0.1; 1.; 10.; 100. ];
      route_budget = 25.;
      route_unit = "us";
      route_ticks = [ 3.125; 12.5; 50.; 200. ];
      decoder_scale = 1e9;
      decoder_unit = "Gcheck/s";
      decoder_ticks = [ 10.; 40.; 160.; 640. ];
    };
    {
      id = "CX26";
      name = "Cain-Xu et al. 2026";
      workload = "10 processor blocks | 1,400 logicals | nominal d = 20";
      checks = 10 * 990;
      cycle_us = 1_000.;
      bytes_per_unit = 1e6;
      bandwidth_unit = "MB/s";
      bandwidth_ticks = [ 0.08; 0.32; 1.25; 5. ];
      gate_scale = 1e3;
      gate_unit = "k gates";
      gate_ticks = [ 0.01; 0.1; 1.; 10. ];
      route_budget = 40. /. 3.;
      route_unit = "ms";
      route_ticks = [ 1.666666666667; 6.666666666667; 26.666666666667; 106.666666666667 ];
      decoder_scale = 1e6;
      decoder_unit = "Mcheck/s";
      decoder_ticks = [ 0.625; 2.5; 10.; 40. ];
    };
  ]

let x_values ~reference ~latency ~selected =
  let first, last = if latency then (-96, 128) else (-128, 64) in
  let dense =
    List.init (last - first + 1) (fun i -> reference *. (2. ** (float_of_int (first + i) /. 32.)))
  in
  List.sort_uniq Float.compare ((reference :: selected) @ dense)

(* Appendix F of Cain-Xu et al., arXiv:2603.28627v1, is an abstract
   distillation/parallel-PPM contract, not an executable surgery construction.
   Keep its replay in this conditional-model home, separate from the VM.
   Source: Library/2603.28627/source/main.tex:758-780.

   The paper gives approximately 4 log2(n) layers but not their widths or a
   controlled QCLA circuit. The profile below is explicitly reconstructed
   from Draper et al., Library/quant-ph.0406142/source/log-adder.tex:395-447,
   647-655, with P(t+1)||G(t) and inverse-P(t+1)||C(t). It is not a trace
   supplied by Cain-Xu. The same-profile controlled case is a declared
   author-contract approximation; the masked case is a separate refinement. *)
module Cain_xu_replay = struct
  type timing = { parallelism : int; injection_batches : int; distance : int; cycle_ms : float }

  type batch_result = {
    toffolis : int;
    logical_layers : int;
    factory_batches : int;
    consumption_steps : int;
    deferred_steps : int;
    final_flush_layers : int;
    ppm_layers : int;
    unused_states : int;
    distillation_cycles : float;
    ppm_cycles : float;
    total_cycles : float;
    seconds : float;
  }

  let positive_int name x = if x <= 0 then invalid_arg (name ^ " must be positive")

  (* Integer logarithm avoids near-power rounding in the P/G/C counts. *)
  let log2_floor n =
    positive_int "logarithm argument" n;
    let rec loop x k = if x < 2 then k else loop (x / 2) (k + 1) in
    loop n 0

  let adder_width n =
    if n < 4 || n land (n - 1) <> 0 then invalid_arg "Draper replay requires a power-of-two width >= 4"

  let draper_modular_profile n =
    adder_width n;
    let m = n - 1 in
    let levels = log2_floor m in
    let p t = if t >= 1 && t < levels then (m / (1 lsl t)) - 1 else 0 in
    let g t = m / (1 lsl t) in
    let c t = (m - (1 lsl (t - 1))) / (1 lsl t) in
    let cmax = log2_floor (2 * m / 3) in
    let carry =
      [ p 1 ]
      @ List.init levels (fun i ->
            let t = i + 1 in
            g t + p (t + 1))
      @ List.init cmax (fun i ->
            let t = cmax - i in
            c t + p (t + 1))
      @ [ p 1 ]
      |> List.filter (fun w -> w > 0)
    in
    [ m ] @ carry @ List.rev carry @ [ m ]

  let masked_control_profile n = [ n ] @ draper_modular_profile n @ [ n ]

  let replay timing widths =
    positive_int "parallelism" timing.parallelism;
    positive_int "injection batches" timing.injection_batches;
    positive_int "distance" timing.distance;
    positive "cycle milliseconds" timing.cycle_ms;
    List.iter (positive_int "logical layer width") widths;
    let stock = ref 0
    and batches = ref 0
    and steps = ref 0
    and deferred = ref 0
    and ppms = ref 0
    and pending = ref false in
    List.iter
      (fun width ->
        let remaining = ref width in
        while !remaining > 0 do
          if !stock = 0 then (
            incr batches;
            stock := timing.parallelism);
          let consumed = min !stock !remaining in
          stock := !stock - consumed;
          remaining := !remaining - consumed;
          incr steps;
          (* The threshold concerns the original logical layer, not a small
           last chunk of a wide layer. A delayed layer still teleports in
           one PPM round. Its two fixup rounds merge with the next wide
           layer's fixups. The paper leaves exactly five unspecified;
           conservatively perform its fixups immediately. *)
          if width < 5 then (
            incr deferred;
            incr ppms;
            pending := true)
          else (
            ppms := !ppms + 3;
            pending := false)
        done)
      widths;
    (* Returning an adder cannot silently discard outstanding fixups. *)
    let flush = if !pending then 2 else 0 in
    let ppm_layers = !ppms + flush in
    let distillation_cycles = float_of_int !batches *. 120. *. float_of_int timing.injection_batches in
    let ppm_cycles = float_of_int ppm_layers *. 2. *. float_of_int timing.distance /. 3. in
    let total_cycles = distillation_cycles +. ppm_cycles in
    {
      toffolis = List.fold_left ( + ) 0 widths;
      logical_layers = List.length widths;
      factory_batches = !batches;
      consumption_steps = !steps;
      deferred_steps = !deferred;
      final_flush_layers = flush;
      ppm_layers;
      unused_states = !stock;
      distillation_cycles;
      ppm_cycles;
      total_cycles;
      seconds = total_cycles *. timing.cycle_ms /. 1000.;
    }

  type space_result = {
    processor_rate : float;
    factory_rate : float;
    qcla_ancillas : int;
    processor_logicals : int;
    processor_footprint : float;
    one_factory_footprint : float;
    cultivation_footprint : float;
    distillation_footprint : float;
    consumption_footprint : float;
    physical_qubits : float;
  }

  let space ~n ~original_logicals ~parallelism ~injection_batches ~gamma =
    adder_width n;
    positive_int "original logicals" original_logicals;
    positive_int "parallelism" parallelism;
    positive_int "injection batches" injection_batches;
    positive "surgery ancilla ratio" gamma;
    let processor_rate = if parallelism < 600 then 0.2 else 0.3 in
    let factory_rate = if parallelism < 100 then 0.04 else processor_rate in
    (* Continuous rates are the paper's abstraction. Relax the one-basis
       floor together with the unspecified code-block rounding; fractional
       data counts do not define an integer stabilizer code. *)
    let footprint logicals rate =
      let data = float_of_int logicals /. rate in
      data +. ((data -. float_of_int logicals) /. 2.)
    in
    let qcla_ancillas = n - (2 * log2_floor n) in
    let processor_logicals = original_logicals + qcla_ancillas in
    let processor_footprint = footprint processor_logicals processor_rate in
    let one_factory_footprint = footprint parallelism factory_rate in
    let cultivation_footprint = 73. *. float_of_int parallelism /. float_of_int injection_batches in
    let distillation_footprint = (5. *. one_factory_footprint) +. cultivation_footprint in
    let consumption_footprint =
      (3. *. one_factory_footprint) +. (gamma *. 6. *. float_of_int parallelism /. processor_rate)
    in
    {
      processor_rate;
      factory_rate;
      qcla_ancillas;
      processor_logicals;
      processor_footprint;
      one_factory_footprint;
      cultivation_footprint;
      distillation_footprint;
      consumption_footprint;
      physical_qubits = processor_footprint +. max distillation_footprint consumption_footprint;
    }

  (* This is the authors' cross-circuit speedup proxy. The 10*tau serial
     baseline is from their Gidney-2025 expected-factoring mix (Appendix E,
     Eq. 24; its Toffoli count already includes shots), whereas
     Appendix F uses full-key-width adders associated with Gidney-Ekera.
     Neither a GE workload schedule nor an end-to-end success claim follows. *)
  let proxy_days ~n ~baseline_toffolis timing uncontrolled controlled =
    adder_width n;
    positive "baseline Toffolis" baseline_toffolis;
    let tau = 2. *. float_of_int timing.distance /. 3. in
    let u = replay timing uncontrolled and c = replay timing controlled in
    positive "uncontrolled cycles" u.total_cycles;
    positive "controlled cycles" c.total_cycles;
    let speedup =
      ((25. *. float_of_int n *. tau /. u.total_cycles) +. (30. *. float_of_int n *. tau /. c.total_cycles))
      /. 2.
    in
    let baseline_days = baseline_toffolis *. 10. *. tau *. timing.cycle_ms /. 1000. /. 86400. in
    (baseline_days, speedup, baseline_days /. speedup)
end
