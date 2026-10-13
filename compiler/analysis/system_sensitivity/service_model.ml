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
  id : string; name : string; workload : string;
  checks : int; cycle_us : float; bytes_per_unit : float; bandwidth_unit : string;
  bandwidth_ticks : float list;
  gate_scale : float; gate_unit : string; gate_ticks : float list;
  route_budget : float; route_unit : string; route_ticks : float list;
  decoder_scale : float; decoder_unit : string; decoder_ticks : float list;
}

let positive name value =
  if not (Float.is_finite value) || value <= 0. then
    invalid_arg (name ^ " must be positive and finite")

let supply_gap ~required ~supplied =
  positive "required supply" required; positive "installed supply" supplied;
  max 1. (required /. supplied)

let latency_gap ~budget ~latency =
  positive "latency budget" budget; positive "service latency" latency;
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
  positive "gate demand" required; positive "gate capacity" capacity;
  if capacity < 1. then invalid_arg "gate capacity must allow one gate";
  let waves = ceil (required /. floor capacity) in
  1. +. gate_layer_fraction *. (max 1. waves -. 1.)

let gate_reference p = float_of_int p.checks /. 2. /. p.gate_scale
let decoder_reference p = syndrome_bits_per_s p /. p.decoder_scale

let papers = [
  { id="GE21"; name="Gidney-Ekera 2021";
    workload="12,276 surface-code tiles | d = 27 | 1 us cycle";
    checks=12_276 * (27*27 - 1); cycle_us=1.;
    bytes_per_unit=1e12; bandwidth_unit="TB/s";
    bandwidth_ticks=[0.125;0.5;1.;2.;4.];
    gate_scale=1e6; gate_unit="M gates"; gate_ticks=[0.005;0.05;0.5;5.];
    route_budget=27.; route_unit="us"; route_ticks=[3.375;13.5;54.;216.];
    decoder_scale=1e12; decoder_unit="Tcheck/s"; decoder_ticks=[0.5;2.;8.;32.] };
  { id="G25"; name="Gidney 2025";
    workload="257 hot/compute tiles | d = 25 | cold storage excluded";
    checks=(131 + 7*18) * (25*25 - 1); cycle_us=1.;
    bytes_per_unit=1e9; bandwidth_unit="GB/s";
    bandwidth_ticks=[1.25;5.;20.;80.];
    gate_scale=1e3; gate_unit="k gates"; gate_ticks=[0.1;1.;10.;100.];
    route_budget=25.; route_unit="us"; route_ticks=[3.125;12.5;50.;200.];
    decoder_scale=1e9; decoder_unit="Gcheck/s"; decoder_ticks=[10.;40.;160.;640.] };
  { id="CX26"; name="Cain-Xu et al. 2026";
    workload="10 processor blocks | 1,400 logicals | nominal d = 20";
    checks=10*990; cycle_us=1_000.;
    bytes_per_unit=1e6; bandwidth_unit="MB/s";
    bandwidth_ticks=[0.08;0.32;1.25;5.];
    gate_scale=1e3; gate_unit="k gates"; gate_ticks=[0.01;0.1;1.;10.];
    route_budget=40./.3.; route_unit="ms";
    route_ticks=[1.666666666667;6.666666666667;26.666666666667;106.666666666667];
    decoder_scale=1e6; decoder_unit="Mcheck/s"; decoder_ticks=[0.625;2.5;10.;40.] }
]

let x_values ~reference ~latency ~selected =
  let first,last = if latency then -96,128 else -128,64 in
  let dense = List.init (last-first+1)
    (fun i -> reference *. (2. ** (float_of_int (first+i) /. 32.))) in
  List.sort_uniq Float.compare (reference :: selected @ dense)
