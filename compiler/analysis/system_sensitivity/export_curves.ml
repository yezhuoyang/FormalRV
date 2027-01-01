(* Export only conditional model inputs and curves; no VM result is asserted. *)
open Service_model

let str s = Printf.sprintf "%S" s
let num f = Printf.sprintf "%.15g" f
let array f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let field key value = str key ^ ":" ^ value
let obj fields = "{" ^ String.concat "," (List.map (fun (k, v) -> field k v) fields) ^ "}"

type axis = Gates | Bandwidth | Routing | Decoder

let panel p axis =
  let reference, selected, parameter, title, xlabel, unit, kind, note, latency =
    match axis with
    | Gates ->
        let d = gate_reference p in
        ( d,
          p.gate_ticks,
          "gates",
          "1q gate parallelism",
          "Max parallel 1q gates",
          p.gate_unit,
          "conditional",
          Printf.sprintf "Conditional H layer\n%.3g %s" d p.gate_unit,
          false )
    | Bandwidth ->
        let d = bandwidth_reference p in
        ( d,
          p.bandwidth_ticks,
          "bandwidth",
          "Classical data bandwidth",
          "Syndrome bandwidth",
          p.bandwidth_unit,
          "implicit",
          Printf.sprintf "Paper implicitly\nrequires >= %.3g %s" d p.bandwidth_unit,
          false )
    | Routing ->
        ( p.route_budget,
          p.route_ticks,
          "routing",
          "Qubit routing latency",
          "Virtual route latency",
          p.route_unit,
          "conditional",
          Printf.sprintf "Not stated in paper\nscenario: %.3g %s" p.route_budget p.route_unit,
          true )
    | Decoder ->
        let d = decoder_reference p in
        ( d,
          p.decoder_ticks,
          "decoder",
          "Decoder service",
          "Aggregate throughput",
          p.decoder_unit,
          "implicit",
          Printf.sprintf "Paper implicitly\nrequires >= %.3g %s" d p.decoder_unit,
          false )
  in
  let gap x =
    match axis with
    | Gates -> gate_layer_gap ~required:(float_of_int p.checks /. 2.) ~capacity:(x *. p.gate_scale)
    | Routing -> latency_gap ~budget:reference ~latency:x
    | Bandwidth | Decoder -> supply_gap ~required:reference ~supplied:x
  in
  let xs =
    if axis = Gates then
      let lo = log (List.hd selected) and hi = log (List.hd (List.rev selected) *. 2.) in
      (reference :: selected) @ List.init 321 (fun i -> exp (lo +. ((hi -. lo) *. float_of_int i /. 320.)))
      |> List.sort_uniq Float.compare
    else x_values ~reference ~latency ~selected
  in
  let point x =
    obj
      [
        ("x", num x);
        ("gap", num (gap x));
        ("selected", string_of_bool (List.mem x selected));
        ("gap_label", str (Printf.sprintf "%.3g" (gap x)));
      ]
  in
  let xmin =
    if axis = Gates then 0.97 *. List.hd selected
    else 0.97 *. min (List.hd selected) (reference /. if latency then 8. else 16.)
  in
  let xmax =
    if axis = Gates then 1.03 *. List.hd (List.rev selected) *. 2.
    else 1.03 *. max (List.hd (List.rev selected)) (reference *. if latency then 16. else 4.)
  in
  obj
    [
      ("parameter", str parameter);
      ("title", str title);
      ("xlabel", str xlabel);
      ("unit", str unit);
      ("reference", num reference);
      ("reference_kind", str kind);
      ("reference_note", str note);
      ("latency", string_of_bool latency);
      ("xmin", num xmin);
      ("xmax", num xmax);
      ("ticks", array num selected);
      ("points", array point xs);
    ]

let paper p =
  obj
    [
      ("id", str p.id);
      ("name", str p.name);
      ("workload", str p.workload);
      ("checks_per_cycle", string_of_int p.checks);
      ("cycle_us", num p.cycle_us);
      ("panels", array (panel p) [ Gates; Bandwidth; Routing; Decoder ]);
    ]

let cain_xu_replay () =
  let open Cain_xu_replay in
  let n = 2048 and original_logicals = 6144 and baseline_toffolis = 6.5e9 in
  let timing = { parallelism = 1160; injection_batches = 2; distance = 20; cycle_ms = 1. } in
  let profile = draper_modular_profile n in
  let batch_json widths =
    let r = replay timing widths in
    obj
      [
        ("widths", array string_of_int widths);
        ("toffolis", string_of_int r.toffolis);
        ("logical_layers", string_of_int r.logical_layers);
        ("factory_batches", string_of_int r.factory_batches);
        ("consumption_steps", string_of_int r.consumption_steps);
        ("deferred_steps", string_of_int r.deferred_steps);
        ("final_flush_layers", string_of_int r.final_flush_layers);
        ("ppm_layers", string_of_int r.ppm_layers);
        ("unused_ccz_states", string_of_int r.unused_states);
        ("distillation_cycles", num r.distillation_cycles);
        ("ppm_cycles", num r.ppm_cycles);
        ("total_cycles", num r.total_cycles);
        ("seconds", num r.seconds);
      ]
  in
  let scenario id note controlled =
    let baseline_days, speedup, days = proxy_days ~n ~baseline_toffolis timing profile controlled in
    obj
      [
        ("id", str id);
        ("qualification", str note);
        ("controlled", batch_json controlled);
        ("baseline_days", num baseline_days);
        ("mean_adder_speedup", num speedup);
        ("proxy_days", num days);
      ]
  in
  let space_json ~control_ancillas gamma =
    let r =
      space ~n
        ~original_logicals:(original_logicals + control_ancillas)
        ~parallelism:timing.parallelism ~injection_batches:timing.injection_batches ~gamma
    in
    obj
      [
        ("gamma", num gamma);
        ("additional_control_ancillas", string_of_int control_ancillas);
        ("processor_rate", num r.processor_rate);
        ("factory_rate", num r.factory_rate);
        ("qcla_ancillas", string_of_int r.qcla_ancillas);
        ("processor_logicals", string_of_int r.processor_logicals);
        ("processor_footprint", num r.processor_footprint);
        ("one_factory_footprint", num r.one_factory_footprint);
        ("cultivation_footprint", num r.cultivation_footprint);
        ("distillation_footprint", num r.distillation_footprint);
        ("consumption_footprint", num r.consumption_footprint);
        ("physical_qubits", num r.physical_qubits);
      ]
  in
  obj
    [
      ("model", str "cain-xu-appendix-f-contract-v1");
      ( "qualification",
        str
          "Conditional author-abstraction replay with reconstructed QCLA profiles. Not a compiled \
           whole-paper schedule, VM verdict, verified parallel-surgery construction, or success probability. \
           No published runtime or physical-qubit headline is an estimator input." );
      ( "sources",
        array str
          [
            "Cain-Xu et al., arXiv:2603.28627v1, Appendix F; Library/2603.28627/source/main.tex:758-780";
            "Draper et al., quant-ph/0406142, Sections 3-4; \
             Library/quant-ph.0406142/source/log-adder.tex:395-447,647-655";
            "Masked controlled completion: FormalRV/Shor/Program/QCLA.lean:363-374 at e4d8062db; fanout, \
             mask, uncontrolled addition, unmask, unfanout; applied here to the reconstructed modulo-adder \
             profile";
            "Cain-Xu Fig. 3 and Appendix E Eq. 24; Gidney 2025 Table 5 \
             (https://arxiv.org/html/2505.15917v1#S3.T5): approximately 6.5e9 expected Toffolis per \
             factoring, already including expected shots; Appendix F applies an adder speedup proxy to this \
             balanced baseline";
            "Cain-Xu Fig. 3 time-efficient RSA logical count approximated as 3*2048=6144; block-rounding and \
             figure precision are not specified";
          ] );
      ( "inputs",
        obj
          [
            ("adder_bits", string_of_int n);
            ("parallelism", string_of_int timing.parallelism);
            ("injection_batches", string_of_int timing.injection_batches);
            ("distance", string_of_int timing.distance);
            ("cycle_ms", num timing.cycle_ms);
            ("original_logicals_approx", string_of_int original_logicals);
            ("baseline_toffolis_approx", num baseline_toffolis);
            ("baseline_scope", str "expected factoring; shot repetitions already included");
            ("baseline_cycles_per_toffoli", num (10. *. 2. *. float_of_int timing.distance /. 3.));
            ("distillation_cycles_per_batch", num (120. *. float_of_int timing.injection_batches));
            ("ppm_cycles_per_layer", num (2. *. float_of_int timing.distance /. 3.));
          ] );
      ( "interpretations",
        array str
          [
            "QCLA widths are reconstructed from Draper P/G/C overlap, not supplied by Cain-Xu. The exact \
             modulo-2048 profile has 46 Toffoli layers, versus the paper's approximate 44.";
            "A factory reservoir is retained across logical layers; refill occurs only when empty and more \
             gates remain. Distillation and consumption are sequential. Each standalone adder benchmark \
             starts with empty stock; leftover states are not carried between separate adder benchmarks.";
            "Layers narrower than five defer the two fixup PPM layers but retain one teleportation PPM layer \
             per consumption step. Exactly five is unspecified in the source and uses immediate fixups. \
             Outstanding final fixups are flushed.";
            "The baseline is a cross-circuit author proxy: Gidney-2025 expected-factoring workload time \
             divided by the mean of full-width uncontrolled and controlled adder speedups. Expected shots \
             are already included. It is not a Gidney-Ekera scheduled workload.";
            "Space uses continuous encoding rates and one-basis stabilizer footprints, relaxing the \
             stabilizer floor and unspecified block rounding. Resource-zone peak is max(5 factory \
             blocks+cultivation, 3 factory blocks+gamma*6P/r), reusing freed qubits.";
            "The masked controlled completion has a separate space sweep with 2n additional logical \
             ancillas; its runtime must not be paired with the equal-profile footprint. Fanout/unfanout adds \
             logarithmic Clifford depth beyond the paper's six-CNOT-layer rationale; it is treated as free \
             here. This is a Toffoli-profile completion under a zero-cost-Clifford contract, not a fully \
             costed controlled circuit.";
          ] );
      ("uncontrolled", batch_json profile);
      ( "runtime_scenarios",
        array
          (fun x -> x)
          [
            scenario "equal-profile-proxy"
              "Approximate author contract: controlled and uncontrolled adders share the reconstructed \
               uncontrolled profile; controlled correctness is not established by this assumption."
              profile;
            scenario "masked-control-sensitivity"
              "Separately reconstructed controlled Toffoli-profile completion: parallel mask/unmask layers \
               of n Toffolis surround the uncontrolled adder, adding 2n ancillas. Clifford fanout/unfanout \
               is free in this runtime sensitivity; this is not the author's specified circuit or a fully \
               costed controlled circuit."
              (masked_control_profile n);
          ] );
      ("space_scenarios", array (space_json ~control_ancillas:0) [ 1.; 2.; 3. ]);
      ("masked_control_space_scenarios", array (space_json ~control_ancillas:(2 * n)) [ 1.; 2.; 3. ]);
    ]

let () =
  let output, payload =
    if Array.length Sys.argv = 3 && Sys.argv.(1) = "--cain-xu-replay" then (Sys.argv.(2), cain_xu_replay ())
    else if Array.length Sys.argv = 2 then
      ( Sys.argv.(1),
        obj
          [
            ("model", str "conditional-service-v2");
            ("qualification", str "Modeled gaps only; not verified VM runtimes or schedule lower bounds.");
            ( "formula",
              str
                "G_B=G_decoder=max(1,D/S); G_route=max(1,L/L0); G_gate=1+0.025*(max(1,ceil(H/floor(P)))-1); \
                 T_model=T_paper*G" );
            ("papers", array paper papers);
          ] )
    else invalid_arg "usage: export_curves [--cain-xu-replay] OUTPUT.json"
  in
  let ch = open_out_bin output in
  output_string ch (payload ^ "\n");
  close_out ch
