(* Writes the replay of arXiv:2610.37839v1 (`alicebob_model.ml`) for RSA-2048 as JSON: the
   operation rows, the counts, and the estimate on both architectures at the distances and noise
   levels the paper tabulates.

   usage: export_alicebob OUTPUT.json *)

open Alicebob_model

let num n = `Int n
let real x = if Float.is_finite x then `Float (Float.of_string (Printf.sprintf "%.6g" x)) else `Null

let op_json = function
  | Adder m -> `Assoc [ ("kind", `String "adder"); ("size", num m) ]
  | Lookup (w, m) -> `Assoc [ ("kind", `String "lookup"); ("address", num w); ("target", num m) ]
  | Phaseup w -> `Assoc [ ("kind", `String "phaseup"); ("address", num w) ]

let slice_json ~t_surg ~t_cad s =
  `Assoc
    [
      ("subroutine", `String s.subroutine);
      ("operation", `String s.operation);
      ("op", op_json s.op);
      ("calls", num s.calls);
      ("applied_half_of_the_time", `Bool s.halved);
      ("toffoli_per_call", num (toffoli s.op));
      ("i_states_per_call", num (i_states ~adder_buffers ~lookup_buffers s.op));
      ("storage_columns", num s.storage);
      ("storage_columns_symbolic", num s.storage_symbolic);
      ("active_columns_repetition", num (active_columns s.op));
      ("buffer_positions_ldpc", num (buffer_positions s.op));
      ("cycles_per_call", num (duration ~t_surg ~t_cad s.op));
      ("cycles", num (s.calls * duration ~t_surg ~t_cad s.op));
    ]

let estimate_json (e : estimate) =
  `Assoc
    [
      ("physical_qubits", num e.physical_qubits);
      ("surgery_cycles", num e.t_surg);
      ("cadence_cycles", num e.t_cad);
      ("adder_buffers_needed", num e.adder_buffers_needed);
      ( "factories",
        `Assoc
          [
            ("ccx", num e.fac.n_ccx);
            ("i", num e.fac.n_i);
            ("columns", num e.fac.l_fac);
            ("qubits", num e.fac.n_fac);
          ] );
      ("global_routing_qubits", num e.gamma_global);
      ( "cycles",
        `Assoc
          [
            ("adders", num e.t_adders);
            ("lookups", num e.t_lookups);
            ("phaseups", num e.t_phaseups);
            ("z_measurements", num e.t_measurements);
            ("moves_within_subroutines", num e.t_moves);
            ("parity_cnot_and_preparation", num e.t_other);
            ("shot", num e.t_shot);
          ] );
      ("hours_per_shot", real e.hours_per_shot);
      ("effective_logical_volume", `Assoc [ ("repetition", real e.volume_rep); ("ldpc", real e.volume_ldpc) ]);
      ("logical_error_per_cycle", `Assoc [ ("repetition", real e.p_rep); ("ldpc", real e.p_ldpc) ]);
      ( "failure_per_shot",
        `Assoc
          [
            ("repetition_codes", real e.eps_rep);
            ("ldpc_layer", real e.eps_ldpc);
            ("logical", real e.eps_logical);
            ("ccx_factory", real e.failure.eps_ccx);
            ("i_factories", real e.failure.eps_i);
            ("total", real e.eps);
          ] );
      ("expected_shots", real e.shots);
      ("expected_days", real e.days);
    ]

let bit_flip_json e =
  let q, p, years, photons = bit_flip e in
  `Assoc
    [
      ("qubit_cycles", real q);
      ("max_bit_flip_probability", real p);
      ("min_bit_flip_time_years", real years);
      ("min_photon_number", real photons);
    ]

let noise_name = function Pz_1e3 -> "p_Z=1e-3" | Pz_5e4 -> "p_Z=5e-4"

let () =
  if Array.length Sys.argv <> 2 then (
    prerr_endline "usage: export_alicebob OUTPUT.json";
    exit 2);
  let i = rsa_2048 in
  let c = counts i and o = other i and y = rep_layout i in
  let both f = `Assoc (List.map (fun nz -> (noise_name nz, f nz)) [ Pz_5e4; Pz_1e3 ]) in
  let repetition_json nz =
    `Assoc (List.map (fun d -> (Printf.sprintf "d=%d" d, estimate_json (repetition i nz ~d))) [ 13; 15; 17 ])
  in
  let pairs =
    List.concat_map (fun dr -> List.map (fun dl -> (dr, dl)) [ 12; 16; 22 ]) [ 11; 13; 15; 17; 19 ]
  in
  let ldpc_json nz =
    `Assoc
      (List.map
         (fun (dr, dl) ->
           let _, e, _, _ = ldpc i nz ~d_rep:dr ~d_ldpc:dl in
           (Printf.sprintf "(%d,%d)" dr dl, estimate_json e))
         pairs)
  in
  let selected_rep nz =
    match select (List.map (fun d -> (d, repetition i nz ~d)) [ 11; 13; 15; 17 ]) with
    | Some (d, _) -> num d
    | None -> `Null
  in
  let selected_ldpc nz =
    match
      select
        (List.map
           (fun (dr, dl) ->
             let _, e, _, _ = ldpc i nz ~d_rep:dr ~d_ldpc:dl in
             ((dr, dl), e))
           pairs)
    with
    | Some ((dr, dl), _) -> `List [ num dr; num dl ]
    | None -> `Null
  in
  let lay, head, transit, qft = ldpc i Pz_5e4 ~d_rep:13 ~d_ldpc:16 in
  let _, small, _, _ = ldpc ~ccx:ccx_second i Pz_5e4 ~d_rep:13 ~d_ldpc:16 in
  let r15 = repetition i Pz_5e4 ~d:15 in
  let evidence =
    `Assoc
      [
        ("source", `String "https://arxiv.org/abs/2610.37839v1");
        ("evidence_kind", `String "author-model replay; not a compiled schedule or VM admission");
        ( "instance",
          `Assoc
            [
              ("n", num i.n);
              ("s", num i.s);
              ("n_e", num i.n_e);
              ("primes", num i.primes);
              ("ell", num i.ell);
              ("kappa", num i.kappa);
              ("w1", num i.w1);
              ("w3", num i.w3);
              ("w4", num i.w4);
            ] );
        ("logical_qubits", num (logical_qubits i));
        ( "counts_per_shot",
          `Assoc
            [
              ( "toffoli",
                `Assoc
                  [
                    ("adders", num c.toffoli_adders);
                    ("lookups", num c.toffoli_lookups);
                    ("phaseups", num c.toffoli_phaseups);
                    ("total", num c.toffoli_total);
                    ("with_every_phase_correction", num (toffoli_every_correction i));
                  ] );
              ( "i_states",
                `Assoc
                  [
                    ("adders", num c.i_adders);
                    ("lookups", num c.i_lookups);
                    ("phaseups", num c.i_phaseups);
                    ("total", num c.i_total);
                    ("catalyst_seeds", num c.i_seeds);
                  ] );
              ("parity_cnot_gates", num o.n_pcx);
              ("z_measurements", num o.n_mz);
              ("plus_preparations", num o.n_prep);
            ] );
        ( "operations_ldpc_13_16",
          `List (List.map (slice_json ~t_surg:head.t_surg ~t_cad:head.t_cad) (slices i)) );
        ( "repetition_cat",
          `Assoc
            [
              ( "layout",
                `Assoc
                  [
                    ("l_comp", num y.l_comp);
                    ("l_mem", num y.l_mem);
                    ("l_buf", num y.l_buf);
                    ("l_tot", num y.l_tot);
                    ("l_exp_1", num y.l_exp1);
                    ("peak_columns", num (rep_peak_columns i));
                  ] );
              ("estimates", both repetition_json);
              ("selected_distance", both selected_rep);
              ("bit_flips_d15", bit_flip_json r15);
            ] );
        ( "ldpc_cat",
          `Assoc
            [
              ( "layout_13_16",
                `Assoc
                  [
                    ("width", num lay.width);
                    ("n", num lay.n_l);
                    ("k", num lay.k_l);
                    ("ldpc_layer_qubits", num lay.gamma_ldpc);
                    ("address_routing", num lay.gamma_addr);
                    ("work_routing", num lay.gamma_work);
                    ("factory_routing", num lay.factory_routing);
                    ("transform_zone", num lay.gamma_qft);
                  ] );
              ("estimates", both ldpc_json);
              ("selected_distances", both selected_ldpc);
              ( "left_out_of_the_shot_13_16",
                `Assoc
                  [ ("moves_between_subroutines_cycles", num transit); ("final_transform_cycles", num qft) ]
              );
              ("space_efficient_13_16", estimate_json small);
              ("bit_flips_13_16", bit_flip_json head);
            ] );
      ]
  in
  Yojson.Safe.to_file Sys.argv.(1) evidence;
  Printf.printf "Toffoli per shot: %d; |i> states per shot: %d; logical qubits: %d\n" c.toffoli_total
    c.i_total (logical_qubits i);
  Printf.printf "repetition-cat d=15: %d qubits, %d cycles per shot, %.2f days\n" r15.physical_qubits
    r15.t_shot r15.days;
  Printf.printf "LDPC-cat (13,16): %d qubits, %d cycles per shot, %.2f days\n" head.physical_qubits
    head.t_shot head.days;
  Printf.printf "Wrote the replay of arXiv:2610.37839 to %s\n" Sys.argv.(1)
