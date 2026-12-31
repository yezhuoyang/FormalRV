open Zhou_model

let num n = `Int n
let real x = if Float.is_finite x then `Float (Float.of_string (Printf.sprintf "%.12g" x)) else `Null

let source_json s =
  `Assoc
    [
      ("pieces", num s.pieces);
      ("piece_len", num s.piece_len);
      ("num_mults", num s.num_mults);
      ("num_win_mul", num s.num_win_mul);
      ("lookup_additions", num s.lookup_additions);
      ("toffoli_per_lookup_addition", num s.per_lookup_addition);
      ("toffoli_fold_pair", num s.fold_pair);
      ("toffoli_multiplications", num s.multiplications);
      ("toffoli_preparation", num s.preparation);
      ("toffoli_total", num s.total);
    ]

let estimator_json e =
  `Assoc
    [
      ("lookup_additions", num e.inner_loop_count);
      ("adder_toffoli_depth", num e.adder_depth);
      ("toffoli_total", real e.estimator_toffoli);
    ]

let printed_json (a, per, tot) =
  `Assoc
    [ ("lookup_additions", real a); ("toffoli_per_lookup_addition", real per); ("toffoli_total", real tot) ]

let budget_json b =
  `Assoc
    [
      ("ccz_count", real b.count);
      ("failure_at_stated_target", real b.failure_at_target);
      ("per_ccz_target_for_5pct", real b.target_for_budget);
      ("per_t_input_for_5pct", real b.t_input_for_budget);
    ]

let () =
  if Array.length Sys.argv <> 2 then (
    prerr_endline "usage: export_zhou OUTPUT.json";
    exit 2);
  let p = table_two in
  let s = source p and e = estimator p and pa, pper, ptot = printed p in
  let s3072 = source { p with n_e = 3072 } and e3072 = estimator { p with n_e = 3072 } in
  let d = 27 in
  let l = site_spacing in
  let eq6 alpha =
    let xc, ec = eq6_optimum ~printed:false alpha and xp, ep = eq6_optimum ~printed:true alpha in
    `Assoc
      [
        ( "corrected",
          `Assoc
            [
              ("x_at_minimum", real xc);
              ("se_rounds_per_cnot", real (1. /. xc));
              ("minimum_at_grid_edge", `Bool ec);
            ] );
        ("printed", `Assoc [ ("x_at_minimum", real xp); ("minimum_at_grid_edge", `Bool ep) ]);
      ]
  in
  let evidence =
    `Assoc
      [
        ("source", `String "https://arxiv.org/abs/2505.15907v1");
        ( "evidence_kind",
          `String "author-model replay and source-define evaluation; not a compiled schedule or VM admission"
        );
        ( "assumed",
          `Assoc
            [
              ( "n_e",
                `Assoc
                  [
                    ("value", num 3029);
                    ( "why",
                      `String
                        "Ekera-Hastad s = 1 with Delta = 20, as GE2021 and its estimator; the paper names \
                         the variant but not n_e (Sec. 3.2)" );
                  ] );
              ( "coset_padding",
                `Assoc
                  [
                    ("value", num 43);
                    ( "why",
                      `String
                        "equal to r_pad, as in GE2021 where one padding serves runways and coset; the paper \
                         states only r_pad" );
                  ] );
            ] );
        ( "counts",
          `Assoc
            [
              ("source_defines", source_json s);
              ("source_defines_n_e_3072", source_json s3072);
              ("ge_estimator", estimator_json e);
              ("ge_estimator_n_e_3072", estimator_json e3072);
              ("ge_printed_formulas", printed_json (pa, pper, ptot));
            ] );
        ( "ccz_budget",
          `Assoc
            [
              ("paper", budget_json (budget stated_ccz));
              ("stated_additions_adder_only", budget_json (budget (stated_lookup_additions *. 2. *. 2048.)));
              ("paper_formula", budget_json (budget ptot));
              ("estimator", budget_json (budget e.estimator_toffoli));
              ("source", budget_json (budget (float_of_int s.total)));
            ] );
        ( "runtime",
          `Assoc
            [
              ("paper_s", real (stated_lookup_additions *. (t_lookup +. t_add)));
              ("paper_days", real (stated_lookup_additions *. (t_lookup +. t_add) /. 86400.));
              ("adder_reaction_limited_s", real (float_of_int e.adder_depth *. reaction));
              ("lookup_reaction_limited_s", real (float_of_int (pow2 (p.w_exp + p.w_mul) - 1) *. reaction));
              ( "at_source_lookup_additions_days",
                real (float_of_int s.lookup_additions *. (t_lookup +. t_add) /. 86400.) );
            ] );
        ( "movement",
          `Assoc
            [
              ("acceleration_m_s2", real acceleration);
              ( "moves_us",
                `Assoc
                  (List.map
                     (fun (name, x) -> (name, real (move_time x *. 1e6)))
                     [
                       ("l", l);
                       ("sqrt2_l", sqrt 2. *. l);
                       ("d_l", float_of_int d *. l);
                       ("sqrt2_d_l", sqrt 2. *. float_of_int d *. l);
                       ("2_d_l", 2. *. float_of_int d *. l);
                     ]) );
            ] );
        ( "error_model",
          `Assoc
            [
              ( "effective_threshold",
                `Assoc
                  (List.map
                     (fun x -> (Printf.sprintf "x=%g" x, real (effective_threshold (1. /. 6.) x)))
                     [ 1.; 2.; 3. ]) );
              ( "p_L_cnot_d27",
                `Assoc
                  (List.map
                     (fun x -> (Printf.sprintf "x=%g" x, real (p_l_cnot (1. /. 6.) d x)))
                     [ 0.5; 1.; 2. ]) );
              ( "eq6_optimum",
                `Assoc
                  (List.map (fun a -> (Printf.sprintf "alpha=%.4f" a, eq6 a)) [ 1. /. 6.; 1. /. 3.; 0.5 ]) );
            ] );
      ]
  in
  Yojson.Safe.to_file Sys.argv.(1) evidence;
  Printf.printf "lookup-additions: paper %.3g | estimator %d | printed %.0f | source %d\n"
    stated_lookup_additions e.inner_loop_count pa s.lookup_additions;
  Printf.printf "Toffoli: paper %.3g | estimator %.4g | printed %.4g | source %d\n" stated_ccz
    e.estimator_toffoli ptot s.total;
  Printf.printf "Wrote Zhou et al. 2025 replay to %s\n" Sys.argv.(1)
