open Jacinto_model

let num n = `Int n
let real x = if Float.is_finite x then `Float (Float.of_string (Printf.sprintf "%.12g" x)) else `Null
let days s = s /. 86400.

let dh s =
  let x = days s in
  let whole = int_of_float x in
  let hours = int_of_float (Float.round ((x -. float_of_int whole) *. 24.)) in
  let whole, hours = if hours = 24 then (whole + 1, 0) else (whole, hours) in
  Printf.sprintf "%d d %d h" whole hours

(** `tab:resource` as published. *)
let published =
  [
    ("monolithic", (35, 4, 32040090, "1", 32040090, "20 d 9 h"));
    ("pBell=0", (35, 1, 89781, "377+2", 34018414, "20 d 13 h"));
    ("pBell=0.02", (35, 1, 89781, "377+2", 34018414, "21 d 12 h"));
    ("pBell=0.03", (39, 1, 91917, "460+2", 42455161, "25 d 20 h"));
    ("pBell=0.04", (47, 3, 91389, "690+2", 63218103, "30 d 13 h"));
  ]

let row (name, mono, pb) b =
  let m = b.model in
  let out, _, _, _, _, _ = factories.(b.fidx) in
  ( name,
    `Assoc
      [
        ("d", num m.d);
        ("factory", num (b.fidx + 1));
        ("factory_p_out", real out);
        ("w_e", num m.we);
        ("w_m", num m.wm);
        ("c_pad", num m.c);
        ("logical_qubits", num m.logical);
        ("logical_per_processor", num (if mono then m.logical else int_of_float (2. *. m.ny)));
        ("processors", num m.nprocs);
        ( "qubits_per_processor",
          real (if mono then m.qubits else float_of_int (n_phys_proc (int_of_float m.ny) m.d)) );
        ("total_qubits", real m.qubits);
        ("p_fail", real b.cost.p);
        ("duration_days", real (days b.cost.t));
        ("expected_days", real (days (exp_t b.cost)));
        ("duration", `String (dh b.cost.t));
        ("expected", `String (dh (exp_t b.cost)));
        ("idle_error_all_qubits_per_round", real m.idle_per_round);
        ("bell_fidelity", real (1. -. (0.8 *. pb)));
        ("bell_pairs_per_cycle_per_link", if mono then `Null else num (2 * m.d));
        ("lookup_add_steps", real (steps m));
      ] )

let () =
  let full = Array.exists (( = ) "--full") Sys.argv in
  let out =
    match List.filter (fun a -> a <> "--full") (List.tl (Array.to_list Sys.argv)) with
    | [ o ] -> o
    | _ ->
        prerr_endline "usage: export_jacinto [--full] OUTPUT.json";
        exit 2
  in
  let modes =
    List.map
      (fun mode ->
        ( (match mode with Author -> "author" | Exact -> "exact"),
          `Assoc (List.map (fun col -> row col (run_column ~full mode col)) columns) ))
      [ Author; Exact ]
  in
  let point = make Exact false 35 0 5 5 29 in
  let pcost = total point in
  let x = 2. *. a_reg *. ((1e-3 /. pth_reg) ** 18.) in
  let evidence =
    `Assoc
      [
        ("source", `String "https://arxiv.org/abs/2504.08891v2");
        ( "evidence_kind",
          `String
            "author-model replay (independent re-implementation); not a compiled program or VM admission" );
        ( "grid",
          `String
            (if full then "full author grid"
             else "restricted grid (w_e 3-8, w_m 3-7, c 20-35); --full for the authors' grid") );
        ( "published",
          `Assoc
            (List.map
               (fun (name, (d, f, qpp, procs, tot, dur)) ->
                 ( name,
                   `Assoc
                     [
                       ("d", num d);
                       ("factory", num f);
                       ("qubits_per_processor", num qpp);
                       ("processors", `String procs);
                       ("total_qubits", num tot);
                       ("duration", `String dur);
                     ] ))
               published) );
        ("modes", `Assoc modes);
        ( "published_point_exact",
          `Assoc
            [
              ("d", num 35);
              ("factory", num 1);
              ("c_pad", num 29);
              ("p_fail", real pcost.p);
              ("expected_days", real (days (exp_t pcost)));
              ("expected", `String (dh (exp_t pcost)));
            ] );
        ( "underflow",
          `Assoc
            [
              ("per_qubit_per_round_d35", real x);
              ("one_minus_x_equals_one_in_double", `Bool (1. -. x = 1.));
              ("author_arithmetic_all_qubits", real (1. -. ((1. -. x) ** 8283.)));
              ("exact_all_qubits", real (-.Float.expm1 (8283. *. Float.log1p (-.x))));
            ] );
      ]
  in
  Yojson.Safe.to_file out evidence;
  List.iter
    (fun (mode, cols) ->
      Printf.printf "[%s arithmetic]\n" mode;
      match cols with
      | `Assoc cols ->
          List.iter
            (fun (name, r) ->
              match r with
              | `Assoc r ->
                  let s k = Yojson.Safe.to_string (List.assoc k r) in
                  Printf.printf "  %-12s d=%s factory=%s c=%s procs=%s total=%s expected %s\n" name (s "d")
                    (s "factory") (s "c_pad") (s "processors") (s "total_qubits") (s "expected")
              | _ -> ())
            cols
      | _ -> ())
    modes;
  Printf.printf "Wrote Jacinto et al. replay to %s\n" out
