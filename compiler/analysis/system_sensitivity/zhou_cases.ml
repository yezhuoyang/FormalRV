open Zhou_model

let require name condition = if not condition then failwith name

let () =
  let s = source table_two in
  (* The same defines at GE2021's own point give the |AutoCCZ> count of GE2021's stored VM
     verdict (FormalRV/Audit/GidneyEkera2021/Resource/Reports/PaperPoint/vm.json). *)
  let ge = source { n = 2048; w_exp = 5; w_mul = 5; r_sep = 1024; r_pad = 38; n_e = 3029 } in
  require "GE2021 transcription equals its VM verdict" (ge.total = 2714641288);
  require "Table II windows" (s.num_mults = 1010 && s.num_win_mul = 544 && s.pieces = 22);
  require "Table II lookup-additions" (s.lookup_additions = 1098880);
  require "Table II per lookup-addition" (s.per_lookup_addition = 6258 && s.fold_pair = 3696);
  require "Table II source Toffolis (Lean: zhou_toffoli_at_table_two)" (s.total = 6902206416);
  let e = estimator table_two in
  require "estimator lookup-additions" (e.inner_loop_count = 1056617);
  require "estimator adder depth is one runway piece" (e.adder_depth = 277);
  require "estimator Toffolis above the stated count" (e.estimator_toffoli > 6.59e9);
  let _, _, printed_total = printed table_two in
  require "printed accounting (Lean: printed_accounting_at_table_two)"
    (abs_float (printed_total -. (145016694784. /. 27.)) < 1.);
  require "stated target misses budget at the source count"
    ((budget (float_of_int s.total)).failure_at_target > 0.11);
  require "stated runtime" (abs_float ((1.07e6 *. 0.45) -. 481500.) < 1e-6);
  require "patch-width move is about 500 us" (abs_float (move_time (27. *. 12e-6) -. 485e-6) < 1e-6);
  let x, edge = eq6_optimum ~printed:false (1. /. 6.) in
  require "corrected Eq. (6) has an interior optimum near 0.2 SE rounds per CNOT"
    ((not edge) && abs_float ((1. /. x) -. 0.2) < 0.01);
  let _, edge_printed = eq6_optimum ~printed:true (1. /. 6.) in
  require "printed Eq. (6) has no interior optimum" edge_printed;
  print_endline "zhou_cases: all checks pass"
