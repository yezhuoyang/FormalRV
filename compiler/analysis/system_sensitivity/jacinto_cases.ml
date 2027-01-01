open Jacinto_model

let require name condition = if not condition then failwith name
let close a b = abs_float (a -. b) < 1e-6 *. abs_float b

let () =
  (* App. H and `tab:resource`: processor sizes and totals. *)
  require "published processor sizes"
    (n_phys_proc 11 35 = 89781 && n_phys_proc 9 39 = 91917 && n_phys_proc 6 47 = 91389);
  require "corrected processor size" (n_phys_proc 10 37 = 91501);
  (* The published distributed point, author arithmetic: layout and qubits replay exactly. *)
  let pt = make Author false 35 0 5 5 29 in
  require "379 processors of 89,781" (pt.nprocs = 379 && int_of_float pt.ny = 11);
  require "34,018,414 qubits" (close pt.qubits 34018414.);
  require "underflow: author idle term is exactly zero at d = 35" (pt.idle_per_round = 0.);
  let ex = make Exact false 35 0 5 5 29 in
  require "exact idle term at d = 35 is about 1.74e-13"
    (ex.idle_per_round > 1.7e-13 && ex.idle_per_round < 1.75e-13);
  require "p_Bell = 0 column, author arithmetic: 20 d 13 h"
    (abs_float ((exp_t (total pt) /. 86400.) -. 20.539) < 0.001);
  require "published point, exact arithmetic: expected about 27.9 days"
    (abs_float ((exp_t (total ex) /. 86400.) -. 27.90) < 0.01);
  let mono = make Author true 35 3 5 5 28 in
  require "monolithic 32,040,090 qubits" (close mono.qubits 32040090.);
  require "monolithic duration 20 d 9 h (unrescaled)"
    (abs_float (((total mono).t /. 86400.) -. 20.367) < 0.001);
  (* The exact-arithmetic optimum at p_Bell = 0 moves to d = 37 (restricted grid). *)
  let b = run_column Exact ("pBell=0", false, 0.) in
  require "exact optimum distance 37" (b.model.d = 37);
  require "exact optimum 416 processors" (b.model.nprocs = 416);
  require "exact optimum 38,053,573 qubits" (close b.model.qubits 38053573.);
  print_endline "jacinto_cases: all checks pass"
