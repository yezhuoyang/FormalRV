(* A frame passes an operation only when their wires are known to differ: from `requires`, loop bounds and branches. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  let f = { (factor X 0) with qubit = Var "a" } and g = { (factor Z 0) with qubit = Var "b" } in
  let q = quarter [ f ] in
  let untouched, r = Pbc_frame.apply_generated (seq_all [ q.original; FrameP [ g ] ]) in
  check "unknown symbolic alias materializes" (r.materialized = 1 && Pbc_frame.data_quarters untouched = 1);
  let _, r =
    Pbc_frame.apply_generated
      ~distinct:[ (Var "a", Var "b") ]
      ~discard_final_quantum:true
      (seq_all [ q.original; FrameP [ g ] ])
  in
  check "explicit distinctness permits conjugation" (r.materialized = 0);
  let a = { (factor X 0) with qubit = Var "a" }
  and ai = { (factor Z 0) with qubit = Add (Var "a", Var "i") } in
  let q = quarter [ a ] in
  let positive = Ite (PNonzero (Var "i"), FrameP [ ai ], Nop) in
  let _, r = Pbc_frame.apply_generated ~discard_final_quantum:true (seq_all [ q.original; positive ]) in
  check
    ("active nonzero branch bounds prove natural wire separation: "
    ^ String.concat "," (List.map fst r.boundaries))
    (r.materialized = 0);
  let _, r =
    Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all [ q.original; Ite (PNonzero (Var "i"), FrameP [ ai ], FrameP [ ai ]) ])
  in
  check "a branch bound never leaks into its zero sibling"
    (r.materialized = 1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
  List.iter
    (fun loop ->
      let _, r =
        Pbc_frame.apply_generated
          ~bounds:[ (Lit 1, Var "i") ]
          ~discard_final_quantum:true
          (seq_all [ q.original; loop (FrameP [ ai ]) ])
      in
      check "outer natural bounds cannot prove separation after loop-binder shadowing"
        (r.materialized = 1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
      let _, r =
        Pbc_frame.apply_generated
          ~bounds:[ (Lit 1, Var "i") ]
          ~discard_final_quantum:true
          (loop (seq_all [ q.original; FrameP [ ai ] ]))
      in
      check "nested frames cannot inherit an outer bound on the loop binder"
        (r.materialized = 1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries))
    [
      (fun b -> ForRange ("i", Lit 0, Lit 2, b));
      (fun b -> ForRangeH ("i", Lit 0, Lit 2, b));
      (fun b -> ForRangeDown ("i", Lit 2, b));
    ];
  List.iter
    (fun loop ->
      let _, r =
        Pbc_frame.apply_generated ~discard_final_quantum:true (seq_all [ q.original; loop (FrameP [ ai ]) ])
      in
      check "active loop lower bound proves separation without sampling its index" (r.materialized = 0))
    [ (fun b -> ForRange ("i", Lit 1, Lit 3, b)); (fun b -> ForRangeH ("i", Lit 1, Lit 3, b)) ];
  let _, r =
    Pbc_frame.apply_generated
      ~bounds:[ (Lit 1, Var "i") ]
      ~discard_final_quantum:true
      (seq_all [ q.original; ForRange ("i", Var "i", Add (Var "i", Lit 1), FrameP [ ai ]) ])
  in
  check "self-referential loop headers do not identify old and bound variables"
    (r.materialized = 1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
  check "a fact that names the binder inside a table maximum is removed at the loop"
    (Frame_choices.unshadowed [ (TableMax ("T", Var "i"), Lit 0) ] "i" = []);
  check "a loop header with a table maximum gives the two facts of its binder"
    (Frame_choices.loop_bounds [] "i" (TableMax ("T", Var "n")) (Lit 4)
    = [ (TableMax ("T", Var "n"), Var "i"); (Add (Var "i", Lit 1), Lit 4) ]);
  let _, r =
    Pbc_frame.apply_generated
      ~bounds:[ (Lit 1, TableMax ("T", Var "i")) ]
      ~discard_final_quantum:true
      (seq_all [ q.original; FrameP [ ai ] ])
  in
  check "unsupported inequality syntax retains the unresolved-alias boundary"
    (r.materialized = 1 && List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
  List.iter
    (fun loop ->
      let i = { (factor Z 0) with qubit = Var "i" } in
      let q = quarter [ i ] in
      let body = MeasP ([ { i with kind = X } ], { creg = C; cidx = Lit 0 }) in
      let _, r = Pbc_frame.apply_generated (seq_all [ q.original; loop body ]) in
      check "shadowing loop does not capture an outer frame index"
        (List.mem_assoc "loop binder shadows incoming frame support" r.boundaries && r.materialized = 1);
      let x = { (factor Z 0) with qubit = Var "x" } in
      let q = quarter [ x ] in
      let _, r =
        Pbc_frame.apply_generated ~distinct:[ (Var "x", Var "i") ] (seq_all [ q.original; loop body ])
      in
      check "outer inequality is not reused for a shadowing loop index"
        (List.mem_assoc "symbolic wire separation is unresolved" r.boundaries);
      let _, r =
        Pbc_frame.apply_generated ~distinct:[ (Var "x", Var "i") ] (loop (seq_all [ q.original; body ]))
      in
      check "a nested frame does not inherit a shadowed outer inequality"
        (List.mem_assoc "symbolic wire separation is unresolved" r.boundaries))
    [
      (fun b -> ForRange ("i", Lit 1, Lit 2, b));
      (fun b -> ForRangeH ("i", Lit 1, Lit 2, b));
      (fun b -> ForRangeDown ("i", Lit 2, b));
    ];
  check "declared unconditional inequality supplies separation"
    (Frame_quarters.distinct_from_requires (Requires.parse "a != b") = [ (Var "a", Var "b") ]);
  check "a disjunct does not become an unconditional separation"
    (Frame_quarters.distinct_from_requires (Requires.parse ("a != b " ^ Requires.disj_s ^ " c != d")) = []);
  check "disjunctive bounds are not silently assumed by frame transport"
    (Code_layout.facts_of_requires (Requires.parse ("1 <= i " ^ Requires.disj_s ^ " i = 0")) = [])
