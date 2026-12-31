open Formalrv_compile
open Qec_ast

let () =
  let code = Code.rotated_surface 3 in
  let factor i kind : Qppm_ast.pfactor = { reg = Qppm_ast.Q; qubit = Gexpr.Lit i; kind; sel = None } in
  let input = [ factor 0 Qppm_ast.X; factor 1 Qppm_ast.Y; factor 2 Qppm_ast.Z ] in
  let ctx = Lowering_context.ctx_of_code code in
  let output, ledger = Measurement_lowering.lower_measp ctx input { creg = Qppm_ast.M; cidx = Gexpr.Lit 0 } in
  let rec statements = function
    | Skip | Call _ -> []
    | Stmt s -> [ s ]
    | Seq (a, b) -> statements a @ statements b
    | ForRange (_, _, _, b) | Guard (_, b) -> statements b
  in
  let targets = List.filter_map (function MergeOp (t, Some _) -> Some t | _ -> None) (statements output) in
  let target = match targets with [ t ] -> t | _ -> failwith "expected one canonical merge" in
  assert (List.map (fun f -> f.lkind) target = [ Qppm_ast.X; Qppm_ast.Y; Qppm_ast.Z ]);
  assert (List.map (fun f -> f.patch) target = [ Gexpr.Lit 0; Gexpr.Lit 1; Gexpr.Lit 2 ]);
  assert (List.for_all (fun f -> f.logical = Gexpr.Lit 0) target);
  assert (ledger.mixed_axis = 1 && drops_lost ledger = 0);
  assert (drops_lost { drops_zero with cond_merged = 1 } = 0);
  List.iter
    (fun d -> assert (drops_lost d = 1))
    [
      { drops_zero with axis_erased = 1 };
      { drops_zero with outcome_slot = 1 };
      { drops_zero with cond_flattened = 1 };
      { drops_zero with magic_site_erased = 1 };
      { drops_zero with y_prep_unfreed = 1 };
      { drops_zero with prep_state_erased = 1 };
      { drops_zero with rot_detail = 1 };
      { drops_zero with frame_p = 1 };
      { drops_zero with frame_c = 1 };
    ];
  (match
     Measurement_lowering.lower_measp (Lowering_context.ctx_of_code code)
       [ factor 0 Qppm_ast.X; factor 0 Qppm_ast.Z ]
       { creg = Qppm_ast.M; cidx = Gexpr.Lit 0 }
   with
  | exception Lowering_context.Refuse1 _ -> ()
  | _ -> failwith "noncommuting alias accepted");
  print_endline "Lowering ledger: mixed XYZ retained, aliases refused, nine loss controls passed"
