open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("outcome emission: " ^ name)

let rejects name thunk =
  try
    ignore (thunk ());
    failwith ("outcome emission accepted " ^ name)
  with Prog.Perr _ -> ()

let () =
  let e = Arr ("synthEps", Lit 4) in
  let approx = { Ppmc.zero_counts with synth_eps = e } in
  let basis = [ "  assumes {{ |u+1⟩_q[0] ⊗ |0⟩_q[1,dim) }}"; "  ensures {{ |u⟩_q[0] }}" ] in
  let outcome = [ "  outcomes Pr[ c[0] = 0 ] = 1"; "  ∧ Pr[ c[0] = 1 ] ≤ 0" ] in
  check "basis recognized" (Progc.basis_assumption basis);
  let expected =
    basis
    @ [
        "  outcomes Pr[ c[0] = 0 ] = 1 ∧ Pr[ c[0] = 1 ] ≤ 0"
        ^ "  within probability <= (2^(2*dim) * (synthEps[4]))";
      ]
  in
  check "multiline conjunction receives exactly one final shared suffix"
    (Progc.annotate_outcomes "synthEps[4]" (basis @ outcome) = expected);
  check "full emitter carries both state and outcome budgets"
    (let rows = Progc.spec_lines approx (basis @ outcome) in
     List.mem (List.nth expected 2) rows
     && List.exists (fun l -> List.length (Prog.split_on "within ||.||" l) = 2) rows);
  check "exact compiler leaves outcomes exact"
    (Progc.spec_lines Ppmc.zero_counts (basis @ outcome) = basis @ outcome);
  check "outcomes none gets no probability annotation"
    (Progc.annotate_outcomes "eps" [ "  outcomes none" ] = [ "  outcomes none" ]);
  let authored =
    [
      "  assumes {{ alpha(0) * |0⟩_q[0] }}"; "  outcomes Pr[ c[0] = 0 ] = 1 within probability <= probEps[0]";
    ]
  in
  check "authored budget is retained and compilation increment is added"
    (Progc.clause_text "outcomes" (Progc.annotate_outcomes ~readout_continuity:"readoutL" "eps" authored)
    = "Pr[ c[0] = 0 ] = 1  within probability <= (((readoutL) * (eps)) + (1 * (probEps[0])))");
  check "zero compilation leaves authored probability unchanged"
    (Progc.annotate_outcomes "0" authored = authored);
  rejects "authored allowance does not prove readout continuity" (fun () ->
      Progc.annotate_outcomes "eps" authored);
  let authored_sum = [ "outcomes Pr[ c[0] = 0 ] = 1 within probability <= (Σ j < n . sqrt(probEps[j]))" ] in
  check "full spec-expression spelling retained inside the additive recurrence"
    (List.length
       (Prog.split_on "(Σ j < n . sqrt(probEps[j]))"
          (Progc.clause_text "outcomes" (Progc.annotate_outcomes ~readout_continuity:"R" "eps" authored_sum)))
    = 2);
  List.iter
    (fun (name, pre) -> rejects name (fun () -> Progc.annotate_outcomes "eps" (pre :: outcome)))
    [
      ("unnormalized sum", "assumes {{ |0⟩_q[0] + |1⟩_q[0] }}");
      ("scalar multiple", "assumes {{ 2 * |0⟩_q[0] }}");
      ("sum scalar", "assumes {{ |0⟩_q[0] + 2 * |1⟩_q[0] }}");
      ("plus writer", "assumes {{ |+⟩_q[0] }}");
      ("minus writer", "assumes {{ |−⟩_q[0] }}");
      ("missing precondition", "requires 0 < dim");
    ];
  rejects "duplicate suffix" (fun () ->
      Progc.annotate_outcomes "eps"
        [
          "outcomes Pr[ c[0] = 0 ] = 1 within probability <= eps";
          "∧ Pr[ c[0] = 1 ] = 0 within probability <= eps";
        ]);
  rejects "two outcomes headers" (fun () ->
      Progc.annotate_outcomes "eps" (basis @ [ "outcomes Pr[ c[0] = 0 ] = 1"; "outcomes Pr[ c[1] = 1 ] = 0" ]));
  rejects "none annotation" (fun () ->
      Progc.annotate_outcomes "eps" [ "outcomes none within probability <= eps" ]);
  rejects "malformed annotation" (fun () ->
      Progc.annotate_outcomes "eps" [ "outcomes Pr[ c[0] = 0 ] = 1 within probability <= (" ]);
  rejects "annotation outside outcomes" (fun () ->
      Progc.annotate_outcomes "eps" [ "ensures {{ |0⟩_q[0] }} within probability <= eps"; "outcomes none" ]);
  print_endline
    "outcome emission: basis-only bound, source conjunction preservation, and refusal controls passed"
