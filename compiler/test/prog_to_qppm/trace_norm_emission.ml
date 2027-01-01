open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("trace-norm emission: " ^ name)

let rejects name thunk =
  try
    ignore (thunk ());
    failwith ("trace-norm emission accepted " ^ name)
  with Prog.Perr _ -> ()

let floor_budget = Mul (Var "nA", Div (Mul (Var "m", Var "wExp"), Var "nA"))
let approx = { Ppmc.zero_counts with synth_eps = Arr ("synthEps", floor_budget) }

let row outcome =
  [
    "  requires 0 < nA";
    "  assumes {{ |0⟩_q[0,dim) }}";
    "  ensures {{ |0⟩_q[0,dim) }}";
    "  outcomes " ^ outcome;
  ]

let clause name lines = Progc.clause_text name lines

let traced f =
  Progc.trace_norm_metric := true;
  Fun.protect ~finally:(fun () -> Progc.trace_norm_metric := false) f

let e = "(synthEps[nA·((m·wExp)//nA)])"

let () =
  check "a spec budget spells floor division `//`" (Progc.spec_pretty floor_budget = "nA·((m·wExp)//nA)");
  check "the body surface keeps `/`" (Prog.pretty floor_budget = "nA·((m·wExp)/nA)");
  let rows = traced (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≥ 1/2")) in
  check "the quantum bound names the trace norm of the data marginal"
    (clause "ensures" rows = "{{ |0⟩_q[0,dim) }}  within ||Tr_anc(.)||_1 <= " ^ e);
  check "a lower bound is lowered by the budget, with no readout factor"
    (clause "outcomes" rows = "Pr[ c[0,1) = 0 ]  ≥  1/2 - " ^ e);
  check "an upper bound is raised"
    (clause "outcomes" (traced (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≤ 1/4")))
    = "Pr[ c[0,1) = 0 ]  ≤  1/4 + " ^ e);
  check "each conjunct is relaxed, and a conjunction inside `Pr[…]` is not split"
    (clause "outcomes"
       (traced (fun () ->
            Progc.spec_lines approx (row "Pr[ good(c[0,2)) ∧ c[0,1) ≠ 0 ] ≥ 1/16 ∧ Pr[ c[1,2) = 1 ] < 1/3")))
    = "Pr[ good(c[0,2)) ∧ c[0,1) ≠ 0 ]  ≥  1/16 - " ^ e ^ " ∧ Pr[ c[1,2) = 1 ]  <  1/3 + " ^ e);
  check "a compound bound is bracketed before the budget is subtracted"
    (clause "outcomes" (traced (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≥ a - b")))
    = "Pr[ c[0,1) = 0 ]  ≥  (a - b) - " ^ e);
  check "an `=` outcome is the two one-sided bounds, each relaxed"
    (clause "outcomes" (traced (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] = 1")))
    = "Pr[ c[0,1) = 0 ]  ≥  1 - " ^ e ^ " ∧ Pr[ c[0,1) = 0 ]  ≤  1 + " ^ e);
  rejects "a `≠` outcome relaxed by an error" (fun () ->
      traced (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≠ 1")));
  rejects "an authored operator-norm bound restated under the trace norm" (fun () ->
      traced (fun () ->
          Progc.spec_lines ~continuity:"L" approx
            [
              "  assumes {{ |0⟩_q[0] }}";
              "  ensures {{ |0⟩_q[0] }} within ||.|| <= sourceE";
              "  outcomes none";
            ]));
  let legacy = Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≥ 1/2") in
  check "other units keep the operator-norm spelling"
    (clause "ensures" legacy = "{{ |0⟩_q[0,dim) }}  within ||.|| <= " ^ e);
  check "other units keep their probability suffix"
    (List.length (Prog.split_on "within probability <= (2^(2*dim)" (clause "outcomes" legacy)) = 2);
  check "an exact row is byte-preserving under the trace norm"
    (traced (fun () -> Progc.spec_lines Ppmc.zero_counts (row "Pr[ c[0,1) = 0 ] ≥ 1/2"))
    = row "Pr[ c[0,1) = 0 ] ≥ 1/2");
  check "the norm switch is off outside a paper unit" (not !Progc.trace_norm_metric);
  print_endline "trace-norm emission: norm, relaxed outcome bounds, floor division and refusals passed"
