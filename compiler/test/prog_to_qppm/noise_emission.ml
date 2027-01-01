open Formalrv_compile
open Gexpr
open Qppm_ast

let check name ok = if not ok then failwith ("noise emission: " ^ name)

let refuses name thunk =
  try
    ignore (thunk ());
    failwith ("noise emission accepted " ^ name)
  with Noise_count.Refused _ -> ()

let pf q = { qubit = q; kind = Z; reg = Q; sel = None }
let site i = { cidx = i; creg = M }
let meas = MeasP ([ pf (Var "i") ], site (Lit 0))
let prep sp = PrepMagic (sp, Lit 0)
let lin k p = Noise_count.pp (Noise_count.to_expr (Noise_count.render_lin k p))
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

let noisy f =
  Progc.trace_norm_metric := true;
  Progc.logical_term := Some Noise_count.lterm;
  Fun.protect
    ~finally:(fun () ->
      Progc.trace_norm_metric := false;
      Progc.logical_term := None)
    f

let e = "(synthEps[nA·((m·wExp)//nA)])"
let l = "(pL * N_L + pT * N_T + pI * N_I)"

let () =
  (* the counts *)
  check "measurements and |Y+> preparations are charged pL, magic states pT"
    (lin L (seq_all [ meas; prep YPlus; prep TState; FrameP [ pf (Lit 0) ] ]) = "2"
    && lin T (seq_all [ meas; prep YPlus; prep TState; prep CczState ]) = "2");
  check "a conditional body is charged whether or not it fires"
    (lin L (Cond (site (Lit 0), seq_all [ meas; meas ])) = "2");
  check "a loop from 0 is a sum" (lin L (ForRange ("i", Lit 0, Var "n", meas)) = "Σ i < n . 1");
  check "a loop from lo is a guarded sum"
    (lin L (ForRange ("i", Var "a", Var "n", meas)) = "Σ i < n . (if i < a then 0 else 1)");
  check "truncated subtraction is clamped at 0"
    (lin L (ForRange ("i", Lit 0, Sub (Var "n", Lit 1), meas)) = "Σ i < max(0, n - 1) . 1");
  check "a call is its count function, a request its declared array entry"
    (lin L
       (seq_all
          [
            Call ("g", [ Add (Var "k", Lit 1) ], MapId);
            PpmRot
              {
                pneg = false;
                paxis = [ pf (Lit 0) ];
                pexp = Var "d";
                pmagic = Lit 0;
                anc_lo = Lit 0;
                anc_hi = Lit 0;
                c_lo = Lit 0;
                c_hi = Lit 0;
              };
          ])
    = "NL_g(k + 1) + synthBits[d]");
  check "a decided branch selects"
    (lin T (Ite (PNonzero (Var "d"), prep TState, Nop)) = "if d ≠ 0 then 1 else 0");
  check "a table-bit branch tests the bit"
    (lin L (Ite (PTestBit (Arr ("T", Var "a"), Var "j"), meas, Nop))
    = "if (T[a] // 2^j % 2) = 1 then 1 else 0");
  check "a derived gadget's count function is named by its direction prefixes"
    (lin L (Call ("!rev!g", [], MapId)) = "NL_rev_g()"
    && lin T (Call ("!ctl!!rev!g", [ Var "k" ], MapId)) = "NT_ctl_rev_g(k)"
    && lin L (Call ("!rev!!at12!g", [], MapId)) = "NL_rev_at12_g()");
  refuses "a gadget name that is not an identifier" (fun () -> lin L (Call ("g-h", [], MapId)));
  refuses "two gadgets with one count function" (fun () ->
      String.concat "\n" (Noise_count.noise_block meas [ ("!rev!g", [], meas); ("rev_g", [], meas) ]));
  check "a record parity is classical: no logical measurement, no preparation"
    (let par = ParityC ("v", Lit 1, site (Lit 0), PIsZero (Lit 0), site (Lit 1)) in
     lin L par = "0" && lin T par = "0");
  (* the global noise specification *)
  let block = Noise_count.noise_block meas [ ("g", [ "k" ], seq_all [ meas; prep TState ]) ] in
  check "the block declares the rates, the program counts and every gadget's counts"
    (List.length block = 9
    && Prog.starts_with "noise   measure, prepare |Y+>" (List.hd block)
    && Prog.starts_with "        idle " (List.nth block 2)
    && List.nth block 4 = "        N_L = 1"
    && List.nth block 5 = "        N_T = 0"
    && List.nth block 6 = "        N_I = V"
    && List.nth block 7 = "        NL_g(k) = 1"
    && List.nth block 8 = "        NT_g(k) = 1");
  check "no continuation line reads as a `define`"
    (List.for_all (fun s -> not (Prog.starts_with "define" (String.trim s))) block);
  (* the row: the logical error is its own term, after the synthesis error *)
  let rows = noisy (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≥ 1/2")) in
  check "the trace-norm bound adds twice the logical-error term"
    (clause "ensures" rows = "{{ |0⟩_q[0,dim) }}  within ||Tr_anc(.)||_1 <= " ^ e ^ " + 2 * " ^ l);
  check "a lower bound is lowered by the synthesis error, then the logical error"
    (clause "outcomes" rows = "Pr[ c[0,1) = 0 ]  ≥  1/2 - " ^ e ^ " - " ^ l);
  check "an upper bound is raised by both"
    (clause "outcomes" (noisy (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≤ 1/4")))
    = "Pr[ c[0,1) = 0 ]  ≤  1/4 + " ^ e ^ " + " ^ l);
  (* a gadget row: its own counts at its formals; an exact gadget carries no synthesis term *)
  let gadget f =
    Progc.trace_norm_metric := true;
    Progc.logical_term := Some (Noise_count.gadget_lterm "g" [ "k"; "b" ]);
    Fun.protect
      ~finally:(fun () ->
        Progc.trace_norm_metric := false;
        Progc.logical_term := None)
      f
  in
  let lg = "(pL * NL_g(k, b) + pT * NT_g(k, b) + pI * N_I)" in
  let exact = gadget (fun () -> Progc.spec_lines Ppmc.zero_counts (row "Pr[ c[0,1) = 0 ] = 1")) in
  check "an exact gadget's row is bounded by twice its own logical-error term"
    (clause "ensures" exact = "{{ |0⟩_q[0,dim) }}  within ||Tr_anc(.)||_1 <= 2 * " ^ lg);
  check "an exact gadget's outcome is relaxed by its logical-error term only"
    (clause "outcomes" exact = "Pr[ c[0,1) = 0 ]  ≥  1 - " ^ lg ^ " ∧ Pr[ c[0,1) = 0 ]  ≤  1 + " ^ lg);
  check "the logical term is off outside a paper program" (!Progc.logical_term = None);
  (* the fault-free obligations: the row's lower bound before its logical-error term, kept by the
     fault-free branch, and the expected number of runs *)
  let faults = Progc.fault_obligations (clause "outcomes" rows) in
  let fb = "exp(-Λ) * (1/2 - " ^ e ^ ")" in
  check "the faults lines: the model, the kept lower bound and its reciprocal"
    (faults
    = [
        Noise_count.cont ^ Noise_count.fault_model;
        Noise_count.cont ^ "success                    : Pr[ c[0,1) = 0 ]  ≥  " ^ fb;
        Noise_count.cont ^ "shots                      : <= 1 / (" ^ fb ^ ")";
      ]);
  let with_faults = Noise_count.noise_block ~faults meas [ ("g", [ "k" ], meas) ] in
  check "the fault-free obligations follow `N_I` and precede the count functions"
    (List.length with_faults = 12
    && List.nth with_faults 6 = "        N_I = V"
    && Prog.starts_with "        faults " (List.nth with_faults 7)
    && Prog.starts_with "        NL_g(k)" (List.nth with_faults 10));
  check "a row with no outcome states no fault-free bound" (Progc.fault_obligations "none" = []);
  check "an equation keeps its lower bound"
    (Progc.fault_obligations
       (clause "outcomes" (noisy (fun () -> Progc.spec_lines Ppmc.zero_counts (row "Pr[ c[0,1) = 0 ] = 1"))))
    = Noise_count.fault_lines "Pr[ c[0,1) = 0 ]" "1");
  let refused name outcome =
    try
      ignore (Progc.fault_obligations outcome);
      failwith ("noise emission accepted " ^ name)
    with Prog.Perr _ -> ()
  in
  refused "an upper bound"
    (clause "outcomes" (noisy (fun () -> Progc.spec_lines approx (row "Pr[ c[0,1) = 0 ] ≤ 1/4"))));
  refused "two lower bounds" ("Pr[ c[0,1) = 0 ]  ≥  1/2 - " ^ l ^ " ∧ Pr[ c[0,1) = 1 ]  ≥  1/4 - " ^ l);
  refused "an outcome without its logical-error term" "Pr[ c[0,1) = 0 ]  ≥  1/2";
  print_endline
    "noise emission: counts, noise block, separate logical-error term, fault-free obligations and refusals \
     passed"
