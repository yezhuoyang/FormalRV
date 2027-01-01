open Shot_count

let require label condition = if not condition then failwith ("shot count: " ^ label)

let rejects label f =
  match f () with _ -> failwith ("shot count accepted: " ^ label) | exception Invalid_argument _ -> ()

let () =
  (* A schedule: 10 blocks for 1,000 ns at 100-ns rounds, 50 ns of ancilla. *)
  let e =
    of_schedule ge2021
      ~register:[ ("Surface", 10) ]
      ~round:(fun _ -> Q.of_int 100)
      ~attempt_ns:(Q.of_int 1000) ~ancilla_ns:(Q.of_int 250) ~ancilla_code:"Surface"
      ~measurements:(Z.of_int 3) ~ccz:(Z.of_int 2) ~t:Z.zero
  in
  require "schedule block-rounds" (e.block_rounds = [ ("Surface", Z.of_int 103) ]);
  let exact =
    Q.add
      (Q.mul (Q.of_int 103) (Q.div (q "1/1000000000000000") (Q.sub Q.one (q "1/1000000000000000"))))
      (Q.add
         (Q.mul (Q.of_int 3) (Q.div ge2021.measurement (Q.sub Q.one ge2021.measurement)))
         (Q.mul (Q.of_int 2) (Q.div ge2021.ccz (Q.sub Q.one ge2021.ccz))))
  in
  require "exact budget" (Q.equal (budget ge2021 e) exact);
  rejects "unrated code" (fun () -> budget ge2021 { e with block_rounds = [ ("LP24", Z.one) ] });
  (* One CCZ-type state per source Toffoli: a seven-T body is refused. *)
  let states r ~ccz ~plain_t () =
    toffoli_states r ~census:(Z.of_int 5) ~ccz:(Z.of_int ccz) ~plain_t:(Z.of_int plain_t)
  in
  states ge2021 ~ccz:5 ~plain_t:3 ();
  rejects "a Toffoli without its CCZ-type state" (states ge2021 ~ccz:4 ~plain_t:7);
  rejects "more CCZ-type states than Toffolis" (states ge2021 ~ccz:6 ~plain_t:0);
  (* Jones' construction: four plain |T> states per Toffoli and no CCZ-type
     state; the source's own T gates come on top. *)
  let jones = { ge2021 with toffoli = Jones_four_t } in
  states jones ~ccz:0 ~plain_t:20 ();
  states jones ~ccz:0 ~plain_t:23 ();
  rejects "a Jones Toffoli short of its four |T> states" (states jones ~ccz:0 ~plain_t:19);
  rejects "a CCZ-type state in a Jones paper" (states jones ~ccz:5 ~plain_t:20);
  (* Seven-T bodies: seven plain |T> states per Toffoli and no CCZ-type state. *)
  let seven = { ge2021 with toffoli = Seven_t } in
  states seven ~ccz:0 ~plain_t:35 ();
  rejects "a seven-T Toffoli short of its states" (states seven ~ccz:0 ~plain_t:34);
  rejects "a CCZ-type state in a seven-T stage" (states seven ~ccz:5 ~plain_t:35);
  require "constructions named"
    (toffoli_construction ge2021 <> toffoli_construction jones
    && toffoli_construction seven <> toffoli_construction jones);
  (* The attempts bound is the reciprocal of exp(-Λ)·b. *)
  (match json ge2021 e ~attempt_ns:(Q.of_int 1000) with
  | `Assoc xs ->
      let f k = match List.assoc k xs with `Float v -> v | _ -> nan in
      require "attempts"
        (abs_float ((f "expected_attempts_upper_bound" *. f "success_lower_bound") -. 1.) < 1e-12);
      require "log10 attempts"
        (abs_float
           (((10. ** f "log10_expected_attempts_upper_bound") /. f "expected_attempts_upper_bound") -. 1.)
        < 1e-9)
  | _ -> failwith "json");
  (* Past a float's range the bound is infinite and its log10 is not. *)
  let many_t =
    {
      block_rounds = [ ("LP24", Z.zero) ];
      measurements = Z.zero;
      ccz_states = Z.zero;
      t_states = Z.of_string "10000000000";
    }
  in
  (match json cainxu many_t ~attempt_ns:(Q.of_int 1000) with
  | `Assoc xs ->
      let f k = match List.assoc k xs with `Float v -> v | _ -> nan in
      require "overflowing attempts" (f "expected_attempts_upper_bound" = infinity);
      let g = f "log10_expected_attempts_upper_bound" in
      require "their log10" (g > 8685. && g < 8687.)
  | _ -> failwith "json");
  (* The certified words: pi/8 items per depth, as the paper point's tSynth. *)
  let t_items = Formalrv_compile.Rotation_synthesis.t_items in
  require "word T items"
    (t_items 3 false = 1
    && t_items 4 false = 92
    && t_items 32 true = 116
    && Array.length (Formalrv_compile.Rotation_synthesis.word 4 false) = 326);
  let tsynth =
    [|
      0;
      0;
      0;
      1;
      92;
      94;
      94;
      92;
      94;
      96;
      96;
      96;
      94;
      90;
      94;
      92;
      94;
      92;
      92;
      92;
      92;
      90;
      98;
      100;
      94;
      102;
      106;
      106;
      110;
      114;
      110;
      116;
      116;
    |]
  in
  let table t name i = if name = "tSynth" && i < Array.length t then Some t.(i) else None in
  require "declared tSynth is the words'" (tsynth_is_words ~arrays:(table tsynth));
  require "a tSynth that is not the words'"
    (let wrong = Array.copy tsynth in
     wrong.(7) <- 93;
     not (tsynth_is_words ~arrays:(table wrong)));
  require "the compiler's check accepts the words"
    (Formalrv_compile.Rotation_synthesis.declared_t_mismatch (Array.append tsynth (Array.make 40 0)) = None);
  require "the compiler's check names the first depth that differs"
    (Formalrv_compile.Rotation_synthesis.declared_t_mismatch [| 0; 0; 0; 1; 94; 94 |] = Some (4, 94, 92));
  require "word arrays"
    (word_arrays (table [||]) "tSynth" 31 = Some 116
    && word_arrays (table [||]) "tSynth" 40 = Some 0
    && word_arrays (table tsynth) "synthLen" 4 = None);
  (* Where E is per request, it is filled at the point; a proved E is kept. *)
  let b = at_point beverland ~requests:(Z.of_int 1000) in
  require "per-request synthesis error"
    (Q.equal b.synthesis_error (q "2/1000000") && Q.equal b.bound (Q.sub Q.one (q "2/1000000")));
  require "a proved budget is kept" (at_point ge2021 ~requests:(Z.of_int 1000) == ge2021);
  rejects "a synthesis error that leaves no success" (fun () ->
      at_point pinnacle ~requests:(Z.of_int 500_000_000));
  require "unproved sources are named"
    (beverland.assumed_source <> None && pinnacle.assumed_source <> None && ge2021.assumed_source = None
    && (of_paper "pinnacle").paper = "pinnacle");
  (* GidneyEkera2021Fixed's rates are GE2021's laws at d = 31 (anc/estimate_costs.py at p = 10^-3): the
     topological error per d x d x 1 cell 0.1·(100p)^((d+1)/2), and the two-level factory
     (compute_distillation_error), which gives the paper's 5.4323·10^-11 at (d1, d2) = (15, 27). *)
  let topo cells d = cells *. 0.1 *. (0.1 ** (float_of_int (d + 1) /. 2.)) in
  let factory d1 d2 =
    let l0 = 1e-3 +. topo 100. (d1 / 2) in
    let l1 = (35. *. (l0 ** 3.)) +. topo 1100. d1 in
    topo 1000. d2 +. (28. *. (l1 ** 2.))
  in
  require "the factory law at GE2021's distances"
    (abs_float ((factory 15 27 /. 5.4323e-11) -. 1.) < 1e-4 && factory 15 27 <= Q.to_float ge2021.ccz);
  require "GidneyEkera2021Fixed states at the factory law at (17, 31)"
    (factory 17 31 <= Q.to_float ge2021fixed.ccz
    && Q.equal ge2021fixed.ccz ge2021fixed.t
    && factory 17 31 > 1e-12);
  let tenth = Q.of_string "1/10" in
  let rec pow x n = if n = 0 then Q.one else Q.mul x (pow x (n - 1)) in
  require "GidneyEkera2021Fixed block-round at the memory law at d = 31"
    (Q.equal (code_rate ge2021fixed "Surface").per_round (Q.mul tenth (pow tenth 16))
    && Q.equal (code_rate ge2021 "Surface").per_round (Q.mul tenth (pow tenth 14)));
  require "GidneyEkera2021Fixed logical measurement: d = 31 rounds"
    (Q.equal ge2021fixed.measurement (Q.mul (Q.of_int 31) (code_rate ge2021fixed "Surface").per_round));
  (* cainxufixedsmallercode's block-cycle is the paper's fit for its distance-20 lifted-product code,
     10^18.5·p^10 at p = 10^-3, rounded up to three figures; the rest is Cain-Xu's. *)
  let sc = cainxufixedsmallercode in
  let lp36 = (code_rate sc "LP36").per_round in
  let law = (10. ** 18.5) *. (1e-3 ** 10.) in
  require "cainxufixedsmallercode block-cycle: 10^18.5 p^10 at p = 10^-3, rounded up"
    (law <= Q.to_float lp36 && Q.to_float lp36 <= 1.003 *. law && (code_rate sc "LP36").logicals = 36);
  require "cainxufixedsmallercode logical measurement: one surgery of 14 cycles"
    (Q.equal sc.measurement (Q.mul (Q.of_int 14) lp36));
  require "cainxufixedsmallercode states and bound are Cain-Xu's, and the record is found by name"
    (Q.equal sc.ccz cainxu.ccz && Q.equal sc.t cainxu.t && Q.equal sc.bound cainxu.bound
    && Q.equal sc.source_success cainxu.source_success
    && Q.equal sc.synthesis_error cainxu.synthesis_error
    && (of_paper "cainxufixedsmallercode").paper = "cainxufixedsmallercode");
  (* gidney2025fixed's rates are Gidney2025's at its stated d = 25 and d_in = 11, scaled to d = 27
     by (100p)^((27-25)/2) at p = 10^-3 and to d_in = 13 by the yoked 2D fit 50^-(13-11). *)
  let g = gidney2025 and gf = gidney2025fixed in
  require "gidney2025fixed hot block-round: one tenth of Gidney2025's"
    (Q.equal (code_rate gf "Surface").per_round (Q.mul (q "1/10") (code_rate g "Surface").per_round));
  require "gidney2025fixed yoked block-round: Gidney2025's over 50^2"
    (Q.equal (code_rate gf "YokedSurface2D_d13_w16_ws").per_round
       (Q.div (code_rate g "YokedSurface2D_d11_w16_ws").per_round (Q.of_int 2500)));
  require "gidney2025fixed logical measurement: d = 27 rounds"
    (Q.equal gf.measurement (Q.mul (Q.of_int 27) (code_rate gf "Surface").per_round));
  require "gidney2025fixed factory rates are Gidney2025's" (Q.equal gf.ccz g.ccz && Q.equal gf.t g.t);
  require "gidney2025fixed bound: 0.887 less 2e-9 per gradient bit"
    (Q.equal gf.bound (Q.sub gf.source_success (Q.mul (Q.of_int 32) (q "2/1000000000"))));
  require "gidney2025 bound: the useful sample's 0.9252 less 2e-9 per gradient bit"
    (Q.equal g.source_success (q "9252/10000")
    && Q.equal g.bound (Q.sub g.source_success (Q.mul (Q.of_int 32) (q "2/1000000000"))));
  (* Alice & Bob's rates are the paper's two fits at p_Z = 5·10^-4 (StochasticSuccess.lean of its
     audit): a cycle of a repetition block as rounded up there, a logical measurement at one logical
     cycle (15 cycles on the repetition-cat chip; 13 of a repetition block and 16 of a logical qubit
     of the block on the LDPC-cat chip), the block at its 1,434 logical qubits. *)
  let ab = alicebob and al = alicebobldpc in
  let rep15 = (code_rate ab "RepCat15").per_round and rep13 = (code_rate al "RepCat13").per_round in
  let block = code_rate al "LdpcCat16w717" in
  let per_logical = Q.mul tenth (pow (q "149/10000") 8) in
  require "alicebob block-cycle: 0.12 times the rounded power, at d = 15 and at d = 13"
    (Q.equal rep15 (Q.mul (q "12/100") (q "4373/10000000000000000000"))
    && Q.equal rep13 (Q.mul (q "12/100") (q "3637/100000000000000000")));
  require "alicebob block-cycle: the fit 0.12 (23 p_Z)^(0.99 (d+1)/2) lies below the rate, within 0.1%"
    (let fit h = 0.12 *. ((23. *. 5e-4) ** (0.99 *. h)) in
     fit 8. <= Q.to_float rep15
     && Q.to_float rep15 <= 1.001 *. fit 8.
     && fit 7. <= Q.to_float rep13
     && Q.to_float rep13 <= 1.001 *. fit 7.);
  require "alicebob logical measurement: d = 15 cycles" (Q.equal ab.measurement (Q.mul (Q.of_int 15) rep15));
  require "alicebobldpc block-cycle: 1,434 logical qubits at 0.1 (29.8 p_Z)^8"
    (block.logicals = 1434 && Q.equal block.per_round (Q.mul (Q.of_int 1434) per_logical));
  require "alicebobldpc logical measurement: a logical cycle of each layer"
    (Q.equal al.measurement (Q.add (Q.mul (Q.of_int 13) rep13) (Q.mul (Q.of_int 16) per_logical)));
  require "alicebob bounds: 1/8 less 2e-9 for each of the 25 gradient requests, on both chips"
    (Q.equal ab.bound (Q.sub (q "1/8") (Q.mul (Q.of_int 25) (q "2/1000000000")))
    && Q.equal al.bound ab.bound && Q.equal al.ccz ab.ccz && Q.equal al.t ab.t && ab.assumed_source = None
    && al.assumed_source = None);
  require "alicebob records are found by name"
    ((of_paper "alicebob").paper = "alicebob" && (of_paper "alicebobldpc").paper = "alicebobldpc");
  (* Context volumes of a .qec: a merge CNOT at d = 3 (two merges, 3 rounds each on two blocks) and a
     gadget's own 2 rounds on a block, under a loop of 4 trips: block-rounds are syndrome bits over the
     code's 8 checks a round. *)
  let qec =
    String.concat "\n"
      [
        "params  c, t";
        "witness c=0, t=1";
        "";
        "codes:";
        "  Surface [[9,1,3]]:";
        "    stab    X[1]X[2]";
        "    stab    X[0]X[1]X[3]X[4]";
        "    stab    X[4]X[5]X[7]X[8]";
        "    stab    X[6]X[7]";
        "    stab    Z[0]Z[3]";
        "    stab    Z[1]Z[2]Z[4]Z[5]";
        "    stab    Z[3]Z[4]Z[6]Z[7]";
        "    stab    Z[5]Z[8]";
        "    logX[0] X[0]X[3]X[6]";
        "    logZ[0] Z[0]Z[1]Z[2]";
        "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
         blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
         ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
         check_prepare=|+> check_read=X split=Z";
        "";
        "program[LogicData: 2, c: 15, ancilla: 110] (Surface[2] LogicData, Surface[1] LogicalAncilla):";
        "  alloc LogicalAncilla[0,1)";
        "  prepare |+> -> LogicalAncilla[0,1)";
        "  for 0 <= k < 4:";
        "    extract LogicData[0][0] rounds=2 using ancilla[0,16) -> syndrome[0,16)";
        "    decode rounds=2 syndrome[0,16)";
        "  alloc ancilla[0,1)";
        "  prepare |+> -> ancilla[0,1)";
        "  alloc ancilla[1,7)";
        "  merged2 M0 = merge Z[LogicData[c][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks \
         ancilla[1,7) -> c[0,6) commuting=proved";
        "  extract M0[0][0] rounds=3 using ancilla[7,55) -> syndrome[16,64)";
        "  decode rounds=3 syndrome[16,64)";
        "  decode rounds=3 c[0,6)";
        "  Z[LogicData[c][0]] Z[LogicalAncilla[0][0]] = split M0";
        "  alloc ancilla[55,56)";
        "  prepare |+> -> ancilla[55,56)";
        "  alloc ancilla[56,62)";
        "  merged2 M1 = merge X[LogicalAncilla[0][0]] X[LogicData[t][0]] with ancilla[55,56) checks \
         ancilla[56,62) -> c[6,12) commuting=proved";
        "  extract M1[0][0] rounds=3 using ancilla[62,110) -> syndrome[64,112)";
        "  decode rounds=3 syndrome[64,112)";
        "  decode rounds=3 c[6,12)";
        "  X[LogicalAncilla[0][0]] X[LogicData[t][0]] = split M1";
        "  measure Z[LogicalAncilla[0][0]] -> c[12,15)";
        "";
      ]
  in
  let counts =
    qec_context_counts
      ~point:[ ("c", 0); ("t", 1) ]
      ~arrays:(fun _ _ -> None)
      ~unknown_tables:[]
      (Formalrv_compile.Qec_text_input.parse qec)
  in
  let count k = Z.to_int (List.assoc k counts) in
  require "two merges" (count "merges" = 2);
  require "merged block-rounds: two blocks for 3 rounds, twice" (count "merged_block_rounds" = 12);
  require "a gadget's own block-rounds: 2 rounds a trip, 4 trips" (count "gadget_block_rounds" = 8);
  require "one logical measurement" (count "logical_measurements" = 1);
  require "no phased extraction" (count "phased_rounds" = 0);
  print_endline "shot count: certified words, schedule exposure, attempts and per-request synthesis passed"
