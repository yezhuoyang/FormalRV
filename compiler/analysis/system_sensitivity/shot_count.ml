(* Expected attempts of a paper program, at the .qppm layer.

   Every paper program prints its shot obligation in the noise block of its
   .qppm (compiler/lib/prog_to_qppm/noise_count.ml, [fault_lines]):
       shots : E[N] <= 1 / (exp(-Λ) * b),   Λ >= Σ q/(1-q) over the run's locations,
   b the source event's bound less the synthesis budget. Lean proves the line
   for every realisation with location budget Λ
   (Semantic/Compilation/StochasticSuccess.lean, [expected_runs_printed]).
   The shot count ends at the .qppm layer: the layers below are assumed to
   realise its rates, and change only the time of an attempt.

   Λ is evaluated at each paper's published rates over the .qppm's own
   locations: its printed counts N_L and N_T at the point, by the leaf rule that
   prints them ([Noise_count.leaf]; a synthesis request charges synthBits[d] and
   tSynth[d]), the CCZ-type states apart from the |T> states because their rates
   differ; and its idle locations N_I = V, one logical carrier for one round. A
   .qppm has no time, so V comes from a schedule ([of_schedule]): every block of
   the register for the attempt at its code's round, and the time the fresh
   qubits live. Λ is exact; the success bound and the expected attempts are its
   exponential, in floating point. *)

open Formalrv_compile

let fail s = invalid_arg ("shot count: " ^ s)

(* A code's block error per round, and the logical qubits a block holds. *)
type code_rate = { per_round : Q.t; logicals : int }

(* How the paper builds a Toffoli, and so the states each source Toffoli
   requests in its estimate. *)
type toffoli =
  | Ccz_state (* one CCZ-type state (|CCZ>, |AutoCCZ>) *)
  | Jones_four_t (* Jones' construction: four |T> states, no CCZ-type state *)
  | Seven_t (* seven |T> states, no CCZ-type state (the textbook .qppm's Cuccaro bodies) *)

type rates = {
  paper : string;
  toffoli : toffoli;
  codes : (string * code_rate) list;
  measurement : Q.t; (* one logical measurement or |Y+> preparation (pL) *)
  ccz : Q.t;
  t : Q.t;
  source_success : Q.t; (* the proved source success at the point *)
  synthesis_error : Q.t; (* E, the synthesis (approximation) budget *)
  bound : Q.t; (* b at the point, at most source_success - synthesis_error *)
  event : string;
  source : string;
  (* None: the source success is proved ([source]). Some why: no proof
     exists for this program, and [source_success] is the paper's own value. *)
  assumed_source : string option;
  (* Some e: E is not a proved constant; it is e times the .qppm's
     synthesized rotation requests at the point ([at_point]). *)
  per_request_error : Q.t option;
}

let q s = Q.of_string s

(* GidneyEkera2021/Semantic/Compilation/StochasticSuccess.lean, the geRate
   definitions. The source success 1 - ehTail - 2^-ehB >= 0.99 at the paper
   point (PaperPointRequires.success_bound_at_point), less the certified
   readout's synthesis error E < 0.000281. *)
let ge2021 =
  {
    paper = "ge2021";
    toffoli = Ccz_state;
    codes = [ ("Surface", { per_round = q "1/1000000000000000"; logicals = 1 }) ];
    measurement = q "27/1000000000000000";
    ccz = q "544/10000000000000";
    t = q "544/10000000000000";
    source_success = q "99/100";
    synthesis_error = q "281/1000000";
    bound = q "9897/10000";
    event = "one recovery: ehRecoverable on the measured exponent registers";
    source = "FormalRV/Audit/GidneyEkera2021/Semantic/Compilation/StochasticSuccess.lean (geRate*, ge_value)";
    assumed_source = None;
    per_request_error = None;
  }

(* Gidney2025/Semantic/Compilation/StochasticSuccess.lean, the g25Rate
   definitions. The source success 0.9252 of one useful sample of the paper's
   multi-run recovery (Ekerå, DCC 2020: s + 1 = 9 samples whose argument is
   below 2^1034; at the installed 20,980-prime instance,
   Gidney2025/Semantic/Validation/PaperPointMultiRun.lean,
   success_at_paper_point_with_faults, under the paper's Assumption 2 for that event),
   less the gradient preparation's synthesis error E <= 32 * 2*10^-9. *)
let gidney2025 =
  {
    paper = "gidney2025";
    toffoli = Ccz_state;
    codes =
      [
        ("Surface", { per_round = q "1/1000000000000000"; logicals = 1 });
        ("YokedSurface2D_d11_w16_ws", { per_round = q "194/1000000000000000"; logicals = 194 });
      ];
    measurement = q "25/1000000000000000";
    ccz = q "1/1000000000000";
    t = q "1/10000000";
    source_success = q "9252/10000";
    synthesis_error = q "64/1000000000";
    bound = q "925199936/1000000000";
    event =
      "one useful sample: the two measured frequency words compatible with the logarithm, argument below \
       2^1034 (the paper recovers from s + 1 = 9)";
    source =
      "FormalRV/Audit/Gidney2025/Semantic/Validation/PaperPointMultiRun.lean \
       (success_at_paper_point_with_faults, g25_value_useful); rates: \
       FormalRV/Audit/Gidney2025/Semantic/Compilation/StochasticSuccess.lean (g25Rate*)";
    assumed_source = None;
    per_request_error = None;
  }

(* CainXu2026/Semantic/Compilation/StochasticSuccess.lean, the cxRate
   definitions. The source success 0.99 and the certified readout's synthesis
   error E < 0.000281, as for Gidney-Ekera. *)
let cainxu =
  {
    paper = "cainxu";
    toffoli = Ccz_state;
    codes = [ ("LP24", { per_round = q "1/100000000000"; logicals = 1480 }) ];
    measurement = q "14/100000000000";
    ccz = q "112/1000000000000";
    t = q "2/1000000";
    source_success = q "99/100";
    synthesis_error = q "281/1000000";
    bound = q "9897/10000";
    event = "one recovery: ehRecoverable on the measured exponent registers";
    source = "FormalRV/Audit/CainXu2026/Semantic/Compilation/StochasticSuccess.lean (cxRate*, cx_budget)";
    assumed_source = None;
    per_request_error = None;
  }

(* CainXuFixedSmallerCode/Semantic/Compilation/StochasticSuccess.lean, the scRate definitions:
   Cain-Xu's program on the canonical [[468, 36, 20]] lifted-product code. No block error rate of
   that code is published or simulated, so its rate is extrapolated by the law the paper fits to its
   own lifted-product code of distance 20 (lp^{3,5}_20, [[1122, 148, <= 20]]; main.tex l.403):
   10^18.5·p^(d/2) per block and cycle, 10^-11.5 at d = 20 and p = 10^-3, rounded up to
   3.17·10^-12. An estimate for a block of this distance, not scaled down for the smaller block.
   A logical measurement or |Y+> at one surgery's 14 cycles at that rate; the states, the source
   success and the synthesis error are Cain-Xu's. *)
let cainxufixedsmallercode =
  {
    cainxu with
    paper = "cainxufixedsmallercode";
    codes = [ ("LP36", { per_round = q "317/100000000000000"; logicals = 36 }) ];
    measurement = q "4438/100000000000000";
    source =
      "FormalRV/Audit/CainXuFixedSmallerCode/Semantic/Compilation/StochasticSuccess.lean (scRate*, sc_budget)";
  }

(* Papers with no proved source success. Every synthesized rotation request
   has certified error at most 2*10^-9 (CliffordTSpec.ctEps_le, for every
   request with a literal depth, which instantiation gives), so E is at most
   that times the requests the .qppm makes at the point. The rates are the
   paper's; where it gives none for a location, the choice is ours and named. *)
let per_request = q "2/1000000000"

(* Beverland2022 (arXiv 2211.07629v1), the (ns, 10^-4) surface-code example at
   d = 13: P(d) = 0.03 (p/0.01)^((d+1)/2) = 3*10^-16 per tile per logical time
   step of d rounds (Eq. 1 and its surface-code fit, html:1462,1480), so
   3/(13*10^16) per tile per round: a single-tile block (Surface, the
   ancillas) holds one logical qubit, a two-tile block (SurfaceTwoQubit, the
   fast-block layout's data pair, html:1993) two; one logical
   measurement is one tile for one step, P(d) (ours: the paper charges every
   tile at every step, Q*C*P); a T state fails with the factory's 5.51*10^-13
   (html:2337), a CCZ-type state is charged as its four T states. The paper
   does not model the algorithm's own success (html:2220-2222: sampling is out
   of scope), so the source success is its 1. *)
let beverland =
  {
    paper = "beverland";
    toffoli = Jones_four_t;
    codes =
      [
        ("Surface", { per_round = q "3/130000000000000000"; logicals = 1 });
        ("SurfaceTwoQubit", { per_round = q "6/130000000000000000"; logicals = 2 });
      ];
    measurement = q "3/10000000000000000";
    ccz = q "2204/1000000000000000";
    t = q "551/1000000000000000";
    source_success = Q.one;
    synthesis_error = Q.zero;
    bound = Q.one;
    event = "one run of the compiled program, as the paper counts it";
    source = "Library/2211.07629/2211.07629v1.html:1462,1480,2220-2222,2337";
    assumed_source =
      Some
        "no proved source success: the paper takes one run of the noiseless algorithm to succeed (sampling \
         repeats are out of its scope, html:2220-2222), and no Lean theorem bounds this program's recovery \
         at the assumed point";
    per_request_error = Some per_request;
  }

(* Pinnacle (arXiv 2602.11457v2) at p = 10^-4 with the d = 16 GB code
   [[254,14,16]]: p_L = 10^-19 per logical qubit per logical cycle of d + 2 =
   18 code cycles (Table tab:ler, main.tex:686), so 14/(18*10^19) per block per
   code cycle; one logical measurement is one logical qubit for one logical
   cycle, p_L (ours: the paper's p_S charges N qubits for every cycle); a T
   state fails with the magic engine's p_T = 10^-11 (main.tex:561,576), a
   CCZ-type state is charged as four. The source success per useful sample is
   the paper's 0.99 (1 - 2 N_RSA sqrt((s+2)/(2^(f+1) s w1))) at s = 2, f = 29,
   w1 = 7 (Eq. shots, main.tex:914, N_RSA read as 2048), 0.92385 rounded down;
   the paper needs s + 1 = 3 useful samples. *)
let pinnacle =
  {
    paper = "pinnacle";
    toffoli = Jones_four_t;
    codes = [ ("PinnacleGB254", { per_round = q "14/180000000000000000000"; logicals = 14 }) ];
    measurement = q "1/10000000000000000000";
    ccz = q "4/100000000000";
    t = q "1/100000000000";
    source_success = q "92385/100000";
    synthesis_error = Q.zero;
    bound = q "92385/100000";
    event = "one useful sample (the paper needs s + 1 = 3 of them)";
    source = "Library/2602.11457/source/main.tex:561,576,602,686,914-923";
    assumed_source =
      Some
        "no proved source success: the paper's own sample factor 0.99 (1 - 2 N_RSA sqrt((s+2)/(2^(f+1) s \
         w1))) at our point, taken from Gidney 2025; no Lean theorem bounds this program's sample at the \
         assumed point";
    per_request_error = Some per_request;
  }

(* Zhou2025/Semantic/Compilation/StochasticSuccess.lean: a block-round at the
   memory rate C·Λ_p^-(d+1)/2 = 10^-15 and a logical measurement or |Y+> at its
   d = 27 rounds (GE2021's geRateBlock, geRateL), a CCZ-type or |T> state at the
   paper's per-CCZ target 1.6·10^-11. The source success 1 - ehTail - 2^-7 >= 0.988
   at Table II (ehB = 7), less the readout's synthesis error E <= 10^-4. *)
let zhou2025 =
  {
    paper = "zhou2025";
    toffoli = Ccz_state;
    codes = [ ("Surface", { per_round = q "1/1000000000000000"; logicals = 1 }) ];
    measurement = q "27/1000000000000000";
    ccz = q "16/1000000000000";
    t = q "16/1000000000000";
    source_success = q "988/1000";
    synthesis_error = q "1/10000";
    bound = q "9879/10000";
    event = "one recovery: ehRecoverable on the measured exponent registers";
    source = "FormalRV/Audit/Zhou2025/Semantic/Compilation/StochasticSuccess.lean (zhRate*, zh_value)";
    assumed_source = None;
    per_request_error = None;
  }

(* Jacinto2026/Semantic/Compilation/StochasticSuccess.lean: a block-round at the
   paper's Eq. (1), 2·0.05·(p/p_th)^((d+1)/2) = (1/10)(100/743)^18 at d = 35
   (jcRateBlock), a logical measurement or |Y+> at its d rounds (jcRateY), a
   CCZ-type or |T> state at factory 4's output error 2.1·10^-13. The source
   success 1 - ehTail - 2^-3 >= 0.87 (ehB = 3, the largest the runway guard admits
   at c_pad = 28), less the readout's synthesis error E <= 10^-4. *)
let jacinto2026 =
  {
    paper = "jacinto2026";
    toffoli = Ccz_state;
    codes =
      [
        ( "Surface",
          {
            per_round =
              q "100000000000000000000000000000000000/4762101499105238353439847933426647163222696431678449";
            logicals = 1;
          } );
      ];
    measurement =
      q "3500000000000000000000000000000000000/4762101499105238353439847933426647163222696431678449";
    ccz = q "21/100000000000000";
    t = q "21/100000000000000";
    source_success = q "87/100";
    synthesis_error = q "1/10000";
    bound = q "8699/10000";
    event = "one recovery: ehRecoverable on the measured exponent registers";
    source = "FormalRV/Audit/Jacinto2026/Semantic/Compilation/StochasticSuccess.lean (jcRate*, jc_value)";
    assumed_source = None;
    per_request_error = None;
  }

(* GidneyEkera2021Fixed/Semantic/Compilation/StochasticSuccess.lean, the fxRate definitions: GE2021's program at
   d = 31 under GE2021's own error laws (anc/estimate_costs.py, p = 10^-3): a block-round at
   0.1·(100p)^((d+1)/2) = 10^-17, a logical measurement or |Y+> at its d = 31 rounds, a CCZ-type or
   |T> state at the two-level factory's output error at level distances (d1, d2) = (17, 31),
   1.0188·10^-12 by compute_distillation_error, rounded up to 1.02·10^-12. The source success
   1 - ehTail - 2^-8 >= 0.9919 at the point (source_at_point), the readout's printed synthesis
   error E <= 3029·3·(29·10^-9 + 2^-28) <= 3·10^-4 (printed_budget_at_point, synthesis_at_point), and
   the bound b >= 0.9916 (noiseless_at_point). *)
let ge2021fixed =
  {
    paper = "ge2021fixed";
    toffoli = Ccz_state;
    codes = [ ("Surface", { per_round = q "1/100000000000000000"; logicals = 1 }) ];
    measurement = q "31/100000000000000000";
    ccz = q "102/100000000000000";
    t = q "102/100000000000000";
    source_success = q "9919/10000";
    synthesis_error = q "3/10000";
    bound = q "9916/10000";
    event = "one recovery: ehRecoverable on the measured exponent registers";
    source =
      "FormalRV/Audit/GidneyEkera2021Fixed/Semantic/Compilation/StochasticSuccess.lean (fxRate*, fx_value)";
    assumed_source = None;
    per_request_error = None;
  }

(* Gidney2025Fixed/Semantic/Validation/PointSuccess.lean: Gidney 2025's program at Ekerå–Håstad
   s = 1 (one recovery from one run), its hot surface code at d = 27 and its 2D-yoked cold storage
   at inner distance 13. A hot block-round at the paper's 10^-15 at d = 25 (Gidney2025's
   g25RateHot) times (100p)^((27-25)/2) = 10^-1 at p = 10^-3, the standard surface-code suppression;
   a yoked block-round at Gidney2025's 194·10^-15 at inner distance 11 times 50^-(13-11), the 2D
   fit p_L ∝ 50^-d of the yoked-surface-code paper (arXiv:2312.04522), more pessimistic than the
   gain 150 per unit distance of Gidney 2025's Figure 6; a logical measurement or |Y+> at its
   d = 27 rounds; the CCZ-type and |T> states at Gidney2025's factory rates (the factories are
   contracts that do not depend on the data distance). The source success 0.887 of the recoverable
   event at the point (rec_margin_point, under the paper's Assumption 2 for it), less the gradient
   preparation's synthesis budget 2·10^-9·32. *)
let gidney2025fixed =
  {
    paper = "gidney2025fixed";
    toffoli = Ccz_state;
    codes =
      [
        ("Surface", { per_round = q "1/10000000000000000"; logicals = 1 });
        ("YokedSurface2D_d13_w16_ws", { per_round = q "194/2500000000000000000"; logicals = 194 });
      ];
    measurement = q "27/10000000000000000";
    ccz = q "1/1000000000000";
    t = q "1/10000000";
    source_success = q "887/1000";
    synthesis_error = q "64/1000000000";
    bound = q "886999936/1000000000";
    event =
      "one recovery: Recoverable(1005, 1023, d, 2^1030, 2^1006) on the two measured frequency words (s = 1)";
    source = "FormalRV/Audit/Gidney2025Fixed/Semantic/Validation/PointSuccess.lean (point_success_fault)";
    assumed_source = None;
    per_request_error = None;
  }

(* Textbook/Resource/Logical/ErrorBudget/Shots.lean: textbook Shor on GE2021's
   architecture, at GE2021's rates (the same surface code at d = 27, the same
   AutoCCZ factories). The ideal source success 4/(300 pi^2) > 1.3509·10^-3 below
   2^2048 (four_div_300_pi_sq_gt), less the rotations' approximation error
   E <= 2.44·10^-4 (rowApproxError_rsa2048_le): b > 1.1069·10^-3
   (success_gt_of_ideal; ShotsOfTheStage.expected_shots_of_the_stage). *)
let textbook =
  {
    paper = "textbook";
    toffoli = Seven_t;
    codes = [ ("Surface", { per_round = q "1/1000000000000000"; logicals = 1 }) ];
    measurement = q "27/1000000000000000";
    ccz = q "544/10000000000000";
    t = q "544/10000000000000";
    source_success = q "13509/10000000";
    synthesis_error = q "244/1000000";
    bound = q "11069/10000000";
    event = "one recovery: the order of a mod N found from the measured exponent register";
    source =
      "FormalRV/Audit/Textbook/Resource/Logical/ErrorBudget/Shots.lean (four_div_300_pi_sq_gt, \
       success_gt_of_ideal)";
    assumed_source = None;
    per_request_error = None;
  }

(* AliceBob/Semantic/Compilation/StochasticSuccess.lean, the abRate definitions: the repetition-cat
   chip of arXiv:2610.37839 at d = 15, p_Z = 5·10^-4. A block-cycle at the paper's fit for one
   logical cycle over its d cycles, 0.12·(23·5·10^-4)^(0.99·8) <= 5.2476·10^-17 (rate_cycle_law); a
   logical measurement or |Y+> at its 15 cycles; a CCZ-type state at the |CxCxX> factory's output
   error 2.02·10^-13; a |T> state at Gidney 2025's 10^-7 (the paper has no |T> state). The source
   success 1/8 of one Ekerå–Håstad good pair at the paper's point, under the paper's Assumption 2
   (Validation/PointFault.lean, point_success_fault), less the gradient preparation's synthesis
   budget 2·10^-9·25. A |Y+> state the chip takes from a factory (9.43·10^-13) is charged as a
   |Y+> preparation: this record has no rate for it. *)
let alicebob =
  {
    paper = "alicebob";
    toffoli = Ccz_state;
    codes = [ ("RepCat15", { per_round = q "52476/1000000000000000000000"; logicals = 1 }) ];
    measurement = q "787140/1000000000000000000000";
    ccz = q "202/1000000000000000";
    t = q "1/10000000";
    source_success = q "1/8";
    synthesis_error = q "50/1000000000";
    bound = q "124999950/1000000000";
    event =
      "one good pair: the Ekerå–Håstad good pair on the two measured frequency words (the paper recovers \
       from s + 1 = 9 samples)";
    source =
      "FormalRV/Audit/AliceBob/Semantic/Validation/PointFault.lean (point_success_fault); rates: \
       FormalRV/Audit/AliceBob/Semantic/Compilation/StochasticSuccess.lean (abRate*)";
    assumed_source = None;
    per_request_error = None;
  }

(* The same program on the paper's LDPC-cat chip, the ldpcRate definitions of the same module: a
   block-cycle of a repetition block of distance 13 at 0.12·(23·5·10^-4)^(0.99·7) <= 4.3644·10^-15
   (ldpc_rate_rep_law); a cycle of the block [[5045, 1434, 16]] at its 1,434 logical qubits times
   the paper's fit for one logical qubit and one logical cycle over its 16 cycles,
   0.1·(29.8·5·10^-4)^8 (ldpc_rate_block_law); a logical measurement or |Y+> at one logical cycle
   of each layer, 13 cycles of a repetition block and 16 of a logical qubit of the block; the
   factory states and the source success as on the repetition-cat chip
   (ldpc_point_success_fault). *)
let alicebobldpc =
  {
    alicebob with
    paper = "alicebobldpc";
    codes =
      [
        ("RepCat13", { per_round = q "43644/10000000000000000000"; logicals = 1 });
        ( "LdpcCat16w717",
          { per_round = q "348368836962250700634/1000000000000000000000000000000000"; logicals = 1434 } );
      ];
    measurement = q "3789010032749128801/62500000000000000000000000000000";
    source =
      "FormalRV/Audit/AliceBob/Semantic/Validation/PointFault.lean (ldpc_point_success_fault); rates: \
       FormalRV/Audit/AliceBob/Semantic/Compilation/StochasticSuccess.lean (ldpcRate*)";
  }

let of_paper p =
  let r =
    match p with
    | "ge2021" -> ge2021
    | "gidney2025" -> gidney2025
    | "cainxu" -> cainxu
    | "cainxufixedsmallercode" -> cainxufixedsmallercode
    | "beverland" -> beverland
    | "pinnacle" -> pinnacle
    | "zhou2025" -> zhou2025
    | "jacinto2026" -> jacinto2026
    | "ge2021fixed" -> ge2021fixed
    | "gidney2025fixed" -> gidney2025fixed
    | "textbook" -> textbook
    | "alicebob" -> alicebob
    | "alicebobldpc" -> alicebobldpc
    | p -> fail ("no published rates for " ^ p)
  in
  if Q.gt r.bound (Q.sub r.source_success r.synthesis_error) then
    fail (p ^ ": the bound exceeds the source success less the synthesis error");
  r

(* The rates at a point where the .qppm makes [requests] synthesized rotation
   requests: E and b filled in where E is per request. *)
let at_point r ~requests =
  match r.per_request_error with
  | None -> r
  | Some e ->
      let synthesis_error = Q.mul e (Q.of_bigint requests) in
      let bound = Q.sub r.source_success synthesis_error in
      if Q.sign bound <= 0 then fail (r.paper ^ ": the synthesis error leaves no noiseless success");
      { r with synthesis_error; bound }

let code_rate r code =
  match List.assoc_opt code r.codes with
  | Some c -> c
  | None -> fail (r.paper ^ ": no published rate for code " ^ code)

type exposure = { block_rounds : (string * Z.t) list; measurements : Z.t; ccz_states : Z.t; t_states : Z.t }

(* (label, count, rate) for every kind of location. *)
let terms r e =
  List.map (fun (code, n) -> ("block-rounds " ^ code, n, (code_rate r code).per_round)) e.block_rounds
  @ [
      ("logical measurements and |Y+>", e.measurements, r.measurement);
      ("CCZ-type states", e.ccz_states, r.ccz);
      ("|T> states", e.t_states, r.t);
    ]

(* Λ = Σ n·q/(1-q), exactly. *)
let budget r e =
  List.fold_left
    (fun acc (_, n, rate) -> Q.add acc (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate))))
    Q.zero (terms r e)

let quantity = Gap_attribution.quantity

(* The success bound exp(-Λ)·b, the expected attempts it gives and, when the
   time of an attempt is known, the expected time. *)
let attempts_fields ?attempt_ns ~lambda ~bound () =
  let success = exp (-.Q.to_float lambda) *. Q.to_float bound in
  let attempts = 1. /. success in
  (* (Λ - ln b)/ln 10, finite where the bound itself overflows a float. *)
  let log10_attempts = (Q.to_float lambda -. log (Q.to_float bound)) /. log 10. in
  [
    ("lambda", `Assoc [ ("exact", `String (Q.to_string lambda)); ("value", `Float (Q.to_float lambda)) ]);
    ("noiseless_bound", `String (Q.to_string bound));
    ("success_lower_bound", `Float success);
    ("expected_attempts_upper_bound", `Float attempts);
    ("log10_expected_attempts_upper_bound", `Float log10_attempts);
  ]
  @
  match attempt_ns with
  | None -> []
  | Some t ->
      let hours = Q.to_float t /. 3.6e12 in
      [
        ("attempt", quantity t);
        ("expected_time_upper_bound_hours", `Float (hours *. attempts));
        ("log10_expected_time_upper_bound_hours", `Float (log10 hours +. log10_attempts));
      ]

let json r e ~attempt_ns =
  `Assoc
    ([
       ("event", `String r.event);
       ( "locations",
         `List
           (List.map
              (fun (label, n, rate) ->
                `Assoc
                  [
                    ("kind", `String label);
                    ("count", `String (Z.to_string n));
                    ("rate", `String (Q.to_string rate));
                    ("budget", `Float (Q.to_float (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate)))));
                  ])
              (terms r e)) );
     ]
    @ attempts_fields ~attempt_ns ~lambda:(budget r e) ~bound:r.bound ()
    @ [ ("rates", `String r.source) ])

(* Counts *)

let total work tag = Option.value ~default:Z.zero (List.assoc_opt tag work)
let counted tag count = { Walk_costs.tag; count }

(* The printed counts of a .qppm at the point: N_L and N_T by the leaf rule
   that prints them, the CCZ-type part of N_T, its plain |T> part (the |T>
   states outside rotation synthesis), and the synthesized rotation requests. *)
let printed_counts ?free_table_indices ~point ~arrays ~unknown_tables (file : Qppm_ast.qppm_file) =
  let leaf (p : Qppm_ast.ast) =
    match p with
    | Qppm_ast.PpmRot r ->
        [
          counted "N_L" (Gexpr.Arr ("synthBits", r.pexp));
          counted "N_T" (Gexpr.Arr ("tSynth", r.pexp));
          counted "R" (Gexpr.Lit 1);
        ]
    | Gate _ | Rot _ | FrameC _ -> fail "a circuit leaf has no printed count"
    | PrepMagic ((CczState | AutoCczState), _) ->
        [ counted "N_L" (Gexpr.Lit 0); counted "N_T" (Gexpr.Lit 1); counted "CCZ" (Gexpr.Lit 1) ]
    | p ->
        let t = Noise_count.leaf Noise_count.T p in
        [
          counted "N_L" (Gexpr.Lit (Noise_count.leaf Noise_count.L p));
          counted "N_T" (Gexpr.Lit t);
          counted "T_plain" (Gexpr.Lit t);
        ]
  in
  let profile =
    {
      Walk_costs.name = "printed noise counts";
      prices = [ ("N_L", Q.zero); ("N_T", Q.zero); ("CCZ", Q.zero); ("T_plain", Q.zero); ("R", Q.zero) ];
      ppm_leaf = leaf;
      qec_leaf = (fun _ _ _ -> fail "a .qppm has no QEC statement");
    }
  in
  let work =
    (Layer_walk.run_ppm ?free_table_indices ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile
       file)
      .totals
      .work
  in
  let n_l = total work "N_L"
  and n_t = total work "N_T"
  and ccz = total work "CCZ"
  and plain = total work "T_plain"
  and requests = total work "R" in
  if Z.lt n_t ccz then fail "CCZ-type states exceed N_T";
  ( `Assoc
      [
        ("N_L", `String (Z.to_string n_l));
        ("N_T", `String (Z.to_string n_t));
        ("CCZ_type", `String (Z.to_string ccz));
        ("T_plain", `String (Z.to_string plain));
        ("synthesized_rotation_requests", `String (Z.to_string requests));
      ],
    (n_l, ccz, Z.sub n_t ccz, plain, requests) )

(* Each source Toffoli requests the states of the paper's construction, as the
   paper counts them, so the shot count charges no state the estimate has not.
   With CCZ-type states, exactly one per Toffoli: a Toffoli compiled otherwise
   (seven |T> states, a window the selection missed) is refused. With Jones'
   construction, no CCZ-type state and four plain |T> states per Toffoli; the
   source's own T gates are plain |T> states too, so four per Toffoli is a
   lower bound on them. The textbook .qppm keeps each Toffoli's seven-T body
   (its QEC stage then takes one AutoCCZ state), and its count is charged as
   printed: no CCZ-type state and seven plain |T> states per Toffoli. *)
let toffoli_states r ~census ~ccz ~plain_t =
  match r.toffoli with
  | Ccz_state ->
      if not (Z.equal census ccz) then
        fail
          (Printf.sprintf
             "the .qppm requests %s CCZ-type states for %s source Toffolis; each Toffoli takes one"
             (Z.to_string ccz) (Z.to_string census))
  | Jones_four_t ->
      if Z.sign ccz <> 0 then
        fail
          (Printf.sprintf "the .qppm requests %s CCZ-type states; %s builds each Toffoli from four |T> states"
             (Z.to_string ccz) r.paper);
      if Z.lt plain_t (Z.mul (Z.of_int 4) census) then
        fail
          (Printf.sprintf
             "the .qppm requests %s plain |T> states for %s source Toffolis; each Toffoli takes four"
             (Z.to_string plain_t) (Z.to_string census))
  | Seven_t ->
      if Z.sign ccz <> 0 then
        fail
          (Printf.sprintf
             "the .qppm requests %s CCZ-type states; %s's .qppm builds each Toffoli from seven |T> states"
             (Z.to_string ccz) r.paper);
      if Z.lt plain_t (Z.mul (Z.of_int 7) census) then
        fail
          (Printf.sprintf
             "the .qppm requests %s plain |T> states for %s source Toffolis; each Toffoli takes seven"
             (Z.to_string plain_t) (Z.to_string census))

let toffoli_construction r =
  match r.toffoli with
  | Ccz_state -> "one CCZ-type state per Toffoli"
  | Jones_four_t -> "Jones: four |T> states per Toffoli, no CCZ-type state"
  | Seven_t -> "seven |T> states per Toffoli, no CCZ-type state"

(* The states a .qec requests at the point: CCZ-type, |T> (each rotation its
   rmagic) and |Y+> preparations. *)
let qec_counts ?free_table_indices ~point ~arrays ~unknown_tables (file : Qec_ast.qec_file) =
  let leaf _codes _formals (s : Qec_ast.stmt) =
    match s with
    | Qec_ast.Magic ((MCczState | MAutoCczState), n, _) -> [ counted "CCZ" n ]
    | Magic (MTState, n, _) -> [ counted "T" n ]
    | PpmRot r -> [ counted "T" r.rmagic ]
    | PrepState (PSYPlus, _) -> [ counted "Y" (Gexpr.Lit 1) ]
    | _ -> []
  in
  let profile =
    {
      Walk_costs.name = "requested states";
      prices = [ ("CCZ", Q.zero); ("T", Q.zero); ("Y", Q.zero) ];
      ppm_leaf = (fun _ -> fail "a .qec has no PPM leaf");
      qec_leaf = leaf;
    }
  in
  let work =
    (Layer_walk.run_qec ?free_table_indices ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile
       file)
      .totals
      .work
  in
  let ccz = total work "CCZ" and t = total work "T" and y = total work "Y" in
  ( `Assoc
      [
        ("CCZ_type", `String (Z.to_string ccz));
        ("T", `String (Z.to_string t));
        ("Y_plus", `String (Z.to_string y));
      ],
    (y, ccz, t) )

(* The volumes of a run's noise contexts a .qec states at the point, for the location bound by context
   (docs/design/STIM_LER_EXPORT.md, "The paper's own noise rule on the compiled schedule"): merges;
   block-rounds of merged extractions (a merged code's band is its blocks' checks over its rounds, fan
   members included) and of a gadget's own extractions on a block; logical measurements; requested magic
   states. Block-rounds are syndrome bits over the code's checks per round, counted in a file of one
   code. An extraction is merged when it names a block no family formal declares (a merge's bound name).
   The rounds of an extraction of one check phase (`phase=`, a yoked code's inner or outer checks) are
   counted apart, in any file: a block merged with a yoked one gets a round per phase round
   (Gidney2025's cold-to-hot transfers). *)
let qec_context_counts ?free_table_indices ~point ~arrays ~unknown_tables (file : Qec_ast.qec_file) =
  let leaf (codes : Code.block list) formals (s : Qec_ast.stmt) =
    let per = match codes with [ c ] -> Some (List.length c.Code.stabs) | _ -> None in
    let family name = List.exists (function Qec_ast.FFam (_, _, n) -> n = name | _ -> false) formals in
    match s with
    | Qec_ast.MergeOp _ | CondMerge _ -> [ counted "merges" (Gexpr.Lit 1) ]
    | MergeBatch (ts, _) -> [ counted "merges" (Gexpr.Lit (List.length ts)) ]
    | Extract (rounds, Some site) -> (
        (match site.ephase with Some _ -> [ counted "phased_rounds" rounds ] | None -> [])
        @
        match per with
        | Some per ->
            let block_rounds = Gexpr.Div (Gexpr.Sub (site.edst.hi, site.edst.lo), Gexpr.Lit per) in
            [
              counted
                (if family site.eblk.fam then "gadget_block_rounds" else "merged_block_rounds")
                block_rounds;
            ]
        | None -> [])
    | MeasLogical _ -> [ counted "logical_measurements" (Gexpr.Lit 1) ]
    | Magic ((MCczState | MAutoCczState), n, _) -> [ counted "CCZ" n ]
    | Magic (MTState, n, _) -> [ counted "T" n ]
    | PpmRot r -> [ counted "T" r.rmagic ]
    | _ -> []
  in
  let tags =
    [
      "merges";
      "merged_block_rounds";
      "gadget_block_rounds";
      "phased_rounds";
      "logical_measurements";
      "CCZ";
      "T";
    ]
  in
  let profile =
    {
      Walk_costs.name = "context volumes";
      prices = List.map (fun t -> (t, Q.zero)) tags;
      ppm_leaf = (fun _ -> fail "a .qec has no PPM leaf");
      qec_leaf = leaf;
    }
  in
  let work =
    (Layer_walk.run_qec ?free_table_indices ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile
       file)
      .totals
      .work
  in
  List.map (fun t -> (t, total work t)) tags

(* The |T> states a .qec requests, split: those it asks for as magic states
   (T gates, and the four of a four-T Toffoli) and a synthesized rotation's. *)
let qec_t_split ?free_table_indices ~point ~arrays ~unknown_tables (file : Qec_ast.qec_file) =
  let leaf _codes _formals (s : Qec_ast.stmt) =
    match s with
    | Qec_ast.Magic (MTState, n, _) -> [ counted "T" n ]
    | PpmRot r -> [ counted "R" r.rmagic ]
    | _ -> []
  in
  let profile =
    {
      Walk_costs.name = "requested |T> states";
      prices = [ ("T", Q.zero); ("R", Q.zero) ];
      ppm_leaf = (fun _ -> fail "a .qec has no PPM leaf");
      qec_leaf = leaf;
    }
  in
  let work =
    (Layer_walk.run_qec ?free_table_indices ~trip_limit:200_000_000 ~unknown_tables ~point ~arrays ~profile
       file)
      .totals
      .work
  in
  (total work "T", total work "R")

(* The register: every block of every family but LogicalAncilla, by code. *)
let register ~point (file : Qec_ast.qec_file) =
  let env = List.map (fun (k, v) -> (k, Event_index.Known (Event_index.const v))) point in
  List.fold_left
    (fun acc (f : Qec_ast.formal) ->
      match f with
      | FFam (code, size, name) when name <> "LogicalAncilla" ->
          let n = (Event_index.symbolic ~arrays:(fun _ _ -> None) ~unknown:[] env size).base in
          let prev = Option.value ~default:0 (List.assoc_opt code acc) in
          (code, prev + n) :: List.remove_assoc code acc
      | _ -> acc)
    [] file.prog_formals
  |> List.rev

let ancilla_code (file : Qec_ast.qec_file) =
  match
    List.find_map
      (function Qec_ast.FFam (code, _, "LogicalAncilla") -> Some code | _ -> None)
      file.prog_formals
  with
  | Some c -> c
  | None -> fail "no LogicalAncilla family"

(* The inputs with each tSynth[e] the |T> items of the certified word of
   depth e. A listing walks that word for a rotation of depth e whatever the
   inputs declare (Sysc_expand.walk_units registers the words' own tables);
   both signs hold the same items (checked), and a depth outside
   1..max_depth has the empty word. *)
let word_arrays arrays name e =
  if name <> "tSynth" then arrays name e
  else begin
    let n = Rotation_synthesis.t_items e false in
    if Rotation_synthesis.t_items e true <> n then
      fail (Printf.sprintf "the two words of depth %d hold different pi/8 items" e);
    Some n
  end

(* Whether every declared tSynth[e] is its word's count, so that a listing
   requests exactly the |T> states its .qec requests. *)
let tsynth_is_words ~arrays =
  List.for_all
    (fun e -> arrays "tSynth" e = word_arrays arrays "tSynth" e)
    (List.init Rotation_synthesis.max_depth (fun i -> i + 1))

(* The |T> states a listing compiled from [file] walks. *)
let listing_t_states ~point ~arrays ~unknown_tables file =
  let _, (_, _, t) = qec_counts ~point ~arrays:(word_arrays arrays) ~unknown_tables file in
  t

(* Exposures *)

let ceil_q x = Z.cdiv (Q.num x) (Q.den x)

(* A schedule of one attempt: the register for the attempt at each code's
   round, the fresh qubits for their lifetimes on the ancilla code, and the
   .qppm's counted locations. A fresh qubit is one logical qubit, charged its
   code's block rate over the logical qubits a block holds. *)
let of_schedule r ~register ~round ~attempt_ns ~ancilla_ns ~ancilla_code ~measurements ~ccz ~t =
  let fresh = Q.div ancilla_ns (Q.of_int (code_rate r ancilla_code).logicals) in
  let rounds code blocks extra =
    ceil_q (Q.div (Q.add (Q.mul (Q.of_int blocks) attempt_ns) extra) (round code))
  in
  let codes = List.sort_uniq compare (ancilla_code :: List.map fst register) in
  {
    block_rounds =
      List.map
        (fun code ->
          let blocks = Option.value ~default:0 (List.assoc_opt code register) in
          (code, rounds code blocks (if code = ancilla_code then fresh else Q.zero)))
        codes;
    measurements;
    ccz_states = ccz;
    t_states = t;
  }
