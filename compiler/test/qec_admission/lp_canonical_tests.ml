(* Tests of Lp_canonical: the canonical basis of lifted-product codes against the worked examples of
   arXiv:2607.28605v2, the criterion on Cain-Xu's exact seeds, and the controls a wrong basis must fail. *)
open Formalrv_compile

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)
  else Printf.printf "ok   %s\n%!" name

let canonical_exn ?pivots s = match Lp_canonical.canonical ?pivots s with Ok c -> c | Error m -> failwith m

let wf (b : Code.block) =
  let r = Code.check_wf b in
  if not r.Code.wf_ok then List.iter print_endline r.Code.wf_notes;
  r.Code.wf_ok

(* the single-qubit meeting of a canonical pair and the disjointness of every other pair (Proposition
   main-property-canonical-basis (i)), on supports *)
let pairing_exact (c : Lp_canonical.canonical) =
  let r = Lp_canonical.grid c and l = c.Lp_canonical.cseed.Lp_canonical.l in
  let cells =
    List.concat (List.init l (fun t -> List.concat (List.init r (fun i -> List.init r (fun j -> (i, j, t))))))
  in
  let nq = Lp_canonical.qubits c.Lp_canonical.cseed in
  let zs = List.map (fun (i, j, t) -> Surgery_algebra.bits_of nq (Lp_canonical.zbar c i j t)) cells in
  let ok = ref true in
  List.iteri
    (fun a (i, j, t) ->
      let x = Surgery_algebra.bits_of nq (Lp_canonical.xbar c i j t) in
      List.iteri
        (fun b z ->
          let meet = Surgery_algebra.popcount_and x z in
          if meet <> if a = b then 1 else 0 then ok := false)
        zs)
    cells;
  !ok

let () =
  (* the paper's toy code LP^{2x4}_5 = [[100, 26, 4]]: G_A of the example after Theorem main-canonical-LP-basis *)
  let toy = Lp_canonical.find_named "toy" in
  let c = canonical_exn ~pivots:[ 2; 3 ] toy in
  check "toy: information columns 0, 1" (c.Lp_canonical.info = [ 0; 1 ]);
  (* row 0 is the paper's (1, 0, 1+x^3+x^4, x^3+x^4) up to the kernel of the pivot block, chi (1, 1): both have weight 6 *)
  check "toy: G_A row 0 = (1, 0, 1+x^3+x^4, x^3+x^4) or its other representative (1, 0, x+x^2, 1+x+x^2)"
    (c.Lp_canonical.w.(0) = [| [ 0; 3; 4 ]; [ 3; 4 ] |] || c.Lp_canonical.w.(0) = [| [ 1; 2 ]; [ 0; 1; 2 ] |]);
  check "toy: G_A row 1 = (0, 1, 1+x^4, x^4)" (c.Lp_canonical.w.(1) = [| [ 0; 4 ]; [ 4 ] |]);
  check "toy: 20 canonical pairs" (Lp_canonical.canonical_count c = 20);
  check "toy: canonical pairs meet on one qubit, others are disjoint" (pairing_exact c);
  let b = Lp_canonical.block ~name:"Toy" ~d:4 c in
  check "toy: [[100, 26]] with 6 residual pairs" (b.Code.n = 100 && b.Code.k = 26);
  check "toy: the declared block is well formed (commutation, rank, symplectic pairing)" (wf b);

  (* the four co-designed codes: parameters, canonical codeword weights and gamma_A as the paper states them *)
  List.iter
    (fun (nm, n, k, wt, gamma, pivots) ->
      let s = Lp_canonical.find_named nm in
      let c = canonical_exn ~pivots s in
      let b = Lp_canonical.block ~name:nm ~d:wt c in
      check
        (Printf.sprintf "%s: [[%d, %d]], no residual pair" nm n k)
        (b.Code.n = n && b.Code.k = k && c.Lp_canonical.full);
      check
        (Printf.sprintf "%s: canonical codewords of weight %d" nm wt)
        (List.for_all
           (fun i -> Lp_canonical.codeword_weight c i = wt)
           (List.init (Lp_canonical.grid c) Fun.id));
      check
        (Printf.sprintf "%s: gamma_A = %d" nm gamma)
        ((Lp_canonical.soundness c).Lp_canonical.gamma = Some gamma);
      check (Printf.sprintf "%s: pairs meet on one qubit" nm) (pairing_exact c);
      check (Printf.sprintf "%s: well formed" nm) (wf b))
    [
      ("C36", 468, 36, 20, 4, [ 0; 1 ]);
      ("C28", 952, 112, 17, 4, [ 0; 1; 2 ]);
      ("C16", 320, 64, 10, 3, [ 0; 1 ]);
      ("C20", 680, 80, 13, 3, [ 0; 1; 2 ]);
    ];

  (* the C36 canonical codeword is the paper's Eq. saturating-C36-codeword *)
  let c36 = canonical_exn ~pivots:[ 0; 1 ] (Lp_canonical.find_named "C36") in
  check "C36: g1 = x^8+x^13+x^16+x^17" (c36.Lp_canonical.w.(0).(0) = [ 8; 13; 16; 17 ]);
  check "C36: g2 of weight 15"
    (c36.Lp_canonical.w.(0).(1) = [ 0; 1; 6; 8; 9; 10; 11; 13; 16; 17; 19; 24; 27; 28; 29 ]);

  (* Cain-Xu's LP24 seed: 31 of the 35 pivot choices are admissible, so the criterion holds on the exact seed *)
  let lp24 = Lp_canonical.find_named "LP24" in
  let adm = Lp_canonical.admissible lp24 in
  check "LP24: rank B(A) = 271 and 31 admissible pivot choices of 35"
    (List.length adm = 31
    && List.for_all (fun c -> c.Lp_canonical.rank_a = 271 && not c.Lp_canonical.full) adm);
  check "LP24: pivot columns {0, 1, 5} are refused"
    (Result.is_error (Lp_canonical.canonical ~pivots:[ 0; 1; 5 ] lp24));
  let c24 = canonical_exn lp24 in
  check "LP24: 1,456 canonical pairs of weight at most 126"
    (Lp_canonical.canonical_count c24 = 1456
    && List.for_all (fun i -> Lp_canonical.codeword_weight c24 i <= 126) (List.init 4 Fun.id));
  check "LP24: monomial seed, no syndrome of weight 1"
    ((Lp_canonical.soundness c24).Lp_canonical.lambda_lower = 2);

  (* controls: the paper's non-canonical code (Counter-Example non-canonical-LP is LP_3(A, B) with B not A*; its
     A alone has no admissible pivot); a corrupted basis is refused by the loader's own checks *)
  let bad = Lp_canonical.seed ~name:"noncanonical" ~l:3 [ [ [ 0; 1 ]; [ 0; 1; 2 ] ] ] in
  check "A = (1+x, 1+x+x^2), l = 3: no canonical basis" (Result.is_error (Lp_canonical.canonical bad));
  let b36 = Lp_canonical.block ~name:"C36" ~d:20 c36 in
  let swap = { b36 with Code.log_z = (match b36.Code.log_z with a :: b :: r -> b :: a :: r | r -> r) } in
  check "C36 with two Z rows exchanged is refused" (not (Code.check_wf swap).Code.wf_ok);
  let cut =
    {
      b36 with
      Code.log_x =
        (match b36.Code.log_x with a :: r -> { a with Code.sites = List.tl a.Code.sites } :: r | r -> r);
    }
  in
  check "C36 with a site removed from a logical X is refused" (not (Code.check_wf cut).Code.wf_ok);

  (* the declared symmetry is the code's shift: checked by the admission rule A-Y1 *)
  let y = Lp_canonical.symmetry ~name:"sigma" ~code:"C36" c36 in
  check "C36: the shift is a declared symmetry (A-Y1)"
    (try
       Qec_surgery_certificate.check_symmetry [ b36 ] y;
       true
     with Qec_surgery_certificate.Invalid m ->
       print_endline m;
       false);

  if !failures > 0 then (
    Printf.printf "%d failure(s)\n" !failures;
    exit 1)
  else print_endline "lp_canonical: all checks passed"
