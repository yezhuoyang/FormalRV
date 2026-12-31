(* What to simulate and how to scale it (docs/design/STIM_LER_EXPORT.md, "What to simulate"):
   the census of round contexts and the statistics and extrapolations of Ler_fit.

   Census, on a listing built here: a gadget repeats a round on one block every 1,175 ns over a spatial
   fan-out (the fan-out's period is not the interval), calls it twice per trip of a 3,000 ns loop (the
   interval is the longer gap), calls it once outside any loop (its callers set the interval), and the
   maintenance spec repeats it every round; the worst context is the longest interval.
   Statistics: Clopper-Pearson bounds against closed forms and a tabulated value, the per-round map,
   a distance fit that recovers its law, the pinned bound and its premise, sinter's CSV, the location
   bound by context. *)
open Formalrv_compile
module F = Ler_fit
module C = Context_census

let check name ok = if not ok then failwith ("sys_stim_scale: " ^ name)
let close ?(tol = 1e-9) a b = Float.abs (a -. b) <= tol *. Float.max 1. (Float.abs b)

let () =
  (* ── census ── *)
  let lit n = Gexpr.Lit n and v x = Gexpr.Var x in
  let call ?(at = 0) block = Sys_ast.Call ("surfaceRound", [ block; v "abase"; v "cbase" ], lit at) in
  let seq l = List.fold_left (fun a b -> Sys_ast.Seq (a, b)) Sys_ast.Skip l in
  let body =
    seq
      [
        (* every 1,175 ns, three blocks at once: the fan-out over k is spatial *)
        Sys_ast.ForRange
          ( "r",
            lit 0,
            lit 27,
            lit 1175,
            Sys_ast.ForRange ("k", lit 0, lit 3, lit 0, call (Gexpr.Mul (lit 9, v "k"))) );
        (* twice per 3,000 ns trip, at 0 and 1,100: gaps 1,100 and 1,900 *)
        Sys_ast.ForRange ("s", lit 0, lit 5, lit 3000, seq [ call (lit 90); call ~at:1100 (lit 90) ]);
        (* once, no loop *)
        call (lit 99);
        (* a one-trip loop repeats nothing *)
        Sys_ast.ForRange ("u", lit 0, lit 1, lit 50000, call (lit 98));
      ]
  in
  let round =
    {
      Sys_ast.gname = "surfaceRound";
      gformals = [ "dbase"; "abase"; "cbase" ];
      gspan = lit 1075;
      gbody = Sys_ast.Skip;
      gtotals = { Sys_ast.t_data = lit 9; t_anc = lit 8; t_c = lit 0; t_syn = lit 8 };
    }
  in
  let user = { round with Sys_ast.gname = "adder"; gbody = body } in
  let base = Sys_text_input.read (Test_support.repo "FormalRV/Examples/QParamPPM/ZZmerge.sysprog") in
  let file = { base.Sys_text_input.file with Sys_ast.gadgets = [ round; user ]; body = Sys_ast.Skip } in
  let raw =
    "spec maintenance:\n\
    \  resource { block_qubits: 9 total, round: 1075 ns, decoders: 1 total }\n\
    \  round_body surfaceRound(0, 0, 0)\n"
  in
  let cs = C.census file ~raw ~units:(fun n -> n = "surfaceRound") in
  let find caller iv = List.exists (fun (c : C.context) -> c.caller = caller && c.interval = iv) cs in
  check "the repeating loop's period, not the fan-out's" (find "adder" (C.Every 1175));
  check "two calls per trip: the longer gap" (find "adder" (C.Every 1900));
  check "a call no loop repeats"
    (find "adder" C.Single && List.length (List.filter (fun (c : C.context) -> c.interval = C.Single) cs) = 1);
  check "maintenance repeats every round" (find "maintenance" (C.Every 1075));
  check "the fan-out's sites count once each"
    (List.exists (fun (c : C.context) -> c.interval = C.Every 1175 && c.sites = 1) cs);
  check "the worst context is the longest interval" (C.worst cs = [ ("surfaceRound", 1900) ]);
  check "spans are read" (List.for_all (fun (c : C.context) -> c.span_ns = Some 1075) cs);
  check "no maintenance block, no maintenance context"
    (not
       (List.exists
          (fun (c : C.context) -> c.caller = "maintenance")
          (C.census file ~raw:"" ~units:(fun n -> n = "surfaceRound"))));

  (* ── statistics ── *)
  check "no failure: 1 - alpha^(1/n)"
    (close (F.clopper_pearson_upper ~n:1000 ~k:0 ~conf:0.999) (1. -. (0.001 ** 0.001)));
  check "1 failure in 10 at 95%: 0.3942"
    (Float.abs (F.clopper_pearson_upper ~n:10 ~k:1 ~conf:0.95 -. 0.3942) < 1e-4);
  check "the bound lies above the estimate"
    (F.clopper_pearson_upper ~n:100000 ~k:37 ~conf:0.999 > 37. /. 100000.);
  let eps = 1.3e-4 and r = 27 in
  let shot = (1. -. ((1. -. (2. *. eps)) ** float r)) /. 2. in
  check "per-round rate inverts r independent rounds" (close ~tol:1e-9 (F.per_round ~rounds:r shot) eps);
  (* the distance law is recovered *)
  let law d = 0.03 /. (4. ** (float (d + 1) /. 2.)) in
  let f = F.fit_distance (List.map (fun d -> (d, law d)) [ 3; 5; 7; 9 ]) in
  check "Lambda recovered" (close ~tol:1e-9 f.lambda 4. && close ~tol:1e-9 f.prefactor 0.03);
  check "extrapolated to d = 27" (close ~tol:1e-6 (f.predict 27) (law 27));
  check "points without failures are left out" ((F.fit_distance [ (3, law 3); (5, law 5); (7, 0.) ]).used = 2);
  (* the pinned bound: eps = c lam^t (1 + lam/10) has g nondecreasing and the bound covers eps(1) *)
  let t = 7 and c = 2e-9 in
  let e lam = c *. (lam ** float t) *. (1. +. (lam /. 10.)) in
  let pb = F.pinned_bound ~circuit_distance:14 (List.map (fun l -> (l, e l, e l)) [ 2.; 3.; 4. ]) in
  check "t = ceil(d_c / 2)" (pb.t = 7);
  check "the premise holds on these samples" pb.monotone;
  check "the bound covers the rate at lam = 1" (pb.bound >= e 1. && pb.from_lambda = 2.);
  let bent = F.pinned_bound ~circuit_distance:14 [ (2., 1e-3, 1e-3); (3., 1e-3, 1e-3) ] in
  check "a rate flatter than lam^t contradicts the premise" (not bent.monotone);
  let saturated =
    F.pinned_bound ~circuit_distance:14 (List.map (fun l -> (l, e l, e l)) [ 2.; 3. ] @ [ (8., 0.5, 0.5) ])
  in
  check "a saturated point above the one used is not held to the premise"
    (saturated.monotone && saturated.from_lambda = 2.);
  (* sinter's CSV *)
  let csv =
    "     shots,    errors,  discards, seconds,decoder,strong_id,json_metadata,custom_counts\n\
    \      4369,       869,         0,   \
     0.010,pymatching,2ab4,\"{\"\"b\"\":\"\"Z\"\",\"\"d\"\":5,\"\"r\"\":5,\"\"lam\"\":2.5}\",\n"
  in
  (match F.read_sinter_csv csv with
  | [ p ] ->
      check "CSV fields and metadata"
        (p.shots = 4369 && p.errors = 869 && p.d = 5 && p.rounds = 5 && p.lam = 2.5
        && List.assoc "b" p.meta = "Z")
  | _ -> check "one CSV row" false);
  let resume =
    "shots,errors,decoder,json_metadata\n\
     10,1,pymatching,\"{\"\"d\"\":5,\"\"r\"\":5}\"\n\
     30,2,pymatching,\"{\"\"d\"\":5,\"\"r\"\":5}\"\n\
     7,0,pymatching,\"{\"\"d\"\":7,\"\"r\"\":7}\"\n"
  in
  (match F.read_sinter_csv resume with
  | [ a; b ] -> check "a resume file's batches add up" (a.shots = 40 && a.errors = 3 && a.d = 5 && b.shots = 7)
  | _ -> check "two points from three rows" false);
  check "metadata without d is refused"
    (match F.read_sinter_csv "shots,errors,json_metadata\n10,1,\"{\"\"r\"\":3}\"\n" with
    | _ -> false
    | exception F.Fit_error _ -> true);
  (* the location bound by context: one fit per context; a term charges its volume the upper-fit rate
     of the worse matching basis at the target; a selector that matches nothing is refused *)
  let rated kind b a d =
    {
      F.pt =
        {
          F.meta = [ ("kind", kind); ("b", b); ("d", string_of_int d); ("r", string_of_int d) ];
          shots = 1;
          errors = 1;
          d;
          rounds = d;
          lam = 1.;
        };
      eps = a *. (10. ** (-.float (d + 1) /. 2.));
      eps_upper = 1.5 *. a *. (10. ** (-.float (d + 1) /. 2.));
    }
  in
  let pts =
    List.concat_map
      (fun d -> [ rated "mem" "Z" 0.1 d; rated "mem" "X" 0.2 d; rated "merge" "X" 4. d ])
      [ 5; 7; 9 ]
  in
  let fs = F.fits pts in
  check "one fit per context" (List.length fs = 3);
  check "contexts leave out d and r" (List.for_all (fun (f : F.fitted) -> not (List.mem_assoc "d" f.ctx)) fs);
  let mem = F.charge ~target:27 fs { F.tname = "rounds"; volume = 1e15; select = [ ("kind", "mem") ] } in
  check "the worse basis is charged" (List.assoc "b" mem.from = "X");
  check "volume times the upper-fit rate" (close ~tol:1e-6 mem.l (1e15 *. 1.5 *. 0.2 *. 1e-14));
  check "the estimate beside it" (close ~tol:1e-6 mem.rate_estimate (0.2 *. 1e-14));
  let merge = F.charge ~target:27 fs { F.tname = "merges"; volume = 1e12; select = [ ("kind", "merge") ] } in
  check "terms add up" (close ~tol:1e-6 (mem.l +. merge.l) (3. +. (1e12 *. 1.5 *. 4. *. 1e-14)));
  check "a selector that matches nothing is refused"
    (match F.charge ~target:27 fs { F.tname = "x"; volume = 1.; select = [ ("kind", "cnot") ] } with
    | _ -> false
    | exception F.Fit_error _ -> true);
  (* the graph-like distance as Stim's shortest_graphlike_error counts it: a component of no detector
     inside a decomposed error is left out, an error of no detector alone is distance 1; detector lines
     without coordinates are read *)
  let dist text = Dem_distance.distance (Dem_distance.parse text) in
  check "a bare observable inside a decomposition is not an error by itself"
    (dist "error(0.1) D0 ^ L0\nerror(0.1) D0 D1\nerror(0.1) D1\ndetector D0\ndetector D1\n" = None);
  check "an error of no detector is distance 1" (dist "error(0.1) L0\nerror(0.1) D0\ndetector D0\n" = Some 1);
  check "a path through the detectors"
    (dist "error(0.1) D0 L0\nerror(0.1) D0 D1\nerror(0.1) D1\ndetector(0, 1) D0\ndetector D1\n" = Some 3);
  print_endline "sys_stim_scale: ok"
