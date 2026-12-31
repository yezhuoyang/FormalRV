(* Sysc_lin's refuting points: a simplex run with no certificate leaves a point, and a later
   question the point refutes is answered "no" without a run.

   The answer of `farkas` is the simplex's on every question: 4,000 random questions over three
   atoms are asked with the points and of the simplex alone (`simplex_alone`), and the family is
   such that both answers occur and the points answer many.  Controls: a point answers only
   where it satisfies the question's own facts (a fact that excludes the kept point: the
   simplex runs, and finds the certificate the contradiction gives); a point with a negative
   value, or one that does not refute its problem, is not admitted; the points do not outlive
   a pass (`reset`). *)
open Formalrv_compile

let check label ok = if not ok then failwith ("simplex points: " ^ label)

let () =
  let open Linear_facts in
  let open Farkas_certificates in
  let reset = Sysc_lin.reset in
  reset ();
  let x k c : form = ([ ("x", k) ], c) in
  (* 1 <= x <= 5 *)
  let facts = [ x 1 (-1); x (-1) 5 ] in
  check "x >= 6 has no certificate" (not (farkas facts (x 1 (-6))));
  check "the run left a point"
    (!simplex_runs = 1 && !points_kept = 1 && !points_rejected = 0 && List.length !points = 1);
  check "x >= 7 is answered by the point, without a run"
    ((not (farkas facts (x 1 (-7)))) && !simplex_runs = 1 && !point_answers = 1);
  check "x >= 1 is certified, by a run" (farkas facts (x 1 (-1)) && !simplex_runs = 2 && !point_answers = 1);
  (* a fact the kept point does not satisfy: x >= 6 with 1 <= x <= 5 is a contradiction, which
     certifies anything; the point (x <= 5) must not answer *)
  let runs = !simplex_runs in
  check "a point answers only under facts it satisfies"
    (farkas (x 1 (-6) :: facts) (x 1 (-7)) && !simplex_runs = runs + 1);
  (* admission *)
  let pt y0 v = { at0 = Q.of_int y0; at = Atoms.singleton "x" (Q.of_int v) } in
  let kept = !points_kept in
  check "a point that refutes its problem is admitted"
    (admit_point (pt 1 2) facts (x 1 (-3)) && !points_kept = kept + 1);
  check "a point with a negative value is not"
    ((not (admit_point (pt 1 (-1)) [] (x 1 0))) && !points_kept = kept + 1);
  check "nor one that breaks a fact of its problem" (not (admit_point (pt 1 9) facts (x (-1) 8)));
  check "nor one at which the form is not negative" (not (admit_point (pt 1 2) facts (x 1 (-2))));
  check "and they are counted" (!points_rejected = 3);
  (* the simplex's answer on every question *)
  reset ();
  let rng = Random.State.make [| 20261011 |] in
  let int lo hi = lo + Random.State.int rng (hi - lo + 1) in
  let form () : form =
    ( List.filter (fun (_, k) -> k <> 0) [ ("x", int (-3) 3); ("y", int (-3) 3); ("z", int (-2) 2) ],
      int (-6) 6 )
  in
  let yes = ref 0 and no = ref 0 in
  for _ = 1 to 400 do
    (* one fact context, ten questions: as the prover asks *)
    let gs = List.init (int 1 5) (fun _ -> form ()) in
    for _ = 1 to 10 do
      let f = form () in
      let alone = simplex_alone gs f in
      check "the answer with the points is the simplex's" (farkas gs f = alone);
      if alone then incr yes else incr no
    done
  done;
  check "both answers occur" (!yes >= 200 && !no >= 200);
  check "the points answered many, and every one was admitted"
    (!point_answers >= !no / 2 && !points_rejected = 0);
  check "a point answers only a no" (!point_answers + !points_kept <= !no);
  let answered = !point_answers in
  reset ();
  check "the points do not outlive a pass" (!points = [] && !point_answers = 0 && !simplex_runs = 0);
  Printf.printf
    "ok   simplex points: %d questions (%d yes, %d no), %d answered by a kept point; admission and the fact \
     control\n"
    (!yes + !no) !yes !no answered
