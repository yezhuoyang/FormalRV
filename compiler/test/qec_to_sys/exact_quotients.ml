(* `exact-quotients` (Exact_forms.exact_quotients, read by Sysc_lin and Sysc_prove): a quotient by a literal g of a polynomial whose
   non-constant coefficients are multiples of g is evaluated, (g*Q + r)/g = Q + r/g.

   The stride placement map `i ↦ (1 - i%3)*(t + i/3) + (i%3)%2*(y + i/3) + (i%3)/2*(c + i/3)`
   (Jacinto2026's `jcTri`) at `i = 3*k + 1` is `y + k` with the rule and an opaque atom without
   it, so two of its images are proved apart only with the rule.  Controls: the rule is off by
   default and after `reset`'s caller clears it; a false quotient is not proved; every proved
   equation and inequation is checked at 2,000 random valuations. *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then failwith ("exact quotients: " ^ label)

let rec value env e =
  match e with
  | Lit n -> n
  | Var v -> List.assoc v env
  | Add (a, b) -> value env a + value env b
  | Sub (a, b) -> max 0 (value env a - value env b)
  | Mul (a, b) -> value env a * value env b
  | Div (a, b) -> value env a / value env b
  | Mod (a, b) -> value env a mod value env b
  | _ -> failwith "unexpected expression"

let tri_at t y c i =
  let q = Div (i, Lit 3) and r = Mod (i, Lit 3) in
  Add
    ( Add (Mul (Sub (Lit 1, r), Add (Var t, q)), Mul (Mod (r, Lit 2), Add (Var y, q))),
      Mul (Div (r, Lit 2), Add (Var c, q)) )

let tri = tri_at "t" "y" "c"
let trib = tri_at "tB" "yB" "cB"

let () =
  let k = Var "k" in
  let three_k_plus r = Add (Mul (Lit 3, k), Lit r) in
  let quot7 = Div (Add (Mul (Add (k, Lit 2), Lit 3), Lit 1), Lit 3) in
  (* off by default *)
  Sysc_prove.reset ();
  Sysc_lin.reset ();
  check "off by default" (not !Exact_forms.exact_quotients);
  check "without the rule (3k + 7)/3 is an atom" (not (Sysc_prove.equal quot7 (Add (k, Lit 2))));
  check "without the rule the stride map is opaque"
    (not (Sysc_prove.equal (tri (three_k_plus 1)) (Add (Var "y", k))));
  check "without the rule the linear judge cannot separate tri(3k + 1) from y + k + 1"
    (not (Conditional_facts.known_distinct (tri (three_k_plus 1)) (Add (Var "y", Add (k, Lit 1)))));
  (* on *)
  Sysc_prove.reset ();
  Sysc_lin.reset ();
  Exact_forms.exact_quotients := true;
  let proved = ref [] in
  let eq label a b =
    check label (Sysc_prove.equal a b);
    proved := (`Eq, a, b) :: !proved
  in
  eq "(3(k + 2) + 1)/3 = k + 2" quot7 (Add (k, Lit 2));
  eq "(3k + 1)%3 = 1" (Mod (three_k_plus 1, Lit 3)) (Lit 1);
  eq "(3k + 5)/3 = k + 1" (Div (three_k_plus 5, Lit 3)) (Add (k, Lit 1));
  eq "(6k + 4)/2 = 3k + 2 (the old exact rule)"
    (Div (Add (Mul (Lit 6, k), Lit 4), Lit 2))
    (Add (Mul (Lit 3, k), Lit 2));
  eq "tri(3k) = t + k" (tri (Mul (Lit 3, k))) (Add (Var "t", k));
  eq "tri(3k + 1) = y + k" (tri (three_k_plus 1)) (Add (Var "y", k));
  eq "tri(3k + 2) = c + k" (tri (three_k_plus 2)) (Add (Var "c", k));
  (* two images apart, under the register order t + n <= y *)
  let ctx =
    Sysc_prove.extend (Sysc_prove.empty ())
      (Sysc_prove.psub
         (Sysc_prove.poly (Sysc_prove.empty ()) (Var "y"))
         (Sysc_prove.poly (Sysc_prove.empty ()) (Add (Add (Var "t", k), Lit 1))))
  in
  check "tri(3k + 1) >= tri(3k) + 1 when y >= t + k + 1"
    (Sysc_prove.geq ~ctx (tri (three_k_plus 1)) (Add (tri (Mul (Lit 3, k)), Lit 1)));
  (* the linear judge (Exact_forms.exact, which decides presences in L2) *)
  check "linear: tri(3k + 1) and y + k + 1 are distinct"
    (Conditional_facts.known_distinct (tri (three_k_plus 1)) (Add (Var "y", Add (k, Lit 1))));
  check "linear: tri(3k + 2) and c + k + 2 are distinct"
    (Conditional_facts.known_distinct (tri (three_k_plus 2)) (Add (Var "c", Add (k, Lit 2))));
  check "linear: tri(3k + 1) and y + k are not proved distinct"
    (not (Conditional_facts.known_distinct (tri (three_k_plus 1)) (Add (Var "y", k))));
  (* L2's decision (Work_demand.demand): a wire-coincidence presence decided under a unit's carried
     preconditions, with the linear judge *)
  let decided text e =
    let r = Requires.parse text in
    let ge, ne = Linear_bounds.facts_of_requires r in
    Linear_bounds.with_facts ~ge ~ne (fun () ->
        Unit_rewrites.decide_presences ~sums:true (fold (Sub (Lit 1, Sub (Lit 1, e)))))
  in
  let apart a b = Add (Sub (a, b), Sub (b, a)) in
  let order = "0 < nn ∧ nn < nL ∧ yB + nL ≤ cB ∧ cB + nL ≤ tB + 1 ∧ yB < cB ∧ cB < tB ∧ yB < tB" in
  check "[tB <> yB] is 1 under the register order" (decided order (apart (Var "tB") (Var "yB")) = Lit 1);
  check "[tri(3k + 1) <> tri(3k)] is 1 under the register order"
    (decided order (apart (trib (three_k_plus 1)) (trib (Mul (Lit 3, k)))) = Lit 1);
  check "[tri(3k + 2) <> tri(3k + 1)] is 1 under the register order"
    (decided order (apart (trib (three_k_plus 2)) (trib (three_k_plus 1))) = Lit 1);
  Exact_forms.exact_quotients := false;
  Sysc_lin.reset ();
  check "without the rule [tri(3k + 1) <> tri(3k)] is not decided"
    (decided order (apart (trib (three_k_plus 1)) (trib (Mul (Lit 3, k)))) <> Lit 1);
  Sysc_lin.reset ();
  Exact_forms.exact_quotients := true;
  check "[tri(3k + 1) <> y + k] is not decided: the two are equal"
    (decided order (apart (trib (three_k_plus 1)) (Add (Var "yB", k))) <> Lit 1);
  (* a false quotient is not proved *)
  check "(3k + 1)/3 = k + 1 is not proved"
    (not (Sysc_prove.equal (Div (three_k_plus 1, Lit 3)) (Add (k, Lit 1))));
  check "(3k + 2)/3 >= k + 1 is not proved"
    (not (Sysc_prove.geq (Div (three_k_plus 2, Lit 3)) (Add (k, Lit 1))));
  check "(2k + 1)/3 = k is not proved" (not (Sysc_prove.equal (Div (Add (Mul (Lit 2, k), Lit 1), Lit 3)) k));
  (* every proved equation, at random valuations *)
  let rng = Random.State.make [| 20261018 |] in
  for _ = 1 to 2000 do
    let env =
      [
        ("k", Random.State.int rng 50);
        ("t", Random.State.int rng 50);
        ("y", Random.State.int rng 50);
        ("c", Random.State.int rng 50);
      ]
    in
    List.iter (fun (_, a, b) -> check "a proved equation holds" (value env a = value env b)) !proved
  done;
  Exact_forms.exact_quotients := false;
  print_endline "exact_quotients: all checks pass"
