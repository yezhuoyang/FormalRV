open Formalrv_compile
open Gexpr

let check name value = if not value then failwith ("index equivalence: " ^ name)
let nonzero a = Sub (Lit 1, Sub (Lit 1, a))
let distance a b = Add (Sub (a, b), Sub (b, a))

let () =
  let a, b, i, base = (Var "a", Var "b", Var "i", Var "base") in
  let local = nonzero (distance (Add (b, i)) a) in
  let moved = nonzero (distance (Add (base, a)) (Add (Add (base, b), i))) in
  let expected = Mul (Add (local, Lit 2), Lit 19656) in
  let actual = Mul (Add (Add (Lit 1, moved), Lit 1), Lit 19656) in
  check "translated GE2021 parent count" (Index_equivalence.equal expected actual);
  check "off-by-one count rejected" (not (Index_equivalence.equal expected (Add (actual, Lit 1))));
  check "different parent offset rejected"
    (not (Index_equivalence.equal (Sub (Add (base, a), Add (base, b))) (Sub (a, Add (b, Lit 1)))));
  check "monus cannot reassociate" (not (Index_equivalence.equal (Sub (Sub (a, b), i)) (Sub (a, Sub (b, i)))));
  check "monus cannot commute" (not (Index_equivalence.equal (Sub (a, b)) (Sub (b, a))));
  check "zero factors do not justify cancellation" (not (Index_equivalence.equal (Mul (a, b)) b));
  check "multiplicative residuals are retained"
    (not (Index_equivalence.equal (Sub (Mul (a, b), Mul (a, i))) (Sub (b, i))));
  let rng = Random.State.make [| 2021; 27; 19656 |] in
  let rec term depth =
    if depth = 0 then [| a; b; i; Lit 0; Lit 1; Lit 3 |].(Random.State.int rng 6)
    else
      let x = term (depth - 1) and y = term (depth - 1) in
      match Random.State.int rng 5 with
      | 0 -> Add (x, y)
      | 1 -> Sub (x, y)
      | 2 -> Mul (x, y)
      | 3 -> Div (x, Add (Lit 1, y))
      | _ -> Mod (x, Add (Lit 1, y))
  in
  let samples = List.init 100 (fun _ -> term 2) in
  let environments =
    List.init 64 (fun k -> function
      | "a" -> k mod 4
      | "b" -> k / 4 mod 4
      | "i" -> k / 16
      | _ -> failwith "undeclared test variable")
  in
  List.iter
    (fun x ->
      List.iter
        (fun y ->
          if Index_equivalence.equal x y then
            List.iter
              (fun env ->
                check "accepted pair agrees at every test valuation" (idx_eval env x = idx_eval env y))
              environments;
          check "common-offset cancellation"
            (Index_equivalence.equal (Sub (Add (base, x), Add (y, base))) (Sub (x, y))))
        samples)
    samples;
  (* Thirty shared doublings are represented by 31 nodes, not a billion terms. *)
  let rec double n x = if n = 0 then x else double (n - 1) (Add (x, x)) in
  check "compressed repeated sum" (Index_equivalence.equal (Sub (Add (double 30 a, b), double 30 a)) b);
  print_endline "Index equivalence: GE2021 relocation, refusals, 10000 pairs, shared DAG passed"
