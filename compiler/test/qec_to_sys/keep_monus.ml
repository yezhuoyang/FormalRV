(* K6 keys a nest of truncated subtractions as one subtraction.

   `(x - a) - b` is `x - (a + b)` for naturals a, b under truncated subtraction, so the two
   spellings get one key (P5 wrote a fresh |Y+> block of Gidney2025's `gidneyCompare` at
   `287025*((n - 1) - 1)`, the listing prints `287025*(n - 2)`; in GE2021's inverse QFT read cut by
   `distance-loops` the allocated program holds `(q - (q - z)) - 1`, the listing `q - (1 + (q - z))`).
   Controls: different literals keep different keys, `(n - 1) + 1`, which is 1 at n = 0, is not
   keyed as `n`, and `x - (a - b)` is not keyed as `(x - a) + b`.
   K6 also keys `(c*x)/d` as `(c/d)*x` when d divides c (P6 folds Pinnacle's `2^(2*w3 - 2*w3/2)` to
   `2^w3`, the allocated program keeps `2*w3/2`); `(3*n)/2` and `(2*n + 1)/2` keep their keys.
   The nested folds, the cancelled common part, the literal base to a sum and the exact quotient are
   the staged option `normal-keys` (off unless named): without it the keys are main's. *)
open Formalrv_compile
open Gexpr

let check label ok =
  if not ok then (
    Printf.printf "FAIL keep monus: %s\n" label;
    exit 1)

let n = Var "n"
let key = Canonical_keys.ck
let nest_key e = Canonical_keys.with_nest_keys (fun () -> Canonical_keys.ck e)

(* `normal-keys` switched with the keys' memos cleared, as a compile starts *)
let normal_keys on =
  Sysc_lin.reset ();
  Sysc_keep.reset ();
  Linear_facts.normal_keys := on

let () =
  normal_keys false;
  check "(n - 1) - 1 is n - 2" (key (Sub (Sub (n, Lit 1), Lit 1)) = key (Sub (n, Lit 2)));
  check "under a product"
    (key (Mul (Lit 287025, Sub (Sub (n, Lit 1), Lit 1))) = key (Mul (Lit 287025, Sub (n, Lit 2))));
  check "three deep" (key (Sub (Sub (Sub (n, Lit 2), Lit 3), Lit 4)) = key (Sub (n, Lit 9)));
  check "n - 2 is not n - 1" (key (Sub (n, Lit 2)) <> key (Sub (n, Lit 1)));
  check "(n - 1) + 1 is not n" (key (Add (Sub (n, Lit 1), Lit 1)) <> key n);
  (* symbolic subtrahends (GE2021's cut inverse QFT read), under K6's second reading *)
  let q = Var "q" and z = Var "z" and a = Var "a" and b = Var "b" in
  (* plain keys agree as well since the normal form folds a truncated subtraction of one into it
     (Polynomial_forms.poly, a lookup on memoized forms: no node is rebuilt, which is what made the nest
     reading too slow for every key) *)
  check "control: without `normal-keys` plain keys keep the two spellings apart (main's keys)"
    (key (Sub (Sub (q, Sub (q, z)), Lit 1)) <> key (Sub (q, Add (Lit 1, Sub (q, z)))));
  normal_keys true;
  check "plain keys agree on the two spellings"
    (key (Sub (Sub (q, Sub (q, z)), Lit 1)) = key (Sub (q, Add (Lit 1, Sub (q, z)))));
  check "(q - (q - z)) - 1 is q - (1 + (q - z))"
    (nest_key (Sub (Sub (q, Sub (q, z)), Lit 1)) = nest_key (Sub (q, Add (Lit 1, Sub (q, z)))));
  check "(n - a) - b is n - (b + a)" (nest_key (Sub (Sub (n, a), b)) = nest_key (Sub (n, Add (b, a))));
  check "((n - a) - 1) - b is n - (a + b + 1)"
    (nest_key (Sub (Sub (Sub (n, a), Lit 1), b)) = nest_key (Sub (n, Add (Add (a, b), Lit 1))));
  check "(n - a) - b is not n - a" (nest_key (Sub (Sub (n, a), b)) <> nest_key (Sub (n, a)));
  check "n - (a - b) is not (n - a) + b" (nest_key (Sub (n, Sub (a, b))) <> nest_key (Add (Sub (n, a), b)));
  check "the literal nests have the same key in both readings"
    (nest_key (Sub (Sub (n, Lit 1), Lit 1)) = key (Sub (n, Lit 2)));
  (* exact division of a multiple *)
  let w3 = Var "w3" in
  let two_w3 = Mul (Lit 2, w3) in
  check "(2*w3)/2 is w3" (key (Div (two_w3, Lit 2)) = key w3);
  check "2^(2*w3 - 2*w3/2) is 2^w3"
    (key (Pow (Lit 2, Sub (two_w3, Div (two_w3, Lit 2)))) = key (Pow (Lit 2, w3)));
  check "Pinnacle's |Y+> operand, as the allocated program and the listing write it"
    (key
       (Add
          ( Add (Lit 30122, Mul (Mul (Lit 49247, Pow (Lit 2, Sub (two_w3, Div (two_w3, Lit 2)))), Var "q8")),
            Add (Mul (Lit 49247, Var "q9"), Var "rv_anc") ))
    = key
        (Add
           ( Add
               ( Add (Mul (Lit 49247, Mul (Var "q8", Pow (Lit 2, w3))), Mul (Lit 49247, Var "q9")),
                 Var "rv_anc" ),
             Lit 30122 )));
  check "(6*n)/3 is 2*n" (key (Div (Mul (n, Lit 6), Lit 3)) = key (Mul (Lit 2, n)));
  check "(3*n)/2 is not n" (key (Div (Mul (Lit 3, n), Lit 2)) <> key n);
  check "(2*n + 1)/2 is not n" (key (Div (Add (two_w3, Lit 1), Lit 2)) <> key w3);
  (* the nest step keeps the value: random expressions over literals, three variables, sums,
     differences, products, quotients and remainders (by a nonzero divisor), each rebuilt and
     evaluated at random naturals; and two random expressions with one nest key have one value *)
  Random.init 2026;
  let vars = [| "n"; "a"; "b" |] in
  let rec gen d =
    if d = 0 || Random.int 4 = 0 then if Random.bool () then Lit (Random.int 6) else Var vars.(Random.int 3)
    else
      match Random.int 6 with
      | 0 -> Add (gen (d - 1), gen (d - 1))
      | 1 | 2 -> Sub (gen (d - 1), gen (d - 1))
      | 3 -> Mul (gen (d - 1), gen (d - 1))
      | 4 -> Div (gen (d - 1), Add (gen (d - 1), Lit 1))
      | _ -> Mod (gen (d - 1), Add (gen (d - 1), Lit 1))
  in
  let points =
    List.init 12 (fun _ ->
        let v = Array.init 3 (fun _ -> Random.int 9) in
        fun x -> match x with "n" -> v.(0) | "a" -> v.(1) | "b" -> v.(2) | _ -> raise Not_found)
  in
  let value env e = idx_eval env e in
  let same_value e e' = List.for_all (fun env -> value env e = value env e') points in
  let exprs = List.init 400 (fun _ -> gen 5) in
  check "merge_monus_nest keeps the value of 400 random expressions"
    (List.for_all (fun e -> same_value e (Canonical_keys.merge_monus_nest e)) exprs);
  let multiples =
    List.concat_map
      (fun d ->
        List.concat_map
          (fun k ->
            List.init 6 (fun _ ->
                let x = gen 4 in
                Div (Mul (Lit (k * d), x), Lit d)))
          (List.init 5 Fun.id))
      [ 1; 2; 3; 4; 7 ]
  in
  check "merge_monus keeps the value of 150 exact divisions of multiples"
    (List.for_all (fun e -> same_value e (Canonical_keys.merge_monus e)) multiples);
  let keyed = List.map (fun e -> (nest_key e, e)) exprs in
  check "equal nest keys have equal values"
    (List.for_all (fun (k, e) -> List.for_all (fun (k', e') -> k <> k' || same_value e e') keyed) keyed);
  (* the flag: plain keys again after a reading under the nest identity, also when it raises *)
  (try ignore (Canonical_keys.with_nest_keys (fun () -> failwith "raised inside")) with Failure _ -> ());
  check "the plain keys are back after a raise" (not !Canonical_keys.nest_keys);
  (* a pass starts with no nest key: `reset` clears the flag and the memo *)
  ignore (nest_key (Sub (Sub (n, a), b)));
  check "the nest memo holds a key" (Hashtbl.length Canonical_keys.ck_nest_memo > 0);
  Canonical_keys.nest_keys := true;
  Sysc_keep.reset ();
  check "reset clears the nest memo and the flag"
    (Hashtbl.length Canonical_keys.ck_nest_memo = 0 && not !Canonical_keys.nest_keys);
  (* a shared graph of doubling sums, 2^60 leaves as a tree: `merge_monus` visits each node once
     (a tree walk never ended: GE2021's P6 ran for hours), returns a graph without a nest as it is,
     and merges the nest above it keeping the graph shared *)
  let rec doubling k x = if k = 0 then x else doubling (k - 1) (Add (x, x)) in
  let x60 = doubling 60 n in
  let t0 = Sys.time () in
  let same = Canonical_keys.merge_monus x60
  and merged = Canonical_keys.merge_monus (Sub (Sub (x60, Lit 1), Lit 1)) in
  check "a 60-deep shared graph is merged at once" (Sys.time () -. t0 < 10.0);
  check "a graph without a nest is returned as it is" (same == x60);
  check "the nest above it is one subtraction of the shared graph"
    (match merged with Sub (x, Lit 2) -> x == x60 | _ -> false);
  (* the symbolic nest step: once per shared node, the graph without a nest returned as it is,
     and the nest above it one subtraction of the shared graph (not keyed: `ck` folds first) *)
  let t1 = Sys.time () in
  let same2 = Canonical_keys.merge_monus_nest x60
  and nest = Canonical_keys.merge_monus_nest (Sub (Sub (x60, a), b)) in
  check "a 60-deep shared graph is nest-merged at once" (Sys.time () -. t1 < 10.0);
  check "a graph without a symbolic nest is returned as it is" (same2 == x60);
  check "the symbolic nest above it is one subtraction of the shared graph"
    (match nest with Sub (x, Add (a', b')) -> x == x60 && a' == a && b' == b | _ -> false);
  (* a truncated subtraction keyed with the part both sides hold cancelled: Pinnacle's
     `2*w3 - 2*w3/2 - 1`, `2*w3 - (1 + w3)` in the allocated program and `w3 - 1` in the
     listing, is one natural *)
  let w3 = Gexpr.Var "w3" and v = Gexpr.Var "v" in
  check "2*w3 - (1 + w3) is w3 - 1"
    (key Gexpr.(Sub (Mul (Lit 2, w3), Add (Lit 1, w3))) = key Gexpr.(Sub (w3, Lit 1)));
  check "(w3 + v) - (w3 + 2) is v - 2"
    (key Gexpr.(Sub (Add (w3, v), Add (w3, Lit 2))) = key Gexpr.(Sub (v, Lit 2)));
  check "w3 - (w3 + 1) is 0" (key Gexpr.(Sub (w3, Add (w3, Lit 1))) = key (Gexpr.Lit 0));
  check "control: 2*w3 - (1 + v) is not w3 - 1"
    (key Gexpr.(Sub (Mul (Lit 2, w3), Add (Lit 1, v))) <> key Gexpr.(Sub (w3, Lit 1)));
  check "control: w3 - 1 is not w3 - 2" (key Gexpr.(Sub (w3, Lit 1)) <> key Gexpr.(Sub (w3, Lit 2)));
  (* a literal base to a sum is the product of its powers: `(2^w3)*(2^w3)` in the allocated
     program and `2^(2*w3)` in the listing (the same Pinnacle |Y+> requests) *)
  let p2 x = Gexpr.Pow (Gexpr.Lit 2, x) in
  check "(2^w3)*(2^w3) is 2^(2*w3)" (key Gexpr.(Mul (p2 w3, p2 w3)) = key (p2 Gexpr.(Mul (Lit 2, w3))));
  check "2^(w3 + 1) is 2*2^w3" (key (p2 Gexpr.(Add (w3, Lit 1))) = key Gexpr.(Mul (Lit 2, p2 w3)));
  check "2^(w3 + v) is 2^w3 * 2^v" (key (p2 Gexpr.(Add (w3, v))) = key Gexpr.(Mul (p2 w3, p2 v)));
  check "control: 2^(2*w3) is not 2^w3 * 2^v"
    (key (p2 Gexpr.(Mul (Lit 2, w3))) <> key Gexpr.(Mul (p2 w3, p2 v)));
  check "control: 2^(2*w3) is not 3^(2*w3)"
    (key (p2 Gexpr.(Mul (Lit 2, w3))) <> key (Gexpr.Pow (Gexpr.Lit 3, Gexpr.(Mul (Lit 2, w3)))));
  (* a truncated subtraction of a truncated subtraction: Pinnacle's pnPrimeStep, the allocated
     program at `(D - (1 + q)) - 1`, the listing at `D - (2 + q)` *)
  let dd = Gexpr.Var "D" and q = Gexpr.Var "q121" in
  check "(D - (1 + q)) - 1 is D - (2 + q)"
    (key Gexpr.(Sub (Sub (dd, Add (Lit 1, q)), Lit 1)) = key Gexpr.(Sub (dd, Add (Lit 2, q))));
  check "(D - q) - v is D - (q + v)" (key Gexpr.(Sub (Sub (dd, q), v)) = key Gexpr.(Sub (dd, Add (q, v))));
  check "control: (D - q) - 1 is not D - q" (key Gexpr.(Sub (Sub (dd, q), Lit 1)) <> key Gexpr.(Sub (dd, q)));
  check "control: D - (q - 1) is not (D - q) + 1"
    (key Gexpr.(Sub (dd, Sub (q, Lit 1))) <> key Gexpr.(Add (Sub (dd, q), Lit 1)));
  (* the nest folded after the common part cancels: Pinnacle's pnPrimeStep, the listing at
     `((D - 1 - q) + 1) - 2`, the allocated program at `D - 1 - q - 1` *)
  let ( -: ) x y = Gexpr.Sub (x, y) and ( +: ) x y = Gexpr.Add (x, y) and l k = Gexpr.Lit k in
  check "((D - 1 - q) + 1) - 2 is D - 1 - q - 1"
    (key (dd -: l 1 -: q +: l 1 -: l 2) = key (dd -: l 1 -: q -: l 1));
  check "((D - 1 - q) + 1) - 2 is D - (q + 2)" (key (dd -: l 1 -: q +: l 1 -: l 2) = key (dd -: (q +: l 2)));
  check "((D - q) + 1) - 2 is D - (q + 1)" (key (dd -: q +: l 1 -: l 2) = key (dd -: (q +: l 1)));
  check "control: ((D - q) + v) - 1 is not (D - (q + 1)) + v"
    (key (dd -: q +: v -: l 1) <> key (dd -: (q +: l 1) +: v));
  (* equal plain keys, equal values: 400 random expressions and 400 of the shape
     `((x - y) + c) - e` *)
  let shaped = List.init 400 (fun _ -> gen 2 -: gen 2 +: gen 1 -: gen 1) in
  let plain = List.map (fun e -> (key e, e)) (exprs @ shaped) in
  check "equal plain keys have equal values"
    (List.for_all (fun (k, e) -> List.for_all (fun (k', e') -> k <> k' || same_value e e') plain) plain);
  normal_keys false;
  check "control: without `normal-keys` (2*w3)/2 keeps its key" (key (Div (Mul (Lit 2, w3), Lit 2)) <> key w3);
  print_endline "keep monus: 51 cases"
