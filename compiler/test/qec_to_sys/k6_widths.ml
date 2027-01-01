(* K6's count of a listing operand range (Operation_keys.canonical_width): two ends that differ by a literal behind a
   base their linear forms do not separate (a rotation word's offsets: truncated subtractions of the word's
   depth, table maxima) count by K6's own key; a width that is truly symbolic stays refused. *)
open Formalrv_compile
open Gexpr

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let () =
  (* min(scBit mod nA, 31), as the readout's words print it *)
  let m = Sub (Var "scBit", Mul (Var "nA", Div (Var "scBit", Var "nA"))) in
  let depth = Sub (Var "scBit", Add (Mul (Var "nA", Div (Var "scBit", Var "nA")), Sub (m, Lit 31))) in
  let base = Add (Var "rv_anc", Mul (Lit 873339, Mul (depth, TableMax ("synthLennZ", Add (depth, Lit 2))))) in
  check "a word's operands: 257 qubits behind a shared base"
    (Operation_keys.canonical_width (Add (base, Lit 5534)) (Add (base, Lit 5278)) = Some 256);
  check "the literal deep in a right-nested sum"
    (Operation_keys.canonical_width
       (Add (Var "rv_anc", Add (base, Lit 5534)))
       (Add (Add (Var "rv_anc", base), Lit 5278))
    = Some 256);
  check "the same base associated another way"
    (Operation_keys.canonical_width
       (Add (Add (Var "rv_anc", Mul (Mul (Lit 3, Var "x"), Var "y")), Lit 9))
       (Add (Var "rv_anc", Add (Mul (Lit 3, Mul (Var "x", Var "y")), Lit 4)))
    = Some 5);
  check "the depth written as (a - b) - c and as a - (b + c)"
    (let q = Mul (Div (Var "s", Var "n"), Var "n") in
     let d1 = Sub (Sub (Var "s", q), Sub (Var "s", Add (q, Lit 31)))
     and d2 = Sub (Var "s", Add (q, Sub (Var "s", Add (q, Lit 31)))) in
     Operation_keys.canonical_width
       (Add (Mul (d2, TableMax ("t", d2)), Lit 5534))
       (Add (Mul (d1, TableMax ("t", d1)), Lit 5278))
     = Some 256);
  check "a single qubit" (Operation_keys.canonical_width (Add (base, Lit 7)) (Add (base, Lit 7)) = Some 0);
  check "a symbolic width stays refused"
    (Operation_keys.canonical_width (Add (base, Var "w")) (Add (base, Lit 5278)) = None);
  check "ends in the wrong order stay refused"
    (Operation_keys.canonical_width (Add (base, Lit 5278)) (Add (base, Lit 5534)) = None);
  check "different bases stay refused"
    (Operation_keys.canonical_width (Add (base, Lit 5534)) (Add (Add (base, Var "x"), Lit 5278)) = None);
  (* `monus-keys`: a rotation word's depth, min(i mod n + 1, 32), as the allocated program and the listing write it *)
  let q = Mul (Div (Var "s", Var "n"), Var "n") in
  let m = Sub (Var "s", q) in
  let alloc = Mul (Lit 873339, Sub (Add (Lit 1, m), Sub (Add (Lit 1, m), Sub (Add (Lit 1, m), Lit 32))))
  and listing =
    Mul (Lit 873339, Sub (Add (Lit 1, m), Sub (Add (Lit 1, m), Sub (Var "s", Add (Lit 31, q)))))
  in
  check "monus-keys off: the two forms key apart"
    (Operation_keys.magic_qkey alloc <> Operation_keys.magic_qkey listing);
  Operation_keys.monus_keys := true;
  check "monus-keys: the two forms key alike"
    (Operation_keys.magic_qkey alloc = Operation_keys.magic_qkey listing);
  let value s n e =
    match Gexpr.fold (Gexpr.subst_idx [ ("s", Gexpr.Lit s); ("n", Gexpr.Lit n) ] e) with
    | Gexpr.Lit v -> v
    | _ -> -1
  in
  check "monus-keys: the rewrite keeps the value on 0 <= s < 200, n = 7, 40"
    (List.for_all
       (fun n ->
         List.for_all
           (fun s ->
             value s n (Operation_keys.monus_norm alloc) = value s n alloc
             && value s n (Operation_keys.monus_norm listing) = value s n listing)
           (List.init 200 Fun.id))
       [ 7; 40 ]);
  Operation_keys.monus_keys := false;
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
