(* Gexpr.fold_shared is Gexpr.fold, keeping what is already folded: on random expressions with shared
   subterms it gives the same expression (or the same refusal), returns a folded expression itself,
   and leaves an address's base shared. *)
open Formalrv_compile
open Gexpr

let fail fmt = Printf.ksprintf failwith fmt

let () = Random.init 20261201

(* a random index expression over a few variables; earlier terms are reused, so subterms are shared *)
let gen (pool : idx array) (depth : int) : idx =
  let vars = [| "x"; "y"; "rv_anc"; "j" |] in
  let rec go d =
    if d = 0 || Random.int 5 = 0 then
      match Random.int 4 with
      | 0 -> Lit (Random.int 6)
      | 1 -> Var vars.(Random.int (Array.length vars))
      | 2 when Array.length pool > 0 -> pool.(Random.int (Array.length pool))
      | _ -> Lit (Random.int 3)
    else
      let a = go (d - 1) and b = go (d - 1) in
      match Random.int 11 with
      | 0 | 1 | 2 -> Add (a, b)
      | 3 | 4 -> Sub (a, b)
      | 5 -> Mul (a, b)
      | 6 -> Div (a, Lit (1 + Random.int 4))
      | 7 -> Mod (a, Lit (1 + Random.int 4))
      | 8 when Random.int 8 = 0 -> Mul (Lit (max_int / 2), Lit 3)   (* an overflow: both refuse *)
      | 8 -> Pow (Lit 2, Lit (Random.int 5))
      | 9 -> Arr ("T", a)
      | _ -> Sub (Lit 1, Sub (Lit 1, a)) in
  go depth

let outcome f e = match f e with r -> Ok r | exception Refused m -> Error m

let () =
  let pool = ref [||] and same = ref 0 and kept = ref 0 and refused = ref 0 in
  for i = 1 to 20_000 do
    let e = gen !pool (1 + Random.int 6) in
    if i mod 7 = 0 then pool := Array.append !pool [| e |];
    (match outcome fold e, outcome fold_shared e with
     | Ok a, Ok b -> if a <> b then fail "fold_shared differs from fold on %s: %s vs %s" (pp e) (pp a) (pp b); incr same;
         (* a fixed point of fold is returned as it is *)
         (match outcome fold a with
          | Ok a2 when a2 = a -> if fold_shared a != a then fail "a folded %s was rebuilt" (pp a); incr kept
          | _ -> ())
     | Error _, Error _ -> incr refused
     | Ok _, Error m -> fail "fold_shared refused %s where fold did not: %s" (pp e) m
     | Error m, Ok _ -> fail "fold refused %s where fold_shared did not: %s" (pp e) m)
  done;
  (* an address keeps its base: every address of the group points at one copy *)
  let base = fold (Add (Add (Mul (Lit 3, Var "j"), Sub (Var "x", Var "y")), Mul (Var "rv_anc", Lit 2))) in
  List.iter (fun k ->
    match fold_shared (Add (base, Lit k)) with
    | Add (b, Lit k') when b == base && k' = k -> ()
    | r -> fail "the address %s did not keep its base" (pp r)) [ 1; 2; 3; 1 ];
  (* `wide-powers` changes a rule: the memo follows the setting *)
  let wide = Sub (Pow (Lit 2, Lit 256), Var "k") in
  let before = !keep_wide_powers in
  keep_wide_powers := true;
  let a = outcome fold wide and b = outcome fold_shared wide in
  keep_wide_powers := false;
  let c = outcome fold wide and d = outcome fold_shared wide in
  keep_wide_powers := before;
  if a <> b || c <> d || a = c then fail "fold_shared does not follow `wide-powers`";
  Printf.printf "fold shared: %d expressions fold alike (%d refused alike), %d folded ones kept as they are, addresses keep their base, `wide-powers` followed\n"
    !same !refused !kept
