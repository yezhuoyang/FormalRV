(* Gexpr.fold_shared is Gexpr.fold, keeping what is already folded: on random expressions with shared
   subterms it gives the same expression (or the same refusal), returns a folded expression itself,
   and leaves an address's base shared. *)
open Formalrv_compile
open Gexpr

let fail fmt = Printf.ksprintf failwith fmt
let () = Random.init 20261201

(* a random index expression over a few variables; earlier terms are reused, so subterms are shared *)
let gen (pool : idx array) (depth : int) : idx =
  let vars = [| "x"; "y"; "rv_anc"; "j"; "x" |] in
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
      | 8 when Random.int 8 = 0 -> Mul (Lit (max_int / 2), Lit 3) (* an overflow: both refuse *)
      | 8 -> Pow (Lit 2, Lit (Random.int 5))
      | 9 -> Arr ("T", a)
      | _ -> Sub (Lit 1, Sub (Lit 1, a))
  in
  go depth

let outcome f e = match f e with r -> Ok r | exception Refused m -> Error m

(* `extremes` without the rule that keeps a node whose operands are bound to themselves: the
   reference the shared version must agree with, pair for pair *)
let extremes_before ?(preserve_invariants = false) ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) :
    (idx * idx) option =
  let memo = IndexNodes.create 32 and contains = mention_test v in
  let rec go x =
    match IndexNodes.find_opt memo x with
    | Some result -> result
    | None ->
        let result = step x in
        IndexNodes.add memo x result;
        result
  and step x =
    if preserve_invariants && not (contains x) then Some (x, x)
    else
      let both f a b = match (go a, go b) with Some a', Some b' -> Some (f a' b') | _ -> None in
      match x with
      | Lit _ -> Some (x, x)
      | Var u -> if String.equal u v then Some (lo, fold (Sub (hi, Lit 1))) else Some (x, x)
      | Add (a, b) -> both (fun (la, ha) (lb, hb) -> (Add (la, lb), Add (ha, hb))) a b
      | Mul (a, b) -> both (fun (la, ha) (lb, hb) -> (Mul (la, lb), Mul (ha, hb))) a b
      | Sub (a, b) -> both (fun (la, ha) (lb, hb) -> (Sub (la, hb), Sub (ha, lb))) a b
      | Div (a, b) when !tight_division && not (contains b) ->
          (* A divisor that does not mention the binder has one value over the whole
         range, and natural division is monotone in its dividend for every
         divisor, including a/0 = 0 on both sides. *)
          Option.map (fun (la, ha) -> (Div (la, b), Div (ha, b))) (go a)
      | Div (a, b) ->
          (* Match total natural division in the Lean interpreter, including a/0=0.
         A zero lower denominator cannot be used as an upper-bound divisor. *)
          both
            (fun (_, ha) (lb, _) ->
              let upper = match fold lb with Lit k when k > 0 -> Div (ha, Lit k) | _ -> ha in
              (Lit 0, upper))
            a b
      | Pow (a, b) -> (
          if not (contains x) then Some (x, x)
          else if not (contains b) then
            (* x^b is monotone in x for every b >= 0 (x^0 = 1 throughout). *)
            Option.map (fun (la, ha) -> (Pow (la, b), Pow (ha, b))) (go a)
          else
            match a with
            | Lit k when k >= 1 -> Option.map (fun (lb, hb) -> (Pow (a, lb), Pow (a, hb))) (go b)
            | _ -> None)
      (* The target Lean interpreter is total: a % 0 = a. A symbolic modulus
     needs both the zero and positive cases. A positive literal needs no
     dividend bound, which retains bounded bit extraction from large powers. *)
      | Mod (a, b) -> (
          if not (contains x) then Some (x, x)
          else
            let by_div = Option.map (fun (_, ha) -> ha) (go a) in
            let by_mod =
              if contains b then None
              else
                match fold b with
                | Lit k when k > 0 -> Some (Lit (k - 1))
                | _ ->
                    Option.map
                      (fun ha -> Add (Mul (eq_i b (Lit 0), ha), Mul (lt_i (Lit 0) b, Sub (b, Lit 1))))
                      by_div
            in
            match (by_div, by_mod) with _, Some h | Some h, None -> Some (Lit 0, h) | None, None -> None)
      | Arr (name, e) ->
          if contains e then
            Option.map (fun (_, upper) -> (Lit 0, TableMax (name, fold (Add (upper, Lit 1))))) (go e)
          else Some (x, x)
      | TableMax (name, bound) ->
          if contains bound then Option.map (fun (_, upper) -> (Lit 0, TableMax (name, upper))) (go bound)
          else Some (x, x)
      | Sum (w, n, b) ->
          if not (contains x) then Some (x, x)
          else if String.equal w v then None
          else both (fun (ln, hn) (lb, hb) -> (Sum (w, ln, lb), Sum (w, hn, hb))) n b
      | IfLt _ | RecBand _ -> no_index_image x
  in
  go x

let () =
  let pool = ref [||] and same = ref 0 and kept = ref 0 and refused = ref 0 in
  for i = 1 to 20_000 do
    let e = gen !pool (1 + Random.int 6) in
    if i mod 7 = 0 then pool := Array.append !pool [| e |];
    match (outcome fold e, outcome fold_shared e) with
    | Ok a, Ok b -> (
        if a <> b then fail "fold_shared differs from fold on %s: %s vs %s" (pp e) (pp a) (pp b);
        incr same;
        (* a fixed point of fold is returned as it is *)
        match outcome fold a with
        | Ok a2 when a2 = a ->
            if fold_shared a != a then fail "a folded %s was rebuilt" (pp a);
            incr kept
        | _ -> ())
    | Error _, Error _ -> incr refused
    | Ok _, Error m -> fail "fold_shared refused %s where fold did not: %s" (pp e) m
    | Error m, Ok _ -> fail "fold refused %s where fold_shared did not: %s" (pp e) m
  done;
  (* an address keeps its base: every address of the group points at one copy *)
  let base = fold (Add (Add (Mul (Lit 3, Var "j"), Sub (Var "x", Var "y")), Mul (Var "rv_anc", Lit 2))) in
  List.iter
    (fun k ->
      match fold_shared (Add (base, Lit k)) with
      | Add (b, Lit k') when b == base && k' = k -> ()
      | r -> fail "the address %s did not keep its base" (pp r))
    [ 1; 2; 3; 1 ];
  (* `wide-powers` changes a rule: the memo follows the setting *)
  let wide = Sub (Pow (Lit 2, Lit 256), Var "k") in
  let before = !keep_wide_powers in
  keep_wide_powers := true;
  let a = outcome fold wide and b = outcome fold_shared wide in
  keep_wide_powers := false;
  let c = outcome fold wide and d = outcome fold_shared wide in
  keep_wide_powers := before;
  if a <> b || c <> d || a = c then fail "fold_shared does not follow `wide-powers`";
  (* `extremes` keeps a node whose operands bound to themselves: the same bounds as before *)
  let bounds = ref 0 in
  List.iter
    (fun (lo, hi) ->
      for _ = 1 to 4_000 do
        let e = gen !pool (1 + Random.int 6) in
        let f g = match g ~v:"x" ~lo ~hi e with r -> Ok r | exception Refused m -> Error m in
        if
          f (fun ~v ~lo ~hi e -> extremes ~v ~lo ~hi e)
          <> f (fun ~v ~lo ~hi e -> extremes_before ~v ~lo ~hi e)
        then fail "extremes differs on %s over [%s, %s)" (pp e) (pp lo) (pp hi);
        incr bounds
      done)
    [ (Lit 0, Var "y"); (Var "j", Add (Var "j", Lit 5)); (Lit 2, Lit 9) ];
  Printf.printf
    "fold shared: %d expressions fold alike (%d refused alike), %d folded ones kept as they are, addresses \
     keep their base, `wide-powers` followed; %d bounds of `extremes` as before\n"
    !same !refused !kept !bounds
