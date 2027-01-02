(* Presence factors: thresholds, simplification, counts and sums of indicators over a range. *)

open Gexpr
open Prover_context
open Prover_polynomials

(* Sums *)

let rec mentions_var (w : string) (e : idx) : bool = List.mem w (Sysc_ir.expr_vars e)

(* A natural expression with the polynomial's value, when every negative part is dominated
   (the polynomial is the normal form of a natural, so `positive - negative` never truncates). *)
let idx_of_poly (p : poly) : idx =
  let term m k =
    let prod =
      List.fold_left
        (fun acc a ->
          let e = match Hashtbl.find_opt atom_expr a with Some e -> e | None -> Var a in
          match acc with None -> Some e | Some x -> Some (Mul (x, e)))
        None m
    in
    match prod with None -> Lit k | Some x -> if k = 1 then x else Mul (Lit k, x)
  in
  let pos = Mono.fold (fun m k acc -> if k > 0 then Add (acc, term m k) else acc) p (Lit 0)
  and neg = Mono.fold (fun m k acc -> if k < 0 then Add (acc, term m (-k)) else acc) p (Lit 0) in
  fold (if fold neg = Lit 0 then pos else Sub (pos, neg))

(* From some small trip K on, the body no longer depends on the index (a 0/1 test of the
   index against a literal): then the sum is the first K trips, each present where the range
   reaches it, plus the remaining `n - K` trips of the constant body. *)
let threshold (w : string) (n : idx) (body : idx) : idx option =
  List.find_map
    (fun k ->
      let w' = w ^ "+" in
      let p = poly (empty ()) (fold (subst_idx [ (w, Add (Lit k, Var w')) ] body)) in
      let free =
        Mono.for_all
          (fun m _ ->
            List.for_all
              (fun a ->
                a <> w'
                &&
                match Hashtbl.find_opt atom_expr a with
                | Some e -> not (List.mem w' (Sysc_ir.expr_vars e))
                | None -> true)
              m)
          p
      in
      if not free then None
      else
        let head =
          List.init k (fun i -> Mul (Sub (Lit 1, Sub (Lit 1, Sub (n, Lit i))), subst_idx [ (w, Lit i) ] body))
        in
        Some (fold (List.fold_left (fun acc x -> Add (acc, x)) (Mul (Sub (n, Lit k), idx_of_poly p)) head)))
    [ 1; 2; 3 ]

(* Nested presences, exactly over the naturals: a presence (`1 - x`, or `1 - (1 - x)`) is 0 or
   1, so a presence minus 1 is 0, `1 - (1 - (1 - x))` is `1 - x`, a presence of a presence is
   itself, and 1 minus something at least 1 is 0.  (How a peeled loop's guards nest.) *)
let presence_step (e : idx) : idx =
  let presence = function Sub (Lit 1, _) -> true | _ -> false in
  match fold e with
  | Sub (p, Lit 1) when presence p -> Lit 0
  | (Sub (Lit 1, Add (_, Lit k)) | Sub (Lit 1, Add (Lit k, _))) when k >= 1 -> Lit 0
  | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Sub (Lit 1, x)
  | Sub (Lit 1, Sub (Lit 1, p)) when presence p -> p
  | e -> e

let rec simp_presence (e : idx) : idx =
  presence_step
    (match e with
    | Add (a, b) -> Add (simp_presence a, simp_presence b)
    | Mul (a, b) -> Mul (simp_presence a, simp_presence b)
    | Sub (a, b) -> Sub (simp_presence a, simp_presence b)
    | e -> e)

(* The same rules at every depth, in a sum's bound and body and under a quotient, a remainder, a
   power and a table index too, each shared node once (`Demand_terms.census_form`).  Pinnacle's
   listing writes a bit-count presence p = 1 - (1 - y) of pnLoop1's census as
   1 - ((p - 1) + (1 - (1 - (1 - y)))), which is p again.  A node is matched as rewritten, not
   folded (one fold at the end: folding each node walks its DAG again), and a node whose
   children are unchanged is kept, so that the caches by node still meet it. *)
let simp_presence_deep (e : idx) : idx =
  let presence = function Sub (Lit 1, _) -> true | _ -> false in
  let step (e : idx) : idx =
    match e with
    | Sub (p, Lit 1) when presence p -> Lit 0
    | (Sub (Lit 1, Add (_, Lit k)) | Sub (Lit 1, Add (Lit k, _))) when k >= 1 -> Lit 0
    | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Sub (Lit 1, x)
    | Sub (Lit 1, Sub (Lit 1, p)) when presence p -> p
    | Add (Lit 0, x) | Add (x, Lit 0) -> x
    | e -> e
  in
  let memo = Gexpr.IndexNodes.create 64 in
  let rec go (e : idx) : idx =
    match Gexpr.IndexNodes.find_opt memo e with
    | Some r -> r
    | None ->
        let two make a b =
          let a' = go a and b' = go b in
          if a' == a && b' == b then e else make a' b'
        in
        let one make a =
          let a' = go a in
          if a' == a then e else make a'
        in
        let r =
          match e with
          | Lit _ | Var _ | IfLt _ | RecBand _ -> e
          | Add (a, b) -> step (two (fun a b -> Add (a, b)) a b)
          | Sub (a, b) -> step (two (fun a b -> Sub (a, b)) a b)
          | Mul (a, b) -> step (two (fun a b -> Mul (a, b)) a b)
          | Pow (a, b) -> two (fun a b -> Pow (a, b)) a b
          | Div (a, b) -> two (fun a b -> Div (a, b)) a b
          | Mod (a, b) -> two (fun a b -> Mod (a, b)) a b
          | Arr (t, a) -> one (fun a -> Arr (t, a)) a
          | TableMax (t, a) -> one (fun a -> TableMax (t, a)) a
          | Sum (w, n, b) -> two (fun n b -> Sum (w, n, b)) n b
        in
        Gexpr.IndexNodes.add memo e r;
        r
  in
  fold (go e)

(* The number of w in [0, n) with X - (w + c) >= 1, X and c free of w: the w below X - c,
   min(n, X - c) = n - (n - (X - c)) over the naturals. *)
let presence_count (w : string) (n : idx) (body : idx) : idx option =
  match simp_presence body with
  | Sub (Lit 1, Sub (Lit 1, Sub (x, b))) when (not (mentions_var w x)) && mentions_var w b ->
      let c = fold (subst_idx [ (w, Lit 0) ] b) in
      (* b is w + c exactly: its linear form has w with coefficient 1 and the rest is c's *)
      let tb, kb = Exact_forms.exact b and tc, kc = Exact_forms.exact c in
      if kb = kc && List.sort compare tb = List.sort compare ((w, 1) :: tc) && not (mentions_var w c) then
        Some (fold (Sub (n, Sub (n, Sub (x, c)))))
      else None
  | _ -> None

(* The sum over w in [0, n) of `body`, with what does not depend on w taken out. *)
let rec sum (w : string) (n : idx) (body : idx) : idx =
  let body = fold body in
  if not (mentions_var w body) then fold (Mul (n, body))
  else
    match fold n with
    | Lit k when k <= 64 ->
        fold
          (List.fold_left
             (fun acc i -> Add (acc, subst_idx [ (w, Lit i) ] body))
             (Lit 0)
             (List.init (max k 0) Fun.id))
    | n when Sysc_ir.upper n = Some 1 || Sysc_ir.upper n = Some 0 ->
        (* at most one trip: the trip w = 0 *)
        fold (Mul (n, subst_idx [ (w, Lit 0) ] body))
    | n -> (
        match body with
        | Add (a, b) -> fold (Add (sum w n a, sum w n b))
        | Mul (a, b) when not (mentions_var w a) -> fold (Mul (a, sum w n b))
        | Mul (a, b) when not (mentions_var w b) -> fold (Mul (sum w n a, b))
        | _ -> (
            match presence_count w n body with
            | Some e -> e
            | None -> ( match threshold w n body with Some e -> e | None -> Sum (w, n, body))))

(* The sum over v in [lo, hi) of `body`. *)
let sum_range (v : string) (lo : idx) (hi : idx) (body : idx) : idx =
  if not (mentions_var v body) then fold (Mul (Sub (hi, lo), body))
  else
    match fold lo with
    | Lit 0 -> sum v hi body
    | lo ->
        let w = v ^ "'" in
        sum w (fold (Sub (hi, lo))) (subst_idx [ (v, Add (lo, Var w)) ] body)
