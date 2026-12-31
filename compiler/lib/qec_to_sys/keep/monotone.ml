(* How an expression grows with one of its variables (Lean `Monotone`). *)

open Gexpr

(* [nondecreasing v e]: at every valuation of the other variables, `e` does not decrease when `v`
   grows.  Values are naturals: sums, products, the left of a truncated subtraction, a numerator,
   a base under a fixed exponent, an exponent over a literal base >= 1, the bound of a prefix
   maximum, and the bound and the terms of a sum all keep the order. *)
let rec nondecreasing (v : string) (e : expr) : bool =
  (not (mentions v e))
  ||
  match e with
  | Lit _ | Var _ -> true
  | Add (a, b) | Mul (a, b) -> nondecreasing v a && nondecreasing v b
  | Sub (a, b) | Div (a, b) -> nondecreasing v a && not (mentions v b)
  | Pow (a, b) -> (
      ((not (mentions v b)) && nondecreasing v a)
      || match a with Lit k -> k >= 1 && nondecreasing v b | _ -> false)
  | TableMax (_, x) -> nondecreasing v x
  | Sum (w, n, b) -> nondecreasing v n && (w = v || nondecreasing v b)
  | Mod _ | Arr _ | IfLt _ | RecBand _ -> false

(* `point-checks`: an expression read at the point whose remainders by a literal, x % k, all lie
   where a larger value never makes it smaller is at most its value with each at k - 1 (x % k <= k - 1;
   `nondecreasing` in a fresh name for them).  Beverland2022's word walk at the point: a trip of the
   loop over q27 ends at i*(S(i) + 40), i = (10*u1 + q27) % 2048, S a sum nondecreasing in i, and its
   step is that end at i = 2047 plus 1,177,880.  None when there is no such remainder. *)
let remainders_at_most (e : expr) : expr option =
  let ks = ref [] in
  let z k = "rv_rem" ^ string_of_int k in
  let memo = Sysc_ir.PhysNode.create 64 in
  let rec go (e : expr) : expr =
    match Sysc_ir.PhysNode.find_opt memo e with
    | Some r -> r
    | None ->
        let r =
          match e with
          | Mod (_, Lit k) when k >= 1 ->
              if not (List.mem k !ks) then ks := k :: !ks;
              Var (z k)
          | Lit _ | Var _ -> e
          | Add (a, b) -> Add (go a, go b)
          | Sub (a, b) -> Sub (go a, go b)
          | Mul (a, b) -> Mul (go a, go b)
          | Div (a, b) -> Div (go a, go b)
          | Mod (a, b) -> Mod (go a, go b)
          | Pow (a, b) -> Pow (go a, go b)
          | Arr (t, a) -> Arr (t, go a)
          | TableMax (t, a) -> TableMax (t, go a)
          | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
          | RecBand (a, b, c) -> RecBand (go a, go b, go c)
          | Sum (w, n, b) -> Sum (w, go n, go b)
        in
        Sysc_ir.PhysNode.replace memo e r;
        r
  in
  let e1 = go (fold e) in
  if !ks = [] || not (List.for_all (fun k -> nondecreasing (z k) e1) !ks) then None
  else Some (fold (subst_idx (List.map (fun k -> (z k, Lit (k - 1))) !ks) e1))
