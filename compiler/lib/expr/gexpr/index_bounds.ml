(* Index expressions, bounds of a width over its loop, and polynomials with signed coefficients. *)

open Index_expr
open Index_memo
open Index_fold
open Index_subst

(* Bounding a width that varies with its loop binder.

   Every loop rule in this compiler lays trips out as `base + (v - lo)*W` and
   advances the cursor by `(hi - lo)*W`.  That is sound exactly when no trip is
   wider than `W`.  The corpus has widths that mention the binder, each unsound
   under that layout in its own way:

     Shor   `qftInv`   `for 0 <= s < i`,  W = tSynth[i-s+2]*24  (a table)
     80_CainXu `qclaCarry` `for 1 <= s < lg`, W = (n/2^s - 1)*5904 (shrinking)
     70_Gidney `lookup…`   `for 0 <= i < k`,  W = 378+(2^i-1)*2952 (growing)
     70_Gidney `gLoop1`    `for 0 <= j < W1`, W = [p]*w1*168 + [¬p]*(m-j*w1)*168
                                                                    (mixed)

   A shrinking width overlaps.  Trip s ends at `(s+1)*W(s)`; trip s+1
     starts at `(s+1)*W(s+1)`, which is earlier when W(s+1) < W(s).  The
     CainXu tree reduction's trips then lie on top of each other, and no
     check sees it because the header carries `s` and the grounded walk stops
     at "parameter `s` has no witness value" before it reaches the first band.
     A growing width does not overlap, but its advance `(hi-lo)*W(v)` puts `v`
     into the caller's cursor, where nothing binds it — the same abort, one
     unit later.

   The pitch is the widest trip, found by polarity.  `extremes` walks the
     expression carrying a (low, high) pair over `v ∈ [lo, hi)`: `+` and `*`
     take like from like; monus and floor division take the high of the left
     operand against the low of the right; `k^e` for a literal `k >= 1` follows
     the exponent; a remainder is at most its left operand; a table read of the
     binder has no bound and gets none — the caller refuses by name rather than
     guess.  For a width monotone in `v` this is exactly the endpoint trip; for
     the mixed Iverson pair `[p]*A + [¬p]*B` it is `A + B` with each branch at
     its own worst trip — a bound, never wrong, and on `gLoop1` a loose one:
     the partial-window branch `(m - j*w1)` is priced at `j = 0`, i.e. `m`.
     Over-declaring is the accepted direction (the `.qec` resource line is a
     worst-case bound); the exact total is a Σ this index language cannot
     write.  Every use of a pitch that is not the trip's own width is
     reported (`Rules1.pitched`), so no header is read as
     tight that is not. *)

(* `Some (l, h)`: binder-free `l`, `h` with `l <= x[v] <= h` for every `v` in
    `[lo, hi)` (over ℕ with monus and floor division); `None`: `x` reads a table
    at the binder, which no endpoint bounds. *)
(* Clock callers may preserve binder-independent subexpressions exactly. Besides
   retaining DAG sharing, this avoids widening an inherited division/modulus.
   The default is the plain interval construction, which the lowering to `.qec` uses. *)
(* Tight division, which the staged compiler turns on.  By default a quotient
   whose divisor is a symbolic parameter is bounded by its dividend alone, so a
   piece count such as `(bits + gSep - 1)/gSep` is charged as `bits + gSep - 1`
   in every loop pitch and width.  With this switch a binder-free divisor divides
   the dividend's bounds. *)
let tight_division = ref false

let extremes ?(preserve_invariants = false) ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) :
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
      (* a sum, product or difference whose operands bound to themselves bounds to itself: the same
     pair as `both` builds, the node kept instead of two copies (IonQ's P6 held 1.5 GB of bounds,
     each a copy of its expression) *)
      let kept f a b =
        match (go a, go b) with
        | Some ((la, ha) as a'), Some ((lb, hb) as b') ->
            if la == a && ha == a && lb == b && hb == b then Some (x, x) else Some (f a' b')
        | _ -> None
      in
      match x with
      | Lit _ -> Some (x, x)
      | Var u -> if String.equal u v then Some (lo, fold (Sub (hi, Lit 1))) else Some (x, x)
      | Add (a, b) -> kept (fun (la, ha) (lb, hb) -> (Add (la, lb), Add (ha, hb))) a b
      | Mul (a, b) -> kept (fun (la, ha) (lb, hb) -> (Mul (la, lb), Mul (ha, hb))) a b
      | Sub (a, b) -> kept (fun (la, ha) (lb, hb) -> (Sub (la, hb), Sub (ha, lb))) a b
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
            (* an endpoint that reads a variable of the sum's name would be captured *)
          else if String.equal w v || mentions w lo || mentions w hi then None
          else both (fun (ln, hn) (lb, hb) -> (Sum (w, ln, lb), Sum (w, hn, hb))) n b
      | IfLt _ | RecBand _ -> no_index_image x
  in
  go x

(* `Some b`: a binder-free `b` with `x[v] <= b` for every `v` in `[lo, hi)`;
    `None`: no endpoint is known to dominate. *)
let bound_over ?(preserve_invariants = false) ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : idx option =
  if not (mentions v x) then Some x
  else if mentions v lo || mentions v hi then None
  else Option.map (fun (_, h) -> fold_shared h) (extremes ~preserve_invariants ~v ~lo ~hi x)

(* Polynomials with signed coefficients, for comparisons that monus arithmetic cannot decide. *)

module StructNodes = Hashtbl.Make (struct
  type t = idx

  let equal a b = a == b || equal_shared a b
  let hash x = Hashtbl.hash x
end)

module Mono = Map.Make (struct
  type t = int list

  let compare = compare
end)

(* Expansion of products of sums grows combinatorially; a polynomial past this
   many monomials is treated as non-polynomial. *)
let poly_monomial_limit = 48

exception Poly_overflow

let signed_mul x y =
  if x = 0 || y = 0 then 0
  else
    let p = x * y in
    if p / y <> x || (x = -1 && y = min_int) || (y = -1 && x = min_int) then raise Poly_overflow;
    p

let signed_add x y =
  let s = x + y in
  if (x >= 0 && y >= 0 && s < 0) || (x < 0 && y < 0 && s >= 0) then raise Poly_overflow;
  s

type poly_ctx = {
  ids : int StructNodes.t;
  terms : (int, idx) Hashtbl.t;
  mutable next : int;
  polys : int Mono.t option IndexNodes.t;
}

let new_poly_ctx () =
  { ids = StructNodes.create 64; terms = Hashtbl.create 64; next = 0; polys = IndexNodes.create 256 }

let atom_id ctx x =
  match StructNodes.find_opt ctx.ids x with
  | Some i -> i
  | None ->
      let i = ctx.next in
      ctx.next <- i + 1;
      StructNodes.replace ctx.ids x i;
      Hashtbl.replace ctx.terms i x;
      i

let poly_capped p = if Mono.cardinal p > poly_monomial_limit then raise Poly_overflow else p

let poly_add p q =
  poly_capped
    (Mono.union
       (fun _ a b ->
         let s = signed_add a b in
         if s = 0 then None else Some s)
       p q)

let poly_mul p q =
  Mono.fold
    (fun ma ca acc ->
      Mono.fold
        (fun mb cb acc -> poly_add acc (Mono.singleton (List.sort compare (ma @ mb)) (signed_mul ca cb)))
        q acc)
    p Mono.empty

let poly_neg p = Mono.map (fun c -> -c) p

(* The polynomial of [x] over its variables and binder-free opaque subterms, or
   None when [x] applies a non-polynomial operation to the binder. *)
let poly_of ctx contains x =
  let memo = ctx.polys in
  let rec go x =
    match IndexNodes.find_opt memo x with
    | Some r -> r
    | None ->
        let r = step x in
        IndexNodes.add memo x r;
        r
  and step x =
    match x with
    | Lit 0 -> Some Mono.empty
    | Lit n -> Some (Mono.singleton [] n)
    | Var _ -> Some (Mono.singleton [ atom_id ctx x ] 1)
    | Add (a, b) -> ( match (go a, go b) with Some p, Some q -> Some (poly_add p q) | _ -> None)
    | Mul (a, b) -> ( match (go a, go b) with Some p, Some q -> Some (poly_mul p q) | _ -> None)
    | _ when not (contains x) -> Some (Mono.singleton [ atom_id ctx x ] 1)
    | _ -> None
  in
  try go x
  with Poly_overflow ->
    IndexNodes.replace memo x None;
    None
