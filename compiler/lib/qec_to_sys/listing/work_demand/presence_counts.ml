(* L2: sums of a presence that counts.  For c free of the binder v (truncated subtractions throughout):

     sum_{v < n} [v >= 1] c             = (n - 1) c
     sum_{v < n} [a - (v + k) >= 1] c   = min(n, a - k) c = (n - (n - (a - k))) c
                                          (Lean ProverFacts.presence_count)
     sum_{v < n} [a - (v + k) = 0] c    = (n - (a - k)) c   (the complement)

   a and k free of v.  A loop cut by `presence-split` leaves the listing the right sides and the .qec demand the left
   ones. *)

open Gexpr

(* x = a - (v + k), a and k free of v: a - k *)
let threshold (v : string) (x : idx) : idx option =
  let free x = not (Gexpr.mentions v x) in
  match x with
  | Sub (a, Var w) when w = v && free a -> Some a
  | (Sub (a, Add (Var w, k)) | Sub (a, Add (k, Var w))) when w = v && free a && free k -> Some (Sub (a, k))
  | _ -> None

(* the number of v below [n] at which the presence [p] is 1 *)
let count (v : string) (n : idx) (p : idx) : idx option =
  match p with
  | Sub (Lit 1, Sub (Lit 1, Var w)) when w = v -> Some (Sub (n, Lit 1))
  | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Option.map (fun t -> Sub (n, t)) (threshold v x)
  | Sub (Lit 1, Sub (Lit 1, x)) -> Option.map (fun t -> Sub (n, Sub (n, t))) (threshold v x)
  | _ -> None

(** [e] with those sums written as their counts. *)
let rec counted (e : idx) : idx =
  match e with
  | Sum (v, n, b) -> (
      let n = counted n and b = counted b in
      let free x = not (Gexpr.mentions v x) in
      (* the sum is first split over `+` and binder-free factors (exact over the naturals),
         so `Σ (p·8 + 8)·3` meets the demand's `(Σ p)·8·3 + n·8·3` (stream_z, `cx`) *)
      match fold b with
      | Add (x, y) -> Add (counted (Sum (v, n, x)), counted (Sum (v, n, y)))
      | Mul (x, c) when free c -> Mul (counted (Sum (v, n, x)), c)
      | Mul (c, x) when free c -> Mul (c, counted (Sum (v, n, x)))
      | b' when free b' -> Mul (n, b')
      | b' -> ( match count v n b' with Some k -> k | None -> Sum (v, n, b)))
  | Add (a, b) -> Add (counted a, counted b)
  | Mul (a, b) -> Mul (counted a, counted b)
  | Sub (a, b) -> Sub (counted a, counted b)
  | e -> e
