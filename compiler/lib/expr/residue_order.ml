(* Block indices `x/n`, `x/n + q` and `x/n - q` whose remainder x mod n is known: then x/n is (x - r)/n, and two
   indices are compared through their numerators, which hold no quotient.

   Entry points: [below], [possible]. *)
open Gexpr

(* What is known of remainders: (x, n, r) for x mod n = r. *)
type known = (idx * int * int) list

(* The remainder of [x] modulo [n], when [x] is an index of [known] plus or less a number. *)
let remainder (known : known) (x : idx) (n : int) : int option =
  let modulo a = ((a mod n) + n) mod n in
  List.find_map
    (fun (y, m, r) ->
      if m <> n then None
      else if fold x = fold y then Some r
      else
        match (fold (Sub (x, y)), fold (Sub (y, x))) with
        | Lit c, _ when c > 0 -> Some (modulo (r + c))
        | _, Lit c when c > 0 -> Some (modulo (r - c))
        | _ -> None)
    known

(* An index times [n], as [plus] - [minus]. It is at least that, and no more unless the subtraction in `x/n - q`
   stops at 0, which [exact] excludes. *)
type scaled = { plus : idx; minus : int; exact : (idx -> idx -> bool) -> bool }

let scaled (known : known) (n : int) (e : idx) : scaled =
  let always _ = true in
  let quotient x = remainder known x n in
  let other = { plus = Mul (Lit n, e); minus = 0; exact = always } in
  match fold e with
  | Div (x, Lit m) when m = n -> (
      match quotient x with Some r -> { plus = x; minus = r; exact = always } | None -> other)
  | (Add (Div (x, Lit m), Lit q) | Add (Lit q, Div (x, Lit m))) when m = n -> (
      match quotient x with
      | Some r -> { plus = Add (x, Lit (n * q)); minus = r; exact = always }
      | None -> other)
  | Sub (Div (x, Lit m), Lit q) when m = n -> (
      match quotient x with
      | Some r -> { plus = x; minus = r + (n * q); exact = (fun le -> le (Lit (n * q)) x) }
      | None -> other)
  | _ -> other

(** Whether index [a] is shown to be less than index [b], [le] proving an order of two expressions. *)
let below ~(le : idx -> idx -> bool) (known : known) (a : idx) (b : idx) : bool =
  List.exists
    (fun n ->
      let a = scaled known n a and b = scaled known n b in
      a.exact le && le (Add (a.plus, Lit (b.minus + 1))) (Add (b.plus, Lit a.minus)))
    (List.sort_uniq compare (List.map (fun (_, n, _) -> n) known))

(* [e] is the first number plus a multiple of the second, whatever its names are. *)
let rec congruence (e : idx) : int * int =
  match e with
  | Lit c -> (c, 0)
  | Add (a, b) ->
      let c, g = congruence a and d, h = congruence b in
      (c + d, Integers.gcd g h)
  | Mul (Lit k, a) | Mul (a, Lit k) ->
      let c, g = congruence a in
      (k * c, k * g)
  | _ -> (0, 1)

(** Whether [x] mod [n] can be [r]: false only when the numbers that multiply the names of [x] exclude it
    (`2·i + 1` is never even). *)
let possible (x : idx) (n : int) (r : int) : bool =
  let c, g = congruence x in
  (r - c) mod Integers.gcd g n = 0
