open Gexpr

type t = { actual : idx; reserved : idx; singleton : bool }

(* Sound over total natural arithmetic, including monus and remainder by zero.
   The modulus must be a positive literal; x % 0 = x is not a Boolean. *)
let rec at_most_one = function
  | Lit n -> n >= 0 && n <= 1
  | Sub (a, _) -> at_most_one a
  | Mul (a, b) -> at_most_one a && at_most_one b
  | Mod (_, Lit n) -> n = 1 || n = 2
  | _ -> false

let admit ~guard_candidate ~lo ~hi =
  let actual = fold (Sub (hi, lo)) in
  let singleton = guard_candidate && at_most_one actual in
  { actual; reserved = (if singleton then Lit 1 else actual); singleton }

let actual x = x.actual
let reserved x = x.reserved
let singleton x = x.singleton
