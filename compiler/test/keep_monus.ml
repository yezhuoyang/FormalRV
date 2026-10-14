(* K6 keys a nest of truncated subtractions of literals as one subtraction.

   `(x - a) - b` is `x - (a + b)` for literals a, b >= 0 under truncated subtraction, so the two
   spellings get one key (P5 wrote a fresh |Y+> block of Gidney2025's `gidneyCompare` at
   `287025*((n - 1) - 1)`, the listing prints `287025*(n - 2)`).  Controls: different literals keep
   different keys, and `(n - 1) + 1`, which is 1 at n = 0, is not keyed as `n`. *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then (Printf.printf "FAIL keep monus: %s\n" label; exit 1)

let n = Var "n"
let key = Sysc_keep.ck

let () =
  check "(n - 1) - 1 is n - 2" (key (Sub (Sub (n, Lit 1), Lit 1)) = key (Sub (n, Lit 2)));
  check "under a product" (key (Mul (Lit 287025, Sub (Sub (n, Lit 1), Lit 1))) = key (Mul (Lit 287025, Sub (n, Lit 2))));
  check "three deep" (key (Sub (Sub (Sub (n, Lit 2), Lit 3), Lit 4)) = key (Sub (n, Lit 9)));
  check "n - 2 is not n - 1" (key (Sub (n, Lit 2)) <> key (Sub (n, Lit 1)));
  check "(n - 1) + 1 is not n" (key (Add (Sub (n, Lit 1), Lit 1)) <> key n);
  print_endline "keep monus: 5 cases"
