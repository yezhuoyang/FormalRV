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
  (* a shared graph of doubling sums, 2^60 leaves as a tree: `merge_monus` visits each node once
     (a tree walk never ended: GE2021's P6 ran for hours), returns a graph without a nest as it is,
     and merges the nest above it keeping the graph shared *)
  let rec doubling k x = if k = 0 then x else doubling (k - 1) (Add (x, x)) in
  let x60 = doubling 60 n in
  let t0 = Sys.time () in
  let same = Sysc_keep.merge_monus x60 and merged = Sysc_keep.merge_monus (Sub (Sub (x60, Lit 1), Lit 1)) in
  check "a 60-deep shared graph is merged at once" (Sys.time () -. t0 < 10.0);
  check "a graph without a nest is returned as it is" (same == x60);
  check "the nest above it is one subtraction of the shared graph"
    (match merged with Sub (x, Lit 2) -> x == x60 | _ -> false);
  print_endline "keep monus: 8 cases"
