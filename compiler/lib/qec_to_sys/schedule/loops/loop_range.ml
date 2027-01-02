(* What a loop's body knows of its index and its bounds, as linear facts. *)

open Gexpr
open Linear_facts
open Linear_bounds

(* A presence loop (`for v < 1 - (1 - x)`) runs its body only when x >= 1, and with x itself `1 - y` only when y = 0. *)
let presence (lo : idx) (hi : idx) : form list =
  match (fold lo, fold hi) with
  | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) -> [ fneg (form_of y) ]
  | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ fadd (form_of x) ([], -1) ]
  | _ -> []

(* The body runs somewhere: lo + 1 <= hi *)
let not_empty (lo : idx) (hi : idx) : form = fadd (fsub (below_form hi) (form_of lo)) ([], -1)

(* lo <= v < hi *)
let inside (v : string) (lo : idx) (hi : idx) : form list =
  presence lo hi
  @ [ fsub (form_of (Var v)) (form_of lo); not_empty (Var v) hi ]
  @ choice_facts lo @ choice_facts hi
