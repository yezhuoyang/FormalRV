(* What the order check (Scope_order) found in a listing: the pairs of a start and an earlier end that are in
   order, those that it could not compare, and the violations, latest first. *)

type t = { mutable ordered : int; mutable not_compared : int; mutable violations : string list }

(* The report of the listing under check. *)
let current = { ordered = 0; not_compared = 0; violations = [] }

let reset () =
  current.ordered <- 0;
  current.not_compared <- 0;
  current.violations <- []

let in_order () = current.ordered <- current.ordered + 1
let not_compared () = current.not_compared <- current.not_compared + 1
let violation (what : string) = current.violations <- what :: current.violations
