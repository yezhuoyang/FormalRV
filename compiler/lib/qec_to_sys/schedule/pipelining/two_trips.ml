(* Two trips of one loop, compared by what is known of their indices. *)

open Gexpr

type loop = { v : string; lo : idx; hi : idx }

(* The first trip's index is lo + w, w a fresh natural: an address `c*(v - lo)` is a truncated subtraction, opaque to the
   linear forms until v is written lo + w. *)
let first { lo; _ } = Add (lo, Var "rv_pipetrip")

(* Every later trip at once: 1 + e trips later, e a fresh natural.  What is proved apart there is apart at every literal
   distance d >= 1, the instance e = d - 1. *)
let any_later = Add (Var "rv_pipedist", Lit 1)

(* The index of the trip [later] after the first *)
let index loop (later : idx) : idx = fold (Add (first loop, later))

(* ... as a substitution for the loop's index *)
let at loop (later : idx) : (string * idx) list = [ (loop.v, index loop later) ]

(* [k] under the facts that the first trip and the one [later] after it both exist: lo + w + later < hi *)
let compared loop (later : idx) (k : unit -> 'a) : 'a =
  let second_exists =
    Linear_facts.fsub (Linear_bounds.below_form loop.hi)
      (Linear_facts.fadd (Linear_bounds.form_of (index loop later)) ([], 1))
  in
  Scope_facts.with_more_facts
    ~terms:[ fold (first loop); index loop later ]
    ((second_exists :: Linear_bounds.choice_facts loop.lo) @ Linear_bounds.choice_facts loop.hi)
    k
