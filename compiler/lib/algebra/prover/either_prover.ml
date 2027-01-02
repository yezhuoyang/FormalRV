(* a >= b by one of the two provers: the linear one under the facts in force, or the polynomial one, alone
   and then with [facts], pairs x >= y, as its context. *)

open Gexpr

let at_least ?(form = fun e -> Exact_forms.exact (fold e)) (facts : (idx * idx) list) (a : idx) (b : idx) :
    bool =
  Linear_bounds.provable_ge (Linear_facts.fsub (form a) (form b))
  || (try Sysc_prove.geq a b with _ -> false)
  || (facts <> [] && try Sysc_prove.geq ~ctx:(Sysc_prove.context facts) a b with _ -> false)
