(* A small prover for the listing checkers: equalities and inequalities between natural
   index expressions, at every valuation.

   An expression is normalized to a polynomial with integer coefficients over atoms.  An atom
   is a variable or a node that is not a sum, a product or a literal power; every atom
   denotes a natural.  A truncated subtraction `a - b` is the polynomial difference when the
   context proves a >= b, zero when it proves b >= a, and an atom otherwise.

   A context is a list of polynomials known to be nonnegative.  `p >= 0` holds in a context
   when p has no negative coefficient, or when p minus a nonnegative combination of the
   context's polynomials has none (a Farkas certificate over the monomials, found by
   `Farkas_certificates.farkas`; every monomial is a product of naturals, so it is nonnegative).

   A goal that is not proved outright is split on one undecided truncated subtraction
   `a - b` of its expressions: the case a >= b + 1 and the case b >= a.  The two cases
   cover every valuation, so a goal proved in both holds.  A 0/1 presence `1 - (1 - x)` is
   decided this way: `1 - x` is 0 where x >= 1 and 1 - x where x = 0.

   Everything here is sound and incomplete: `false` means "not proved". *)

include Prover_context
include Prover_facts
include Prover_polynomials
include Prover_search
include Presence_forms

(* Every counter, table and memo of the prover, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Prover_context.reset ();
  Prover_facts.reset ();
  Prover_polynomials.reset ();
  Prover_search.reset ()
