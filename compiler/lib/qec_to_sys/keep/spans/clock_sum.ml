(* C6, spans: the sum of a loop's declared steps (`dyadic-clocks`) in closed form, where the step telescopes. *)

open Gexpr
open Sysc_ir
open Canonical_keys
open Span_scope

(* The sum of [step] over lo <= v < hi (Lean Spans.telescope):
   - P(v) - P(v + 1), P never increasing in v: P(lo) - P(hi), each difference exact;
   - F(v) - G(v) with G never decreasing, F(v) = G(v + 1) where a trip follows (lo <= v <= hi - 2) and F >= G on the
     range: at most F(hi - 1) - G(lo) (equal for a loop with a trip; an empty loop sums to 0);
   - a part free of v: (hi - lo) times it. *)
let closed (place : place) v ~lo ~hi step : idx option =
  let free e = not (List.mem v (expr_vars e)) in
  let at x e = fold (subst_idx [ (v, x) ] e) in
  let next e = at (Add (Var v, Lit 1)) e in
  (* a comparison of [p] and [q] for lo <= v <= hi - [trips], their dyadic quotients named *)
  let proved ~trips compare p q =
    let ctx = Sysc_prove.assume place.known.ctx [ (Var v, lo); (hi, Add (Var v, Lit trips)) ] in
    let equal a b = holds (fun () -> Sysc_prove.equal ~ctx a b) in
    let named, _, ctx = Loop_clocks.with_dyadic_facts ~equal ctx [ p; q ] in
    holds (fun () -> compare ctx (named p) (named q))
  in
  let equal ctx a b = Sysc_prove.equal ~ctx a b and at_least ctx a b = Sysc_prove.geq ~ctx a b in
  let rec sum e =
    if free e then Some (Mul (Sub (hi, lo), e))
    else
      match e with
      | Add (a, b) -> ( match (sum a, sum b) with Some a, Some b -> Some (Add (a, b)) | _ -> None)
      | Mul (c, a) when free c -> Option.map (fun total -> Mul (c, total)) (sum a)
      | Mul (a, c) when free c -> Option.map (fun total -> Mul (c, total)) (sum a)
      | Sub (p, q) when Loop_clocks.mono false v p && same (fold q) (next p) -> Some (Sub (at lo p, at hi p))
      | Sub (p, q)
        when Loop_clocks.mono true v q
             && proved ~trips:2 equal (fold p) (next q)
             && proved ~trips:1 at_least (fold p) (fold q) ->
          Some (Sub (at (Sub (hi, Lit 1)) p, at lo q))
      | _ -> None
  in
  sum (fold step)
