(* Bounds of an index over the loops around it, loop by loop from the innermost: a bound of an inner range may
   read an outer binder. *)

open Sysc_ir

(* A loop around: its binder, its first value and the value after its last. *)
type loop = string * Gexpr.idx * Gexpr.idx

let reads v (e : Gexpr.idx) = List.mem v (expr_vars e)

(* The coefficient of [v] in the folded [e], where [e] reads [v] only under sums, products by a number and
   subtractions that never truncate (there `Exact_forms.exact` reads it linearly). *)
let coefficient v (e : Gexpr.idx) : int option =
  let rec linear (x : Gexpr.idx) =
    match x with
    | Lit _ | Var _ -> true
    | Add (a, b) -> linear a && linear b
    | Mul (Lit _, a) | Mul (a, Lit _) -> linear a
    | Sub (a, b) when Exact_forms.sub_is_exact a b -> linear a && linear b
    | x -> not (reads v x)
  in
  if not (linear e) then None
  else
    match Exact_forms.exact e with
    | terms, _ -> Some (Option.value ~default:0 (List.assoc_opt v terms))
    | exception _ -> None

let at v (bound : Gexpr.idx) e = Gexpr.fold (Gexpr.subst_idx [ (v, bound) ] e)

(* A folded form and a slack such that [e] less [slack] is at most that form less its slack: `Gexpr.extremes` over
   each loop's range or, with [linear], where the form is linear in the binder with coefficient c >= 0, its value
   at the upper bound less c (over a loop that runs a trip; no truncated subtraction is formed), the c summed into
   the slack. None when a loop gives no bound. *)
let upper ~linear (loops : loop list) ((e, slack) : Gexpr.idx * int) : (Gexpr.idx * int) option =
  let over (v, lo, hi) (e, slack) =
    match if linear then coefficient v e else None with
    | Some c when c >= 0 -> Some (at v hi e, slack + c)
    | Some _ -> Some (at v lo e, slack)
    | None -> Option.map (fun (_, high) -> (Gexpr.fold high, slack)) (Gexpr.extremes ~v ~lo ~hi e)
  in
  List.fold_left
    (fun bound ((v, _, _) as loop) ->
      match bound with Some ((e, _) as b) when reads v e -> over loop b | _ -> bound)
    (Some (e, slack))
    loops

(* A form at or below [e] at every trip. *)
let lower (loops : loop list) (e : Gexpr.idx) : Gexpr.idx option =
  let over (v, lo, hi) e =
    match coefficient v e with
    | Some c when c >= 0 -> Some (at v lo e)
    (* a negative coefficient: the last trip's value is above the value at the upper bound *)
    | Some _ -> Some (at v hi e)
    | None -> Option.map (fun (low, _) -> Gexpr.fold low) (Gexpr.extremes ~v ~lo ~hi e)
  in
  List.fold_left
    (fun bound ((v, _, _) as loop) -> match bound with Some e when reads v e -> over loop e | _ -> bound)
    (Some (Gexpr.fold e))
    loops

(* `big >= small`: a comparison of polynomials with nonnegative coefficients, else the linear prover under the
   facts in force. *)
let at_least (big : Gexpr.idx) (small : Gexpr.idx) : bool =
  (try Polynomial_forms.geq big small with _ -> false)
  ||
  try Linear_bounds.provable_ge (Linear_facts.fsub (Linear_bounds.form_of big) (Linear_bounds.form_of small))
  with _ -> false
