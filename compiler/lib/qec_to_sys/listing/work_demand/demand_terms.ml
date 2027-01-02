(* L2: the two sides of an entry brought to forms that the prover meets: the census of the listing and the demand of
   the .qec. *)

open Gexpr

(* Option `census-forms` (a check option): L2 reads the listing's census and the demand in one form,
   the nested presences simplified at every depth (`Sysc_prove.simp_presence_deep`) and then the
   literals and like terms of every sum collected (`Gexpr.norm`), both exact over the naturals.
   Pinnacle's pnLoop1: the listing's `1 - ((p - 1) + (1 - (1 - (1 - y))))` is the demand's
   presence p = `1 - (1 - y)`, and its `121 + (33 + (29 + x))` the demand's `183 + x`, inside sums
   the prover keys by their bodies; without the option it splits on them for hours. *)
let census_forms = ref false
let census_form (e : idx) : idx = Gexpr.norm (Sysc_prove.simp_presence_deep (fold e))

(* `census-forms`, then: the summands the census and the demand share are removed before the proof
   (addition over the naturals is cancellative: c + x >= c + y iff x >= y, and so for =).  A product
   of names and literals with a sum is distributed first (exact), so that W1*(a + b) meets
   W1*a + W1*b.  The summands are compared as shared DAGs (`Gexpr.equal_shared`).  pnLoop1's
   `decoded:c`: a common summand of 517 KB over 127 bit-count presences, which the prover
   would normalize for every case it splits. *)
let census_terms (e : idx) : idx list =
  let rec small = function Lit _ | Var _ -> true | Mul (a, b) -> small a && small b | _ -> false in
  let is_sum = function Add _ -> true | _ -> false in
  let rec go (f : idx option) (e : idx) : idx list =
    let by k = Some (match f with None -> k | Some f -> Mul (f, k)) in
    match e with
    | Add (a, b) -> go f a @ go f b
    | Mul (k, s) when small k && is_sum s -> go (by k) s
    | Mul (s, k) when small k && is_sum s -> go (by k) s
    | Lit 0 -> []
    | e -> [ (match f with None -> e | Some k -> Mul (k, e)) ]
  in
  go None (fold e)

let cancel_common (listing : idx) (demand : idx) : idx * idx =
  let rec remove x = function
    | [] -> None
    | y :: r -> if Gexpr.equal_shared x y then Some r else Option.map (fun r -> y :: r) (remove x r)
  in
  let rest_l, rest_d =
    List.fold_left
      (fun (ls, ds) t -> match remove t ds with Some ds -> (ls, ds) | None -> (t :: ls, ds))
      ([], census_terms demand)
      (census_terms listing)
  in
  let sum l = List.fold_left (fun a b -> Add (a, b)) (Lit 0) l in
  (fold (sum (List.rev rest_l)), fold (sum rest_d))

(* A demand of 0 (work the compiler introduces, which the .qec does not name: Pinnacle's surgery
   rounds) is met by every listing, at every valuation: an index expression denotes a natural.  The
   entry is equal when the listing folds to 0, more otherwise (no normal form is computed: one of
   pnLoop1's takes 100 s).  Asked listing >= 0 like any entry, the prover takes, on
   pnLoop1's census of surgery rounds (sums over 127 bit-count presences times table bits),
   minutes per entry and hours per unit. *)
let zero_demand (listing : idx) (demand : idx) : [ `Equal | `More ] option =
  if fold demand <> Lit 0 then None else if fold listing = Lit 0 then Some `Equal else Some `More

let reset () = census_forms := false
