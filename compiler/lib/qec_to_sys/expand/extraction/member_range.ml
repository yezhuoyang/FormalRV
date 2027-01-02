(* `over FAM[PLO, PHI)`: the members of a family merge are extracted once for each block of a range instead of once for
   each member. The range must hold every member's block, or the merged code would lose the checks of a block. *)

open Gexpr
open Expand_env

(* Upper bounds of a quotient of a sum: (a + b)/k <= a/k + b/k + 1 *)
let rec quotient_bounds (e : idx) : idx list =
  match e with
  | Div (Add (a, b), Lit k) when k > 0 ->
      let next bound = fold (Add (Add (Div (a, Lit k), bound), Lit 1)) in
      e :: List.map next (quotient_bounds (fold (Div (b, Lit k))))
  | _ -> [ e ]

(* By the numerators, where the range and the bounds are quotients by one literal k: PLO = y/k, the members' blocks lie
   in [x0/k, x1/k], and PHI is either
   - y/k + x/k + c with c >= 2. Then x0 >= y gives the lower end, and x1 <= y + x gives
     x1/k <= y/k + (x1 - y)/k + 1 <= PHI - 1, as floor(a/k) <= floor(b/k) + floor((a - b)/k) + 1 for a >= b (a < b is
     covered by the first).
   - y/k + c, in a copy of the gadget with the family's size pinned. Then x1 <= y + (c - 1) k gives
     x1/k <= y/k + (c - 1) = PHI - 1, as floor(a/k) <= floor(b/k) + ceil((a - b)/k) for a >= b. *)
let by_numerators ~ctx ~geq ~(first : idx) ~(past : idx) (least : idx) (most : idx) : bool =
  match (fold first, fold least, fold most) with
  | Div (y, Lit k), Div (x0, Lit k0), Div (x1, Lit k1) when k > 0 && k0 = k && k1 = k -> (
      let same a b = fold a = fold b || try Sysc_prove.equal ~ctx a b with _ -> false in
      let is_first t = same t (Div (y, Lit k)) in
      let terms = summands (fold past) in
      let quotients =
        List.filter_map
          (function Div (x, Lit k') as t when k' = k && not (is_first t) -> Some x | _ -> None)
          terms
      in
      let c = List.fold_left (fun sum -> function Lit n -> sum + n | _ -> sum) 0 terms in
      List.exists is_first terms && c >= 2
      && List.length terms = 2 + List.length quotients
      && geq x0 y
      &&
      match quotients with
      | [ x ] -> geq (Add (y, x)) x1
      | [] -> geq (Add (y, Lit ((c - 1) * k))) x1
      | _ -> false)
  | _ -> false

(** Whether PLO <= block(v) <= PHI - 1 for every member v, proved from the bounds of the block over the family
    (interval arithmetic with tight divisions) under the `requires` of the unit. *)
let covers ~(unit_name : string) (fn : Qec_ast.fan) ~(first : idx) ~(past : idx) : bool =
  let ctx =
    Sysc_prove.context
      (match Hashtbl.find_opt unit_requires unit_name with None -> [] | Some r -> Linear_bounds.ge_pairs r)
  in
  let geq a b = try Sysc_prove.geq ~ctx (fold a) (fold b) with _ -> false in
  let saved = !tight_division in
  tight_division := true;
  Fun.protect ~finally:(fun () -> tight_division := saved) @@ fun () ->
  match extremes ~v:fn.fbinder ~lo:fn.flo ~hi:fn.fhi (fold fn.ffactor.patch) with
  | None -> false
  | Some (least, most) ->
      (geq least first && List.exists (geq (Sub (past, Lit 1))) (quotient_bounds (fold most)))
      || by_numerators ~ctx ~geq ~first ~past least most

(** The number of blocks of the range, without its place: the summands of PHI less the one equal to PLO (the
    `.qec` has PHI = PLO + width). `PHI - PLO` folded would keep both copies of a base such as (rv_database +
    b)/1480, so the count, the loop over the blocks and every span above it would read a formal of the gadget,
    which a caller two levels up does not know. *)
let width (first : idx) (past : idx) : idx =
  let lo = fold first in
  let rec drop = function
    | [] -> None
    | t :: rest -> if fold t = lo then Some rest else Option.map (List.cons t) (drop rest)
  in
  match drop (summands (fold past)) with
  | Some (t :: rest) -> fold (List.fold_left (fun sum x -> Add (sum, x)) t rest)
  | _ -> fold (Sub (past, first))
