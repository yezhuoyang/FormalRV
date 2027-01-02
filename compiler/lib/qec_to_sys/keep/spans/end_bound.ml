(* C6, spans: an end that still depends on a loop's index (an inner loop's trip count), bounded over the range, as P5
   bounds a trip's width.  A loop without a trip ends nothing. *)

open Gexpr
open Sysc_ir
open Presence_bounds

let reads v e = List.mem v (expr_vars e)

(* A presence `1 - (1 - x)` or a remainder `x % k` of the index, where a larger value only makes the end later (not
   under the subtracted side of a truncated subtraction), is at most 1 or k - 1; on the subtracted side, at least
   0.  [upper]: whether the bound wanted is the upper one. *)
let rec without_presences v ~lo ~hi ~upper e =
  let go = without_presences v ~lo ~hi in
  (* a minimum written with presences is at most an arm free of the index *)
  let free_arm =
    match e with
    | Add _ when upper && reads v e ->
        Option.bind (min_arms e) (fun (a, b) -> List.find_opt (fun arm -> not (reads v arm)) [ a; b ])
    | _ -> None
  in
  match (free_arm, e) with
  | Some arm, _ -> arm
  | None, Sub (Lit 1, Sub (Lit 1, x)) when reads v x -> (
      if not upper then Lit 0
      else
        (* at most the presence of x's largest value over the range (an inner loop empty at every trip stays
           empty), else 1 *)
        match bound_over ~v ~lo ~hi x with
        | Some b when not (reads v b) -> Sub (Lit 1, Sub (Lit 1, b))
        | _ -> Lit 1)
  | None, Mod (x, Lit k) when k > 0 && reads v x -> Lit (if upper then k - 1 else 0)
  | None, Add (a, b) -> Add (go ~upper a, go ~upper b)
  | None, Mul (a, b) -> Mul (go ~upper a, go ~upper b)
  | None, Sub (a, b) -> Sub (go ~upper a, go ~upper:(not upper) b)
  | None, e -> e

(* An upper bound of [e] over lo <= v < hi that is free of v; Error: what is left of [e] has none. *)
let over v ~lo ~hi e : (idx, idx) result =
  match Table_numbers.longest_trip v lo hi e with
  | Some longest -> Ok longest
  | None when not (reads v e) -> Ok (Table_numbers.settle e)
  | None -> (
      let e = fold (without_presences v ~lo ~hi ~upper:true e) in
      if not (reads v e) then Ok (Table_numbers.settle e)
      else
        match bound_over ~v ~lo ~hi e with
        | Some b when not (reads v b) -> Ok (Table_numbers.settle (fold b))
        | _ -> Error e)
