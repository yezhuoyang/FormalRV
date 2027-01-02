(* Literal bounds of an actual at its call, over the loops around the call. *)
open Gexpr

(* The ranges that an interval reads: those of the loops, and for a formal of the caller with literal bounds
   among the caller's facts (`38 <= j`, `j + 1 <= 133`), those. So the GCD step's tr, which is
   min(77, 295 - (3000·j + 1000·t)/1413), is at least 12 at a group copy's call. *)
let ranges facts loops =
  let loops = List.map (fun (v, lo, hi) -> (v, (lo, hi))) loops in
  let uppers =
    List.filter_map
      (function
        | Var v, Lit h -> Some (v, h + 1)
        | Add (Var v, Lit k), Lit h when h >= k -> Some (v, h - k + 1)
        | _ -> None)
      facts
  in
  let from_facts v =
    if List.mem_assoc v loops then None
    else
      let hi = List.fold_left (fun m (w, h) -> if w = v then min m h else m) max_int uppers in
      let lo = List.fold_left (fun m -> function Lit k, Var w when w = v -> max m k | _ -> m) 0 facts in
      if lo < hi then Some (v, (Lit lo, Lit hi)) else None
  in
  loops @ List.filter_map from_facts (List.sort_uniq compare (List.map fst uppers))

let interval facts loops e = try Code_layout.interval (ranges facts loops) e with Refused _ -> None

(** At most this. Of a conditional `g·a + (1 - g)·b` the larger bound of its arms; of a minimum (`if x < y
    then x else y`, whose guard g is 1 - (1 - (y - x))) the smaller, and one is enough. *)
let rec largest facts loops = function
  | Add (Mul (g, a), Mul (Sub (Lit 1, g'), b)) when g = g' -> (
      let minimum = match g with Sub (Lit 1, Sub (Lit 1, Sub (y, x))) -> x = a && y = b | _ -> false in
      match (largest facts loops a, largest facts loops b) with
      | Some p, Some q -> Some (if minimum then min p q else max p q)
      | (Some p, None | None, Some p) when minimum -> Some p
      | _ -> None)
  | e -> Option.map snd (interval facts loops e)

(** At least this. Of a conditional the smaller bound of its arms; of a formal of the caller its largest
    proved lower bound. *)
let rec smallest facts loops = function
  | Add (Mul (g, a), Mul (Sub (Lit 1, g'), b)) when g = g' -> (
      match (smallest facts loops a, smallest facts loops b) with
      | Some p, Some q -> Some (min p q)
      | _ -> None)
  | Var q when not (List.exists (fun (v, _, _) -> v = q) loops) ->
      List.fold_left
        (fun m -> function Lit k, Var q' when q' = q -> Some (max k (Option.value ~default:k m)) | _ -> m)
        None facts
  | e -> Option.map fst (interval facts loops e)
