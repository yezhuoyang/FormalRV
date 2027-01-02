(* C6, spans: a trip within its step because both are one template at two arguments.

   With the end T[j] and the step T[k], T free of the loop variable and never decreasing, j <= k suffices: two large
   expressions are then compared by the one place where they differ. *)

open Gexpr
open Monotone
open Presence_bounds

let hole = "rv_tmpl"

(* the subterms of an index that read [v], in any order *)
let rec subterms_of v found e =
  let found = if mentions v e then e :: found else found in
  match e with
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) | Sum (_, a, b) ->
      subterms_of v (subterms_of v found a) b
  | TableMax (_, a) -> subterms_of v found a
  | _ -> found

let rec size = function
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) | Sum (_, a, b) ->
      1 + size a + size b
  | TableMax (_, a) -> 1 + size a
  | _ -> 1

(* [e] with the hole in place of every copy of [part] *)
let template part e =
  let rec go e =
    if equal_shared e part then Var hole
    else
      match e with
      | Add (a, b) -> Add (go a, go b)
      | Sub (a, b) -> Sub (go a, go b)
      | Mul (a, b) -> Mul (go a, go b)
      | Div (a, b) -> Div (go a, go b)
      | Mod (a, b) -> Mod (go a, go b)
      | Pow (a, b) -> Pow (go a, go b)
      | TableMax (t, a) -> TableMax (t, go a)
      | Sum (w, n, a) -> Sum (w, go n, go a)
      | _ -> e
  in
  go e

(* what [e] has where the template has its hole, if it is one expression at every place *)
let argument template e : idx option =
  let exception Differ in
  let found = ref None in
  let rec walk t e =
    match (t, e) with
    | Var x, _ when x = hole -> (
        match !found with
        | None -> found := Some e
        | Some first -> if not (equal_shared first e) then raise Differ)
    | Add (a, b), Add (c, d)
    | Sub (a, b), Sub (c, d)
    | Mul (a, b), Mul (c, d)
    | Div (a, b), Div (c, d)
    | Mod (a, b), Mod (c, d)
    | Pow (a, b), Pow (c, d) ->
        walk a c;
        walk b d
    | TableMax (s, a), TableMax (t, c) when s = t -> walk a c
    | Sum (w, a, b), Sum (w', c, d) when w = w' ->
        walk a c;
        walk b d
    | _ -> if not (equal_shared t e) then raise Differ
  in
  match walk template e with () -> !found | exception Differ -> None

(* [e], which may read the loop variable [v], is at most [step] by such a template, [le] deciding the arguments. *)
let at_most (v : string) (e : idx) (step : idx) (le : idx -> idx -> bool) : bool =
  let inner e' = e' != e && match e' with Var _ -> false | _ -> true in
  let largest_first a b = compare (size b, Canonical_keys.ck a) (size a, Canonical_keys.ck b) in
  let parts = List.sort_uniq largest_first (List.filter inner (subterms_of v [] e)) in
  let fits part =
    let t = template part e in
    (not (mentions v t))
    && nondecreasing hole t
    &&
    match argument t step with Some k -> (not (mentions v k)) && le part (zero_quotients k) | None -> false
  in
  List.exists fits (List.filteri (fun i _ -> i < 24) parts)
