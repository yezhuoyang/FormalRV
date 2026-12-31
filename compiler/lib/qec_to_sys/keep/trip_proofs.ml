(* C6, trips: the inequalities between times and addresses that the check proves. *)

open Gexpr
open Canonical_keys

(* x + p >= x + q exactly when p >= q (naturals): the summands both sides share are dropped *)
let strip_common (a : idx) (b : idx) : idx * idx =
  let sa = summands (fold a) and sb = summands (fold b) in
  let rec drop x = function
    | [] -> None
    | y :: r -> if y = x then Some r else Option.map (fun r -> y :: r) (drop x r)
  in
  let ra, rb =
    List.fold_left
      (fun (ra, rb) x -> match drop x rb with Some rb' -> (ra, rb') | None -> (x :: ra, rb))
      ([], sb) sa
  in
  (fold (add_all (List.rev ra)), fold (add_all rb))

(* a >= b: a literal difference, the linear prover under the unit's facts, the polynomial prover
   with `context`, pairs x >= y *)
let proved_directly ~(context : (idx * idx) list) (a : idx) (b : idx) : bool =
  match Listing_walk.lit_diff a b with
  | Some k -> k >= 0
  | None -> (
      (let ta, ka = exact_of a and tb, kb = exact_of b in
       Linear_bounds.provable_ge (Linear_facts.fsub (ta, ka) (tb, kb)))
      || (try Sysc_prove.geq a b with _ -> false)
      || context <> []
         &&
         try
           let c0 = Sysc_prove.empty () in
           let ctx =
             List.fold_left
               (fun c (x, y) ->
                 Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
               c0 context
           in
           Sysc_prove.geq ~ctx a b
         with _ -> false)

(* facts on the powers of a goal: k^x >= 1 for a literal k >= 1, k^x >= k^y where x >= y, and
   k^x >= k k^y where x >= y + 1 *)
let pow_facts ~(context : (idx * idx) list) (a : idx) (b : idx) : (idx * idx) list =
  let pows = ref [] in
  let rec go e =
    (match e with
    | Pow (Lit k, x) when k >= 1 -> if not (List.mem (k, x) !pows) then pows := (k, x) :: !pows
    | _ -> ());
    match e with
    | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) ->
        go x;
        go y
    | _ -> ()
  in
  go a;
  go b;
  let ps = !pows in
  if List.length ps > 6 then []
  else
    List.map (fun (k, x) -> (Pow (Lit k, x), Lit 1)) ps
    @ List.concat_map
        (fun (k, x) ->
          List.filter_map
            (fun (k', y) ->
              if k = k' && x <> y && proved_directly ~context x y then
                Some
                  ( Pow (Lit k, x),
                    if proved_directly ~context x (Add (y, Lit 1)) then Mul (Lit k, Pow (Lit k, y))
                    else Pow (Lit k, y) )
              else None)
            ps)
        ps

(* the polynomial prover does not read facts on powers: each power becomes a fresh variable in the
   goal and every fact (a goal that holds for all values meeting the facts holds for the powers) *)
let proved_by_powers ~(context : (idx * idx) list) (a : idx) (b : idx) : bool =
  let powers = pow_facts ~context a b in
  powers <> []
  &&
  let names = Hashtbl.create 8 in
  let rec sub e =
    match e with
    | Pow (Lit k, _) when k >= 1 -> (
        match Hashtbl.find_opt names e with
        | Some x -> Var x
        | None ->
            let x = Printf.sprintf "rv_pow%d" (Hashtbl.length names) in
            Hashtbl.replace names e x;
            Var x)
    | Add (x, y) -> Add (sub x, sub y)
    | Sub (x, y) -> Sub (sub x, sub y)
    | Mul (x, y) -> Mul (sub x, sub y)
    | Div (x, y) -> Div (sub x, sub y)
    | Mod (x, y) -> Mod (sub x, sub y)
    | e -> e
  in
  let a' = sub a and b' = sub b in
  proved_directly ~context:(List.map (fun (x, y) -> (sub x, sub y)) (context @ powers)) a' b'

(* a >= b under the facts in force and the pairs x >= y of `context` *)
let proved_ge ~(context : (idx * idx) list) (a : idx) (b : idx) : bool =
  let a', b' = strip_common a b in
  let at a b = proved_directly ~context a b || proved_by_powers ~context a b in
  ((a', b') <> (fold a, fold b) && (match (a', b') with Lit _, Lit _ -> false | _ -> true) && at a' b')
  || at a b

(* lo <= u <= hi - 1, as facts (a truncated subtraction the bounds decide is exact) *)
let range_facts (u : string) (lo : idx) (hi : idx) : Linear_facts.form list =
  let fv = ([ (u, 1) ], 0) in
  [ Linear_facts.fsub fv (exact_of lo); Linear_facts.fsub (exact_of hi) (Linear_facts.fadd fv ([], 1)) ]
