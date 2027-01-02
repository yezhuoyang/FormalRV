(* The lifetimes of covers: when two of them can be alive at once. *)

open Gexpr
open Cover_verdict
module S = Sys_ast
module Supports = Cover_supports

(* [who] is alive from [from_], and each time of [ends] is at or after its end: the first is the one printed, a
   second one is a bound the provers order where they do not order the first.  Times are in the frame of the
   sequence that holds the life, each with its split into a symbolic part and a constant.  [called]: it is a
   cover of a callee. *)
type life = {
  who : string;
  called : bool;
  supp : Supports.t;
  from_ : idx;
  fkey : string * int;
  ends : (idx * (string * int)) list;
  bound : (string * idx) option; (* what one of the later ends rests on ([raised]), and that end *)
}

let keyed (e : idx) : idx * (string * int) =
  let e = fold e in
  (e, Linear_terms.split e)

(* An end that reads a count written as a minimum.  `[x >= 1]*a + [x = 0]*b` with `x = b - a` is the
   lesser of a and b (Presence_bounds.min_arms proves the identity, under the facts in force), so it is at most
   an arm that is a number.  [raised e]: [e] with each such minimum taken at that number where [e] grows
   with it (a sum, a product, the left of a truncated subtraction, the dividend of a division by a
   positive number: all over the naturals), and the minima taken; None when [e] holds none.  A minimum
   whose arms are not numbers is left as it is. *)
let raised (e : idx) : (idx * string) option =
  let taken = ref [] in
  let rec up e =
    let minimum =
      match e with
      | Add _ | Mul _ | Sub (Lit 1, _) -> ( try Presence_bounds.min_arms e with _ -> None)
      | _ -> None
    in
    match minimum with
    | Some (a, b) when match (fold a, fold b) with Lit _, _ | _, Lit _ -> true | _ -> false ->
        let k =
          match (fold a, fold b) with Lit x, Lit y -> min x y | Lit x, _ | _, Lit x -> x | _ -> assert false
        in
        taken := Printf.sprintf "`%s` at most %d" (pp (S.fold_pr e)) k :: !taken;
        Lit k
    | _ -> (
        match e with
        | Add (x, y) -> Add (up x, up y)
        | Mul (x, y) -> Mul (up x, up y)
        | Sub (x, y) -> Sub (up x, y)
        | Div (x, (Lit k as d)) when k > 0 -> Div (up x, d)
        | e -> e)
  in
  let e' = up e in
  if !taken = [] then None else Some (fold e', String.concat ", " (List.rev !taken))

(* a life whose printed end holds such a minimum has the raised end as a second one *)
let life ?(called = false) ?bound who supp from_ ends =
  let from_, fkey = keyed from_ in
  let ends = List.map keyed ends in
  let bound = Option.map (fun (what, e) -> (what, fold e)) bound in
  match (bound, ends) with
  | None, (e0, _) :: rest -> (
      match raised e0 with
      | Some (e', what) ->
          { who; called; supp; from_; fkey; ends = List.hd ends :: keyed e' :: rest; bound = Some (what, e') }
      | None -> { who; called; supp; from_; fkey; ends; bound })
  | _ -> { who; called; supp; from_; fkey; ends; bound }

(* the bound a refusal names, where a life has one *)
let bounded (lives : life list) : string =
  String.concat ""
    (List.filter_map
       (fun (l : life) ->
         Option.map
           (fun (what, e) -> Printf.sprintf "; with %s, %s ends by %s ns" what l.who (pp (S.fold_pr e)))
           l.bound)
       lives)

let until (l : life) : idx = fst (List.hd l.ends)
let time (e : idx) : string = pp (S.fold_pr e)

(* The same life at other times and on other qubits. *)
let map (l : life) ?(who = l.who) ?(called = l.called) ~time ~supp () =
  life ~called
    ?bound:(Option.map (fun (what, e) -> (what, time e)) l.bound)
    who supp (time l.from_)
    (List.map (fun (e, _) -> time e) l.ends)

(* a <= b at every valuation: Some true; a > b at every valuation: Some false *)
let no_later ((sa, ca) : string * int) (a : idx) ((sb, cb) : string * int) (b : idx) : bool option =
  if sa = sb then Some (ca <= cb)
  else if Polynomial_forms.geq b a then Some true
  else if Polynomial_forms.geq a (fold (Add (b, Lit 1))) then Some false
  else None

(* [l] has ended at the time [start], at every valuation: one of its ends is no later *)
let ended (l : life) ((start, key) : idx * (string * int)) : bool =
  List.exists (fun (e, k) -> no_later k e key start = Some true) l.ends

(* [l] is alive at the time [start], at every valuation, by its printed end *)
let alive_at (l : life) ((start, key) : idx * (string * int)) : bool =
  let e, k = List.hd l.ends in
  no_later k e key start = Some false

(* Two lifetimes of one frame: ordered, or on supports that share no qubit. *)
let compare_lives (unit_name : string) (a : life) (b : life) : unit =
  if not (ended a (b.from_, b.fkey) || ended b (a.from_, a.fkey)) then
    match Supports.meet a.supp b.supp with
    | Apart -> incr together
    | m ->
        fail "%s: %s is alive from %s ns to %s ns and %s from %s ns to %s ns%s: %s%s" unit_name a.who
          (time a.from_)
          (time (until a))
          b.who (time b.from_)
          (time (until b))
          (if alive_at a (b.from_, b.fkey) && alive_at b (a.from_, a.fkey) then ""
           else ", times the check does not order")
          (Supports.facing m)
          (bounded [ a; b ])

(* Lives of one group were compared with one another, or exclude each other. *)
let rec compare_groups unit_name : life list list -> unit = function
  | [] -> ()
  | group :: rest ->
      List.iter (fun a -> List.iter (List.iter (compare_lives unit_name a)) rest) group;
      compare_groups unit_name rest
