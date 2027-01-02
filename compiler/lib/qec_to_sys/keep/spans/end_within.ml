(* C6, spans: an end of a unit is at most its declared span. *)

open Gexpr
open Sysc_ir
open Span_scope

(* `point-ends`: C6 compares an end and a span that are closed at --point by their values (sums and the listing's
   tables read).  `closed-spans` does this too, but it also packs every call whose span is closed, which on a
   sum-heavy program costs gigabytes; this option changes no schedule.  It proves the span at the point alone, as
   `Span_scope.holds_at_point` does for the rest of C6. *)
let point_ends = ref false

let closed_at_most e span =
  match (closed_value e, closed_value span) with Some e, Some span -> e <= span | _ -> false

let closed_at_point (e : idx) (span : idx) : bool =
  let saved = !closed_spans in
  closed_spans := true;
  Fun.protect ~finally:(fun () -> closed_spans := saved) (fun () -> closed_at_most e span)

(* p x with p = [y >= 1] is 0 where y = 0 and x elsewhere: the facts y >= 1 that [e] stands under, and x *)
let rec under_presences facts (e : idx) =
  match e with
  | Mul (Sub (Lit 1, Sub (Lit 1, y)), x) | Mul (x, Sub (Lit 1, Sub (Lit 1, y))) ->
      under_presences (y :: facts) x
  | e -> (facts, e)

(* the variables whose presence [e] reads, the first ones first *)
let presence_variables e =
  let rec go found (e : idx) =
    match e with
    | Sub (Lit 1, Sub (Lit 1, Var y)) -> if List.mem y found then found else y :: found
    | Add (a, b) | Mul (a, b) | Sub (a, b) -> go (go found a) b
    | _ -> found
  in
  List.rev (go [] e)

let by_polynomials ?ctx a b = Option.is_none ctx && Polynomial_forms.geq a b
let by_prover ?ctx a b = holds (fun () -> Sysc_prove.geq ?ctx a b)
let at_least ?ctx a b = by_polynomials ?ctx a b || by_prover ?ctx a b
let replaced values e = Sysc_prove.simp_presence (fold (subst_idx values e))

(* [e] <= [span], both read in the place (`Span_scope.place.shifted`) *)
let check u (place : place) ~span e : bool =
  (* a place whose variables are shifted has facts about the unshifted ones: none is used *)
  let ctx = if place.shifted = [] && place.arms <> [] then Some place.known.ctx else None in
  let directly e = by_polynomials ?ctx span e || closed_at_most e span || by_prover ?ctx span e in
  (* x within the span under the facts y >= 1, when the prover splits too deep with the presence inside; y >= 1 for
     a variable y is y read as y + 1 (the same valuations) *)
  let without_presences () =
    match under_presences [] (fold e) with
    | [], _ -> false
    | present, x ->
        directly x
        ||
        let variables, others = List.partition (function Var _ -> true | _ -> false) present in
        let values =
          List.filter_map (function Var y -> Some (y, Add (Var y, Lit 1)) | _ -> None) variables
        in
        let ctx =
          if others = [] then ctx
          else
            let known = Option.value ctx ~default:(Sysc_prove.empty ()) in
            Some (Sysc_prove.assume known (List.map (fun y -> (y, Lit 1)) others))
        in
        at_least ?ctx (replaced values span) (replaced values x)
  in
  (* a case split on the variables under presences, y = 0 or y >= 1 (read as y + 1): exhaustive over the naturals,
     and each `y - 1` exact in its case *)
  let by_cases () =
    let rec split values = function
      | [] -> at_least ?ctx (replaced values span) (replaced values e)
      | y :: rest -> split ((y, Lit 0) :: values) rest && split ((y, Add (Var y, Lit 1)) :: values) rest
    in
    match List.filteri (fun i _ -> i < 3) (presence_variables (fold e)) with [] -> false | ys -> split [] ys
  in
  let ok = directly e || without_presences () || by_cases () in
  trace u (fun () -> Printf.sprintf "%s <= %s: %b" (pp (fold e)) (pp (fold span)) ok);
  ok

let reset () = point_ends := false
