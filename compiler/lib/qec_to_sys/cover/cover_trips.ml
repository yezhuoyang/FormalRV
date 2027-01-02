(* The covers of a loop's body: two trips against each other, then the loop as the sequence around it sees it. *)

open Gexpr
open Cover_verdict
open Cover_lives
module S = Sys_ast
module Supports = Cover_supports

type loop = { unit_name : string; var : string; lo : idx; hi : idx; period : idx }

(* A lifetime that reads the index (a loop inside whose trips it counts): from its least start to its greatest end
   over the trips. *)
let over_index { unit_name; var; lo; hi; _ } (l : life) : life =
  let reads = Supports.reads var in
  if not (reads l.from_ || List.exists (fun (e, _) -> reads e) l.ends) then l
  else
    let bounds e = try Gexpr.extremes ~v:var ~lo ~hi e with _ -> None in
    let greatest e = Option.map snd (bounds e) in
    match (bounds l.from_, List.filter_map (fun (e, _) -> greatest e) l.ends) with
    | Some (least, _), (_ :: _ as ends) ->
        let bound = Option.bind l.bound (fun (what, e) -> Option.map (fun g -> (what, g)) (greatest e)) in
        life ~called:l.called ?bound l.who l.supp least ends
    | _ ->
        fail "%s: in the loop over %s, the lifetime of %s reads the index and has no bound over the trips"
          unit_name var l.who

(* A later trip starts a period or more after: [a] of one trip ends before [b] of the next starts. *)
let compare_trips { unit_name; var; period; _ } (a : life) (b : life) =
  let next = keyed (Add (b.from_, period)) in
  let across : Supports.t -> Supports.t = function
    | Qubits chunks when List.exists (fun (c : Supports.chunk) -> Supports.reads var c.base) chunks ->
        Any (Printf.sprintf "their qubits read the index of the loop over %s" var)
    | s -> s
  in
  if not (ended a next) then
    match Supports.meet (across a.supp) (across b.supp) with
    | Apart -> incr together
    | m ->
        fail
          "%s: in the loop over %s, a trip every %s ns, %s is alive from %s ns to %s ns and %s of the next \
           trip from %s ns%s: %s%s"
          unit_name var (time period) a.who (time a.from_)
          (time (until a))
          b.who
          (time (fst next))
          (if alive_at a next then "" else ", times the check does not order")
          (Supports.facing m) (bounded [ a ])

(* The last trip's end, `end + (count - 1) * period`.  For a count that is not a number the product is 0 where the
   loop has no trip, which leaves an end the provers put after the loop's own.  A second bound without the
   subtraction: with `end <= m + period`, the last trip ends by `m + count * period` at every count that has a
   trip; m is `end - period` between numbers, 0 where the period is at least the end, the cover's start where it
   ends within a period of it. *)
let all_trips { var; lo; hi; period; _ } count (l : life) : life =
  let last e = Add (e, Mul (Sub (count, Lit 1), period)) in
  let whole =
    match (count, until l, fold period) with
    | Lit _, _, _ -> []
    | _, Lit e, Lit p -> [ Add (Lit (max 0 (e - p)), Mul (count, period)) ]
    | _, e, p when Polynomial_forms.geq p e -> [ Mul (count, period) ]
    | _ -> if ended l (keyed (Add (l.from_, period))) then [ Add (l.from_, Mul (count, period)) ] else []
  in
  let ends = List.map (fun (e, _) -> last e) l.ends in
  life ~called:l.called
    ?bound:(Option.map (fun (what, e) -> (what, last e)) l.bound)
    l.who
    (Supports.over_trips var lo hi l.supp)
    l.from_
    (List.filteri (fun k _ -> k < 3) ((List.hd ends :: whole) @ List.tl ends))

(* The lives of a loop's body, in the frame of the sequence around the loop. *)
let expand (loop : loop) (lives : life list) : life list =
  let { unit_name; var; lo; hi; period } = loop in
  let count = fold (Sub (hi, lo)) in
  if (match count with Lit k -> k <= 1 | _ -> false) || Sysc_ir.at_most_one lo hi then
    let at_first e = if Supports.reads var e then subst_idx [ (var, lo) ] e else e in
    List.map (fun l -> map l ~time:at_first ~supp:(Supports.subst [ (var, lo) ] l.supp) ()) lives
  else begin
    if S.declared_step var period then
      fail
        "%s: the trips of the loop over %s have a declared step, and %s is in it: the covers of two trips \
         are not compared"
        unit_name var (List.hd lives).who;
    let lives = List.map (over_index loop) lives in
    List.iter (fun a -> List.iter (compare_trips loop a) lives) lives;
    List.map (all_trips loop count) lives
  end
