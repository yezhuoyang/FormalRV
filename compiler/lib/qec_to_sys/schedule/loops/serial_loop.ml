(* The period and the length of a loop whose trips run one after another. *)

open Gexpr
open Sysc_ir
open Service_demand
open Span_bounds
open Loop_clocks

(* [trip]: the span of trip v.  [clocked]: each trip lasts its own span (`trip-clocks`); otherwise `dyadic-clocks` may
   give a step that telescopes, and else every trip lasts the longest.  [widest]: a bound of [trip] over the index.
   [counts]: the variables that the trip counts of the body's pipelined loops read. *)
let schedule ~(clocked : bool) ~(counts : string list) ~(widest : idx Lazy.t) (v : string) (lo : idx)
    (hi : idx) (trip : idx) : idx * idx =
  let trips = count_bound lo hi and several = not (at_most_one lo hi) in
  if clocked && several then
    let w = fresh_sum "rv_trip" in
    (trip, Sum (w, trips, fold (subst_idx [ (v, Add (lo, Var w)) ] trip)))
  else
    let telescoping =
      if
        !dyadic_clocks && several
        && List.mem v (expr_vars trip)
        && (not (List.mem v (expr_vars lo @ expr_vars hi)))
        (* `level-clocks` lifts the veto of an inner pipelined count that reads the index (a copy tree's d - 1 - k words
           per level); the VM's step check decides whether its trips fit *)
        && ((not (List.mem v counts)) || !level_clocks)
      then dyadic_clock v lo hi trip
      else None
    in
    match telescoping with
    | Some (step, length) when Sys_ast.declared_step v step -> (step, length)
    | _ ->
        let period =
          match Table_numbers.longest_trip v lo hi trip with
          | Some longest -> longest
          | None -> Table_numbers.settle (Lazy.force widest)
        in
        (period, fold (Mul (trips, period)))
