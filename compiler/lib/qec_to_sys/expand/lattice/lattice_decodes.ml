(* The decode of a lattice extraction's invented band, held for the split: a job for each unit's region and, in a
   member's region, for each member, each one unit's rows over the merge's rounds, as a block's own checks are
   decoded block by block (a decoder per tile keeping pace); one job for the whole band would stream every
   member's rows through one decoder. A member's rows lie round by round, so its job reads them strided (a literal
   round count; else its region is one job). *)

open Gexpr
open Sysc_ir
open Expand_env
module Rounds = Lattice_rounds

let of_members (x : Rounds.t) ~start ~rounds parity rows =
  let j = fresh x.env "rv_job" in
  let count = Rounds.count x parity in
  let band k = BI (x.group, fold (Add (start, Mul (Add (Mul (Lit k, count), Var j), Lit rows))), Lit rows) in
  For (j, Lit 0, count, Op (Decode (x.target.rounds, List.init rounds band, None)))

let jobs (x : Rounds.t) : prog list =
  let rounds = x.target.rounds in
  let of_region ((region : Rounds.region), width) =
    let start = Hashtbl.find x.starts region in
    let strided = match fold rounds with Lit r when r >= 1 && r <= 256 -> Some r | _ -> None in
    if fold width = Lit 0 then None
    else
      match (region, x.merge.units.members, strided) with
      | Read parity, Some m, Some r ->
          Some (of_members x ~start ~rounds:r parity (Rounds.invented_rows m.read))
      | Unread parity, Some m, Some r -> Some (of_members x ~start ~rounds:r parity m.unread.rows)
      | _ -> Some (Op (Decode (rounds, [ BI (x.group, start, fold (Mul (rounds, width))) ], None)))
  in
  List.filter_map of_region x.regions
