(* The product of a lattice merge in a round: the parities of its parts, then of those. A part writes the parity of
   the product's rows in one band. *)

open Gexpr
open Sysc_ir
open Expand_env
module Rounds = Lattice_rounds

type part = band -> prog

(* A block's own rows that the product reads: the separate unit's, or the first band of its merged one. A unit is
   registered when it is asked for, so the merged one is not asked for beside a pair's. *)
let own_rows (x : Rounds.t) block unit_ =
  let in_band unit_ band = Rounds.product_rows unit_ (Lattice_records.band_at unit_ band) in
  match x.pair with
  | Some both -> in_band both (if block = 0 then "cbase" else "cbaseB")
  | None -> (
      match x.merged block with
      | Some both -> in_band both "cbase"
      | None -> (Lazy.force unit_ : Lattice_records.round_unit).product)

(* The parts in the declared band. *)
let own_parts (x : Rounds.t) : part list =
  let e = x.env in
  let of_unit = function
    | Lattice_records.Faces _, _ -> None
    | Own block, unit_ -> (
        match own_rows x block unit_ with
        | [] -> None
        | _ when block > 0 && x.pair = None ->
            (* its rows are written under its presence *)
            refuse "%s: a lattice product reads block %d's own rows" e.unit_name block
        | rows ->
            let _, before = Lattice_target.slot e x.target x.merge.fixed.(block) in
            let at k width = BQ (Syn, Lattice_target.row x.target ~round:x.round before k, width) in
            Some (fun into -> Window_parities.parity_of_bits e rows into ~at))
  in
  List.filter_map of_unit x.merge.units.separate

(* The parts in the invented band, but for the members'. *)
let invented_parts (x : Rounds.t) : part list =
  let of_unit (region, unit_) =
    match Rounds.invented_product unit_ with
    | [] -> None
    | rows ->
        let at k width = BI (x.group, fold (Add (Rounds.offset x region unit_, k)), width) in
        Some (fun into -> Window_parities.parity_of_bits x.env rows into ~at)
  in
  List.filter_map of_unit
    (List.map (fun unit_ -> (Rounds.Pair, unit_)) (Option.to_list x.pair)
    @ List.map (fun (block, unit_) -> (Rounds.Faces block, unit_)) x.faces
    @ List.map (fun unit_ -> (Rounds.Tail, unit_)) (Option.to_list x.merge.units.tail))

(* The parts' parities into [cells], and the parity of those into [into]. *)
let combine (x : Rounds.t) ~cells (parts : part list) ~into : prog list =
  let count = Lit (List.length parts) in
  let first = Mul (x.round, count) in
  let product =
    Op (Parity (fresh x.env "rv_parity", Lit 1, Lit 1, [ BI (cells, fold first, count) ], into, count))
  in
  List.mapi (fun j part -> part (BI (cells, fold (Add (first, Lit j)), Lit 1))) parts @ [ product ]
