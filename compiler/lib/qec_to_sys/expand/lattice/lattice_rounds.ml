(* The rounds of a lattice extraction: the units that they call, and the invented band for the rows that the units
   write beside the declared band. The band has a region for each unit (a member's region holds every member's),
   its rounds one after another. *)

open Gexpr
open Expand_env

type region =
  | Pair (* a strip's two blocks in one unit *)
  | Faces of int (* a fixed block's faces *)
  | Read of int (* the members of one parity that are read: their faces *)
  | Unread of int (* those that are not: their near edges *)
  | Tail (* the faces past the last segment of a bus *)

type t = {
  env : env;
  merge : Lattice_records.merge;
  target : Lattice_target.t;
  group : string; (* the invented band *)
  round : idx;
  pair : Lattice_records.round_unit option; (* when both blocks are surely present *)
  merged : int -> Lattice_records.round_unit option;
      (* a block's own checks and faces in one unit, when it is surely present *)
  faces : (int * Lattice_records.round_unit) list; (* of each block: the unit that writes its faces *)
  regions : (region * idx) list; (* with the rows of a round *)
  starts : (region, idx) Hashtbl.t;
  size : idx;
}

(* The even members and the odd ones are two loops: two neighbours share a bus column, two members two apart share
   nothing, so the trips of each loop are independent. Each loop's slots are a region of their own, round by
   round, so that L3 reads each loop's writes as one band. *)
let count_of (target : Lattice_target.t) parity =
  fold (Div ((if parity = 0 then Add (target.members, Lit 1) else target.members), Lit 2))

let count x = count_of x.target

(* The place of member [j] of a loop among the members in the order of the loops. *)
let rank x parity j = if parity = 0 then j else fold (Add (count x 0, j))

(* The product's rows among the [count] rows after [first]. *)
let product_rows (unit_ : Lattice_records.round_unit) (first, count) =
  List.filter_map (fun k -> if k >= first && k < first + count then Some (k - first) else None) unit_.product

(* The rows that a unit writes to the invented band: a unit of a block's own checks and its faces writes its own
   checks to the declared band. *)
let invented (unit_ : Lattice_records.round_unit) =
  if List.mem_assoc "cbase2" unit_.bands then Lattice_records.band_at unit_ "cbase2" else (0, unit_.rows)

let invented_rows unit_ = snd (invented unit_)
let invented_product unit_ = product_rows unit_ (invented unit_)

let regions_of (merge : Lattice_records.merge) target ~pair ~faces =
  let of_members =
    match merge.units.members with
    | None -> []
    | Some m ->
        List.concat_map
          (fun parity ->
            let count = count_of target parity in
            [
              (Read parity, fold (Mul (count, Lit (invented_rows m.read))));
              (Unread parity, fold (Mul (count, Lit m.unread.rows)));
            ])
          [ 0; 1 ]
  in
  List.map (fun unit_ -> (Pair, Lit (invented_rows unit_))) (Option.to_list pair)
  @ List.map (fun (block, unit_) -> (Faces block, Lit (invented_rows unit_))) faces
  @ of_members
  @ List.map
      (fun (unit_ : Lattice_records.round_unit) -> (Tail, Lit unit_.rows))
      (Option.to_list merge.units.tail)

let make (env : env) (merge : Lattice_records.merge) (target : Lattice_target.t) ~group ~round : t =
  let present block = fold (fst (Lattice_target.slot env target merge.fixed.(block))) = Lit 1 in
  let pair =
    match merge.units.pair with
    | Some unit_ when List.for_all present [ 0; 1 ] -> Some (Lazy.force unit_)
    | _ -> None
  in
  let merged block =
    match merge.units.merged.(block) with
    | Some unit_ when present block -> Some (Lazy.force unit_)
    | _ -> None
  in
  let face = function
    | Lattice_records.Faces block, unit_ ->
        Some (block, match merged block with Some both -> both | None -> Lazy.force unit_)
    | Own _, _ -> None
  in
  let faces = if pair <> None then [] else List.filter_map face merge.units.separate in
  let regions = regions_of merge target ~pair ~faces in
  let starts = Hashtbl.create 8 in
  let size =
    List.fold_left
      (fun start (region, rows) ->
        Hashtbl.replace starts region start;
        fold (Add (start, Mul (target.rounds, rows))))
      (Lit 0) regions
  in
  { env; merge; target; group; round; pair; merged; faces; regions; starts; size }

(* The first row that the unit of a region writes in this round, and that it writes for member [j] of a loop. *)
let offset x region unit_ =
  fold (Add (Hashtbl.find x.starts region, Mul (x.round, Lit (invented_rows unit_))))

let member_offset x region parity unit_ j =
  let member = Add (Mul (x.round, count x parity), j) in
  fold (Add (Hashtbl.find x.starts region, Mul (member, Lit (invented_rows unit_))))

(* An offset in the invented band as a unit's operand. *)
let absolute x offset = fold (Add (Var (base_var x.group), offset))
let declared x before = Lattice_target.entry x.env x.target ~round:x.round before
