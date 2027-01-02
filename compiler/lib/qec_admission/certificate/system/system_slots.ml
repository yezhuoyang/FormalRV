(* The slots, products and bridges of a system, read from its rows; A-S1 and A-S5: each names what exists, once
   and in order. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal
open Surgery_parts

type sites = (int * Bytes.t) list (* new checks by slot, sorted, no empty ones *)

type t = {
  system : surgery_system;
  slots : (int * string) list;
  part_name : string array; (* of each slot *)
  part : Bound_part.t array; (* of each slot; slots that bind one part share it *)
  products : (int * (int * int) list) list; (* each as (slot, `gives` index) *)
  bridges : sites array; (* the new checks that each bridge has X on *)
  bridges_on : (int * Bytes.t) list array; (* of each slot: (bridge, its sites there), the last bridge first *)
}

let count t = Array.length t.part

let read_slots (parts : (string * part_view) list) (s : surgery_system) =
  let slots =
    List.concat_map
      (function
        | SrSlot (lo, hi, p) ->
            if not (List.mem_assoc p parts) then refuse_system s "slot names unknown part `%s`" p;
            List.init (hi - lo) (fun i -> (lo + i, p))
        | _ -> [])
      s.srows
  in
  let count = List.length slots in
  let name = Array.make count None in
  List.iter
    (fun (j, p) ->
      if j < 0 || j >= count || name.(j) <> None then refuse_system s "slots do not tile [0,%d)" count;
      name.(j) <- Some p)
    slots;
  (slots, Array.map Option.get name)

(* Rows are numbered 0, 1, .. in order, and none is empty. *)
let check_numbered s what ~empty i (j, names) =
  if j <> i then refuse_system s "%s[%d] out of order (expected %d)" what j i;
  if names = [] then refuse_system s "%s[%d] %s" what j empty

let check_product s name (part : Bound_part.t array) i (j, factors) =
  check_numbered s "product" ~empty:"is empty" i (j, factors);
  List.iter
    (fun (slot, g) ->
      if slot < 0 || slot >= Array.length part then
        refuse_system s "product[%d] names slot %d of %d" j slot (Array.length part);
      if not (Hashtbl.mem part.(slot).position g) then
        refuse_system s "product[%d] names %d.gives[%d], which part `%s` does not declare" j slot g
          name.(slot))
    factors

(* The sites of a bridge, slot by slot. *)
let bridge_sites s (part : Bound_part.t array) i (b, named) : sites =
  check_numbered s "bridge" ~empty:"has no site" i (b, named);
  let on = Hashtbl.create 4 in
  List.iter
    (fun (slot, k) ->
      if slot < 0 || slot >= Array.length part then
        refuse_system s "bridge[%d] names slot %d of %d" b slot (Array.length part);
      let { rows; _ } = part.(slot).view in
      let news = Array.length rows.news in
      if k < 0 || k >= news then refuse_system s "bridge[%d] names %d.new[%d] of %d" b slot k news;
      (* a thickened part (one with flux rows) is bridged in every layer, so also on its checks without a data
         site *)
      if
        rows.news.(k).site = None
        && not (List.exists (function PrFlux _ -> true | _ -> false) rows.part.prows)
      then refuse_system s "bridge[%d] on %d.new[%d], a check without a data site" b slot k;
      if not (Hashtbl.mem on slot) then Hashtbl.replace on slot (bv news);
      let bits = Hashtbl.find on slot in
      if get bits k then refuse_system s "bridge[%d] names %d.new[%d] twice" b slot k;
      flip bits k)
    named;
  List.sort compare (List.of_seq (Hashtbl.to_seq on))

let read (parts : (string * part_view) list) (s : surgery_system) : t =
  let slots, part_name = read_slots parts s in
  let bound = List.map (fun (name, view) -> (name, lazy (Bound_part.of_view view))) parts in
  let part = Array.map (fun name -> Lazy.force (List.assoc name bound)) part_name in
  let select f = List.filter_map f s.srows in
  let products = select (function SrProduct (j, l) -> Some (j, l) | _ -> None) in
  if List.length products <> s.smeasures then
    refuse_system s "measures=%d but %d products" s.smeasures (List.length products);
  List.iteri (check_product s part_name part) products;
  let bridges = select (function SrBridge (b, l) -> Some (b, l) | _ -> None) in
  if List.length bridges <> s.sbridges then
    refuse_system s "bridges=%d but %d bridge rows" s.sbridges (List.length bridges);
  let bridges = Array.mapi (bridge_sites s part) (Array.of_list bridges) in
  let bridges_on = Array.make (Array.length part) [] in
  Array.iteri
    (fun b -> List.iter (fun (slot, sites) -> bridges_on.(slot) <- (b, sites) :: bridges_on.(slot)))
    bridges;
  { system = s; slots; part_name; part; products; bridges; bridges_on }

(* The place of a `gives` index of a slot among the gives of its part. *)
let position t slot g = Hashtbl.find t.part.(slot).position g
