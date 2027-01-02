(* H: one coordinate per (slot, gives) of the bound parts, and what a system measures in it.

   The system checks work in H, never over the labels of all slots together: their size is linear in the window (a
   two-body window binds one data block and up to 1,456 port blocks of LP24). The reduction is exact, given the
   part-level checks every bound part passed. Every kernel class of a part lies in the span of its gives' classes
   (part-level A-S4), so it is Phi(coordinates), Phi the map from H to the classes over the labels of every slot.
   Phi is block diagonal and its kernel is spanned by the relations among each part's gives' classes, so two
   subspaces have equal images under Phi exactly when they agree modulo the relations: the data-only rows (bridge
   columns eliminated) and the products are compared in H with the relations added to both. *)

open Surgery_algebra
open Surgery_refusal
open System_slots

type t = { slots : System_slots.t; offset : int array (* of each slot; the last entry is the size of H *) }

let of_slots (slots : System_slots.t) : t =
  let offset = Array.make (count slots + 1) 0 in
  Array.iteri
    (fun slot (part : Bound_part.t) -> offset.(slot + 1) <- offset.(slot) + Array.length part.gives)
    slots.part;
  { slots; offset }

let size h = h.offset.(count h.slots)

(* The coordinates of slot [slot] that a vector has. *)
let on_slot h v slot =
  List.filter
    (fun i -> get v (h.offset.(slot) + i))
    (List.init (h.offset.(slot + 1) - h.offset.(slot)) Fun.id)

(* Coordinates of one slot as a row of [width] >= size columns. *)
let of_slot h ~width slot coords =
  let gives = h.offset.(slot + 1) - h.offset.(slot) in
  bits_of width (List.map (( + ) h.offset.(slot)) (ones gives coords))

let products h ~width =
  List.map
    (fun (_, factors) ->
      bits_of width (List.map (fun (slot, g) -> h.offset.(slot) + position h.slots slot g) factors))
    h.slots.products

let over_slots h f = List.concat (List.init (count h.slots) (fun slot -> f slot h.slots.part.(slot)))

let relations h ~width =
  over_slots h (fun slot (part : Bound_part.t) -> List.map (of_slot h ~width slot) part.relations)

(* A-S4, system (design 3.4): the data-only part of the merged group is { L(u) : u in the kernel of every part's
   incidence, with zero bridge parity }, times kept checks; its classes must span exactly the products' classes.
   Part-level A-S4 does not imply this: halves on different slots are measured separately without bridges. *)
let check_exact h =
  let bridges = Array.length h.slots.bridges in
  let width = size h + bridges in
  let with_parities slot (u, coords) =
    let row = of_slot h ~width slot coords in
    List.iter (fun (b, sites) -> if dot u sites = 1 then flip row (size h + b)) h.slots.bridges_on.(slot);
    row
  in
  let rows = over_slots h (fun slot (part : Bound_part.t) -> List.map (with_parities slot) part.kernel) in
  let measured = eliminate_on rows (List.init bridges (( + ) (size h))) in
  let relations = relations h ~width and products = products h ~width in
  let r1 = rank (measured @ relations) width and r2 = rank (products @ relations) width in
  let r12 = rank (measured @ products @ relations) width in
  if r1 <> r12 || r2 <> r12 then
    refuse_system h.slots.system
      "not exact: the merged system measures %s than its products (ranks %d, %d, %d)"
      (if r1 > r2 then "more" else "less")
      r1 r2 r12
