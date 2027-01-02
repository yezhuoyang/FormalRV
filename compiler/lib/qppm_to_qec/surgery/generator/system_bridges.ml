(* The bridges of a system: a basis of the functionals on H = sum over slots of span(halves) that vanish on the
   system's products and on the dependencies among the halves of a slot: dim H - dim span(products) of them, t
   for t two-body products on disjoint factors. Everything is computed in H, never over the labels of all slots
   together. *)

open Surgery_algebra
open Part_support
open Surgery_generator

(* Of one part, shared by its slots. *)
type part_classes = {
  dependencies : Bytes.t list; (* among the classes of the halves *)
  containing : Bytes.t array; (* of each half: the kernel vectors whose class contains it *)
  operator : solver; (* an operator, as labels, with given pairings to the halves *)
}

let part_classes (part : built) : part_classes =
  let s = part.support in
  let labels = Array.length s.rows and halves = List.length s.products in
  let classes = List.map (class_of s.rows) s.products in
  let echelon, dependencies = rref labels classes in
  (* the class of a kernel vector, in the halves *)
  let coordinates u =
    let c = class_of_positions s (ones (size s) u) and coords = bv halves in
    List.iter
      (fun (r, combination, pivot) ->
        if get c pivot then (
          xor_into c r;
          xor_into coords combination))
      echelon;
    if ones labels c <> [] then
      refuse "part %s: a kernel class outside the halves (internal)" part.window.part.pname;
    coords
  in
  let coords = List.map coordinates part.kfull in
  let containing = Array.init halves (fun _ -> bv (List.length coords)) in
  List.iteri (fun t c -> List.iter (fun g -> flip containing.(g) t) (ones halves c)) coords;
  { dependencies; containing; operator = solver labels classes }

type bridge = {
  functional : Bytes.t; (* over all halves *)
  sites : (int * int list) list;
      (* the new checks with an X site, on each slot where the functional is nonzero *)
}

(* The sites of a bridge on slot [s]: the support of a row rho with rho . u = functional(class u) on the kernel
   of the part. *)
let sites (halves : Slot_halves.t) (parts : built array) classes number functional s =
  let part = parts.(s) in
  let kernel = List.length part.kfull in
  (* the kernel vectors on which the functional is 1: the sum over the halves that it names *)
  let value = bv kernel in
  List.iter (fun g -> xor_into value classes.(s).containing.(g)) (Slot_halves.on_slot halves functional s);
  match part.ksolver.solve (ones kernel value) with
  | Some rho -> (s, ones (size part.support) rho)
  | None -> refuse "slot %d: no row for bridge %d (internal)" s number

let build (halves : Slot_halves.t) (parts : built array) (classes : part_classes array) : bridge array =
  let dependencies =
    List.concat
      (List.mapi
         (fun s { dependencies; containing; _ } ->
           let among c = List.map (fun g -> (s, g)) (ones (Array.length containing) c) in
           List.map (fun c -> Slot_halves.row halves (among c)) dependencies)
         (Array.to_list classes))
  in
  let products = List.map (Slot_halves.row halves) halves.products in
  null_space (Slot_halves.count halves) (products @ dependencies)
  |> List.mapi (fun number functional ->
         let on = Slot_halves.slots_of halves functional in
         { functional; sites = List.map (sites halves parts classes number functional) on })
  |> Array.of_list
