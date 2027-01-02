(* A-S6: the frame rows of a system. *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal
open System_slots

type frame = {
  operator : (int * Qppm_ast.pkind * int) list; (* declared rows of slots *)
  ancilla : (int * int) list; (* part ancilla of slots *)
  bridges : int list;
}

let read_frame (t : System_slots.t) (operator, bits) : frame =
  let s = t.system and slots = count t in
  List.iter
    (function
      | SbAnc (slot, k) ->
          if slot < 0 || slot >= slots || k < 0 || k >= Bound_part.ancilla t.part.(slot) then
            refuse_system s "frame bit %d.a[%d] out of range" slot k
      | SbBridge b ->
          if b < 0 || b >= s.sbridges then refuse_system s "frame bit bridge[%d] of %d" b s.sbridges)
    bits;
  List.iter
    (fun (slot, _, _) ->
      if slot < 0 || slot >= slots then refuse_system s "frame row names slot %d of %d" slot slots)
    operator;
  {
    operator;
    ancilla = List.filter_map (function SbAnc (slot, k) -> Some (slot, k) | _ -> None) bits;
    bridges = List.filter_map (function SbBridge b -> Some b | _ -> None) bits;
  }

(* The slots where a frame row's operator, its slot bits or the sites of its bridge bits are; on every other slot
   both sides of z . d(q) = f(q) are zero. *)
let touched (t : System_slots.t) (f : frame) =
  List.sort_uniq compare
    (List.map (fun (slot, _, _) -> slot) f.operator
    @ List.map fst f.ancilla
    @ List.concat_map (fun b -> List.map fst t.bridges.(b)) f.bridges)

let on slot named = List.filter_map (fun (s, x) -> if s = slot then Some x else None) named

(* The operator of a frame row on one slot. *)
let operator_on (t : System_slots.t) (f : frame) slot =
  let { code; width; _ } : Part_rows.t = t.part.(slot).view.rows in
  product_of_rows width code (on slot (List.map (fun (s, l, i) -> (s, (l, i))) f.operator))

(* Only a product on a touched slot can anticommute with the row. [products_on]: of each slot, the (product,
   gives) there. *)
let check_commutes (t : System_slots.t) products_on operators =
  let odd = Hashtbl.create 16 in
  List.iter
    (fun (slot, operator) ->
      List.iter
        (fun (j, g) ->
          if not (commute operator t.part.(slot).gives.(position t slot g).string) then
            Hashtbl.replace odd j (not (Option.value ~default:false (Hashtbl.find_opt odd j))))
        products_on.(slot))
    operators;
  Hashtbl.iter
    (fun j odd -> if odd then refuse_system t.system "a frame row anticommutes with product[%d]" j)
    odd

(* The readouts of the row give the sign of its operator at every new check of a slot. Gives the checks that it
   flips. *)
let check_signs (t : System_slots.t) (f : frame) (slot, operator) =
  let part = t.part.(slot) in
  let flipped = Part_rows.flips part.view.rows operator in
  let read = bits_of (Bound_part.ancilla part) (on slot f.ancilla) in
  let bridges = List.filter_map (fun b -> List.assoc_opt slot t.bridges.(b)) f.bridges in
  Array.iteri
    (fun i ancilla ->
      let ones = dot read ancilla + List.length (List.filter (fun sites -> get sites i) bridges) in
      if ones land 1 = 1 <> get flipped i then
        refuse_system t.system "a frame row is wrong at %d.new[%d]" slot i)
    part.view.rows.incidence;
  (slot, flipped)

(* The frame rows, each right on the slots it touches: the new checks that each flips, by slot. *)
let check_rows (t : System_slots.t) =
  let rows = List.filter_map (function SrBy (ops, bits) -> Some (ops, bits) | _ -> None) t.system.srows in
  if t.system.sbridges = 0 && rows <> [] then refuse_system t.system "frame rows of a system need bridges > 0";
  let products_on = Array.make (count t) [] in
  List.iter
    (fun (j, factors) ->
      List.iter (fun (slot, g) -> products_on.(slot) <- (j, g) :: products_on.(slot)) factors)
    t.products;
  List.map
    (fun row ->
      let f = read_frame t row in
      let operators = List.map (fun slot -> (slot, operator_on t f slot)) (touched t f) in
      check_commutes t products_on operators;
      List.map (check_signs t f) operators)
    rows

(* The place of each slot in the elimination: the slots fewest frame rows touch first, so a slot every row shares
   (the data block of a two-body window) is eliminated last. Membership in a span does not depend on the order; in
   slot order a window of 1,456 ports pivoted on the data slot first and every reduction filled in across the
   ports. *)
let elimination_order slots rows =
  let touching = Array.make slots 0 in
  List.iter (List.iter (fun (slot, _) -> touching.(slot) <- touching.(slot) + 1)) rows;
  let place = Array.make slots 0 in
  List.init slots (fun slot -> (touching.(slot), slot))
  |> List.sort compare
  |> List.iteri (fun i (_, slot) -> place.(slot) <- i);
  place

(* Completeness: with Psi(v) = (<v_s, class of gives g of slot s>), the operators of the label span that commute
   with every product are the lifts of Y = { y in H* : y vanishes on the products and the relations } plus ker
   Psi; ker Psi is a sum of single-slot operators each in its part's commutant, which the part's own rows cover
   (part-level A-S6). So one lift per basis vector of Y is checked against the system rows. *)
let check_complete (h : Measured_space.t) rows =
  let t = h.slots in
  let place = elimination_order (count t) rows in
  let by_part =
    List.sort_uniq compare (Array.to_list t.part_name)
    |> List.map (fun name ->
           let slot = List.find (fun slot -> t.part_name.(slot) = name) (List.init (count t) Fun.id) in
           let covered = echelon () in
           List.iter (fun f -> ignore (covered.add f)) t.part.(slot).view.frame_flips;
           (name, covered))
  in
  (* flipped checks modulo the parts' own frame rows *)
  let beyond_parts flipped : Sparse_rows.t =
    List.filter_map
      (fun (slot, checks) ->
        let left = (List.assoc t.part_name.(slot) by_part).reduce checks in
        if first_one left = None then None else Some (place.(slot), left))
      flipped
    |> List.sort (fun (a, _) (b, _) -> compare a b)
  in
  let covered = Sparse_rows.echelon () in
  List.iter (fun row -> covered.add (beyond_parts row)) rows;
  let width = Measured_space.size h in
  let lifted number y slot =
    match Measured_space.on_slot h y slot with
    | [] -> None
    | wanted -> (
        let part = t.part.(slot) in
        match part.operator wanted with
        | None ->
            refuse_system t.system
              "no operator with the pairings of commutant vector %d on slot %d (internal: it vanishes on the \
               relations)"
              number slot
        | Some v ->
            let flipped = bv (Bound_part.news part) and by_label = part.view.declared_flips in
            List.iter (fun j -> xor_into flipped by_label.(j)) (ones (Array.length by_label) v);
            Some (slot, flipped))
  in
  List.iteri
    (fun number y ->
      let flipped = List.filter_map (lifted number y) (List.init (count t) Fun.id) in
      if Sparse_rows.first (covered.reduce (beyond_parts flipped)) <> None then
        refuse_system t.system
          "frame rows incomplete: a preserved operator across slots (commutant vector %d) is flipped and no \
           `by` row covers it"
          number)
    (null_space width (Measured_space.products h ~width @ Measured_space.relations h ~width))
