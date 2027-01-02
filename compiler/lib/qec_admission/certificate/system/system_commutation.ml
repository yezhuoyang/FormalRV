(* The rows of a system against one another: its flux rows commute with the new checks (A-S2), and the bridges
   cancel in every product (A-S3). *)

open Qec_ast
open Surgery_algebra
open Surgery_refusal
open System_slots

(* A-S2 holds for bridges by form where no flux row names one: a bridge qubit then carries X only, and only in
   new checks. A system flux row (Z on part ancilla of its slot and on bridges) is checked against every new
   check: the ancilla and bridge qubits the two share are even in number. It commutes with the kept, deformed and
   flux rows of the parts, which carry Z or nothing there. *)
let check_flux (t : System_slots.t) number (slot, ancilla, bridges) =
  let s = t.system and slots = count t in
  if slot < 0 || slot >= slots then refuse_system s "flux row %d names slot %d of %d" number slot slots;
  if ancilla = [] && bridges = [] then refuse_system s "flux row %d is empty" number;
  let repeats l = List.length (List.sort_uniq compare l) <> List.length l in
  if repeats ancilla || repeats bridges then refuse_system s "flux row %d repeats a qubit" number;
  let part = t.part.(slot) in
  List.iter
    (fun k ->
      if k < 0 || k >= Bound_part.ancilla part then
        refuse_system s "flux row %d names %d.a[%d] outside the part's ancilla" number slot k)
    ancilla;
  List.iter
    (fun b ->
      if b < 0 || b >= s.sbridges then
        refuse_system s "flux row %d names bridge[%d] of %d" number b s.sbridges)
    bridges;
  let odd = Hashtbl.create 16 in
  let toggle check =
    if Hashtbl.mem odd check then Hashtbl.remove odd check else Hashtbl.replace odd check ()
  in
  List.iter (fun k -> List.iter (fun i -> toggle (slot, i)) part.news_on.(k)) ancilla;
  List.iter
    (fun b ->
      List.iter
        (fun (slot, sites) ->
          List.iter (fun i -> toggle (slot, i)) (ones (Bound_part.news t.part.(slot)) sites))
        t.bridges.(b))
    bridges;
  Hashtbl.iter
    (fun (slot, i) () -> refuse_system s "flux row %d anticommutes with %d.new[%d]" number slot i)
    odd

let check_fluxes (t : System_slots.t) =
  List.iteri
    (fun number -> function
      | SrFlux (slot, ancilla, bridges) -> check_flux t number (slot, ancilla, bridges) | _ -> ())
    t.system.srows

(* A-S3: every product meets each bridge in an even number of new checks. *)
let check_bridges_cancel (t : System_slots.t) =
  let check (j, factors) =
    let odd = Hashtbl.create 4 in
    List.iter
      (fun (slot, g) ->
        let checks = t.part.(slot).given_by.(position t slot g) in
        List.iter
          (fun (b, sites) ->
            if dot sites checks = 1 then
              Hashtbl.replace odd b (not (Option.value ~default:false (Hashtbl.find_opt odd b))))
          t.bridges_on.(slot))
      factors;
    Hashtbl.iter
      (fun b odd -> if odd then refuse_system t.system "product[%d] has support on bridge[%d]" j b)
      odd
  in
  List.iter check t.products
