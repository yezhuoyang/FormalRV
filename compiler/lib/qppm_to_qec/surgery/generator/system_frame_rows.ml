(* The frame rows of a system, for the operators of the joint commutant that span several slots; single-slot ones
   are covered by the parts' own rows.

   The cross-slot commutant modulo the single-slot one is { y in H* : y vanishes on the products and the
   dependencies }, the functionals of the bridges: with y = (<v_s, class of half g>), a single-slot operator that
   commutes with the products has y = 0. One frame row per basis vector, lifted slot by slot to a label operator
   v_s with those pairings (the certificate checks the same characterisation). *)

open Qec_ast
open Surgery_algebra
open Part_support
open Surgery_generator
open System_bridges

(* The consistency parities of positions on every slot, as one bit row over all slots. *)
let parities (parts : built array) =
  let offset = Array.make (Array.length parts + 1) 0 in
  Array.iteri (fun s part -> offset.(s + 1) <- offset.(s) + part.fsolver.nz) parts;
  let size = offset.(Array.length parts) in
  let of_positions sites =
    let row = bv size in
    List.iter
      (fun (s, positions) ->
        let { nz; parity; _ } = parts.(s).fsolver in
        List.iter (fun j -> flip row (offset.(s) + j)) (ones nz (parity positions)))
      sites;
    row
  in
  (size, of_positions)

(* A bridge's functional on slot [s] as an operator: its labels, and the new checks that it flips. *)
let lifted halves (parts : built array) classes number (bridge : bridge) s =
  let support = parts.(s).support in
  match classes.(s).operator.solve (Slot_halves.on_slot halves bridge.functional s) with
  | None -> refuse "slot %d: no operator for frame row %d (internal)" s number
  | Some v ->
      let labels = ones (Array.length support.rows) v in
      let flipped = bv (size support) in
      List.iter (fun l -> xor_into flipped support.flips.(l)) labels;
      (s, labels, flipped)

let rows halves (parts : built array) classes (bridges : bridge array) : system_row list =
  let count = Array.length bridges in
  let size_of_parity, parity = parities parts in
  let of_bridge = Array.map (fun b -> parity b.sites) bridges in
  let readouts_of_bridges =
    solver count
      (List.init size_of_parity (fun j ->
           bits_of count (List.filter (fun b -> get of_bridge.(b) j) (List.init count Fun.id))))
  in
  let row number bridge =
    let on = List.map (fun (s, _) -> s) bridge.sites in
    let lifted = List.map (lifted halves parts classes number bridge) on in
    let flipped = List.map (fun (s, _, flipped) -> (s, ones (size parts.(s).support) flipped)) lifted in
    let used =
      match readouts_of_bridges.solve (ones size_of_parity (parity flipped)) with
      | Some z -> ones count z
      | None -> refuse "no bridge part of a system frame row (internal)"
    in
    (* the slots whose new checks the row's operator or its bridge bits touch *)
    let touched =
      List.sort_uniq compare (on @ List.concat_map (fun b -> List.map fst bridges.(b).sites) used)
    in
    let readouts s =
      let { support; fsolver; a; _ } = parts.(s) in
      let left = bits_of (size support) (Option.value ~default:[] (List.assoc_opt s flipped)) in
      List.iter
        (fun b -> List.iter (flip left) (Option.value ~default:[] (List.assoc_opt s bridges.(b).sites)))
        used;
      match fsolver.solve (ones (size support) left) with
      | Some z -> List.map (fun k -> SbAnc (s, k)) (ones a z)
      | None -> refuse "no slot part of a system frame row (internal)"
    in
    let operator =
      List.concat_map
        (fun (s, labels, _) ->
          List.map
            (fun l ->
              let kind, i = parts.(s).support.labels.(l) in
              (s, kind, i))
            labels)
        lifted
    in
    (operator, List.concat_map readouts touched @ List.map (fun b -> SbBridge b) used)
  in
  (* a row whose operator flips no new check says nothing *)
  Array.to_list (Array.mapi row bridges)
  |> List.filter_map (function _, [] -> None | operator, readouts -> Some (SrBy (operator, readouts)))
