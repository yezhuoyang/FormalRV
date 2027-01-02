(* The frame rows of a window on one block. For a basis of the products of declared rows that commute with what is
   measured, each row is the ancilla readouts z with z . (new check) = [the product anticommutes with that
   check's data letter]. *)

open Qec_ast
open Surgery_algebra
module Products = Measured_products
module Ancilla = Thickened_ancilla

(* The declared rows of the code: label j as X, then as Z. *)
let declared (m : Products.t) (j : int) : Products.factor =
  if j < m.code.Code.k then (Qppm_ast.X, j) else (Qppm_ast.Z, j - m.code.Code.k)

(* A basis of the combinations of declared rows that commute with every measured operator. *)
let preserved (t : Ancilla.t) : Bytes.t list =
  let m = t.skeleton.measured in
  let n = m.code.Code.n and rows = 2 * m.code.Code.k in
  let strings = Array.init rows (fun j -> of_oper n (Products.row m (declared m j))) in
  let anticommuting (operator, _) =
    let operator = product_of_rows n m.code operator in
    bits_of rows (List.filter (fun j -> not (commute strings.(j) operator)) (List.init rows Fun.id))
  in
  null_space rows (List.map anticommuting t.skeleton.operators)

(* The layer-0 edge that joins exactly these two vertices, when they are a pair of labels. *)
let joining_edge (t : Ancilla.t) (flipped : int list) : int list option =
  match flipped with
  | [ x; y ] ->
      let joins pair = pair = (x, y) || pair = (y, x) in
      Option.map
        (fun pair -> [ Ancilla.edge_qubit t ~layer:0 (Ancilla.pair_edge t pair 0) ])
        (Array.find_index joins t.skeleton.pairs)
  | _ -> None

(* The readouts of the ancilla's checks: the qubits of each check, as bit rows. *)
let incidence (t : Ancilla.t) : Bytes.t list =
  Ancilla.over_vertices t (fun ~layer v -> bits_of t.qubits (Ancilla.check_qubits t ~layer v))

let rows (t : Ancilla.t) (incidence : Bytes.t list) : part_row list =
  let s = t.skeleton in
  let m = s.measured in
  let checks = t.layers * Ancilla.vertices t in
  let flips =
    Array.init (2 * m.code.Code.k) (fun j ->
        let flips = bv checks in
        List.iter (flip flips)
          (Code_skeleton.anticommuting s.vertex s.letters (Products.row m (declared m j)));
        flips)
  in
  let solver = lazy (solver t.qubits incidence) in
  let _, independent, _ = Lp_canonical.echelon checks in
  let row combination =
    let labels = ones (2 * m.code.Code.k) combination in
    let flipped = bv checks in
    List.iter (fun j -> xor_into flipped flips.(j)) labels;
    if not (independent flipped) then None
    else
      let flipped = ones checks flipped in
      let readouts =
        match joining_edge t flipped with
        | Some qubits -> qubits
        | None -> (
            match (Lazy.force solver).solve flipped with
            | Some z -> ones t.qubits z
            | None -> Products.refuse "%s: no frame row for a preserved operator (internal)" m.window)
      in
      Some (PrBy (List.map (declared m) labels, readouts))
  in
  List.filter_map row (preserved t)
