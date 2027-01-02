(* The flux rows of a thickened part. A face joins an edge to its copy one layer up, through the vertical qubits of
   its vertices; a cycle joins two parallel edges of one layer. *)

module Layers = Part_layers

type t = {
  copy_above : (int, int) Hashtbl.t;  (** of each edge below the last layer that a face names *)
  cycles : (int * int) list;
  well_formed : bool;  (** every row is a face or a cycle, and no edge has two faces *)
}

(* The vertical qubits between an edge's vertices in [layer] and their copies one layer up. *)
let verticals_above (layers : Layers.t) ~(layer : int) (edge : int) : int list =
  let rises x =
    layers.vertical.(x) && List.exists (fun c -> layers.layer.(c) = layer + 1) layers.checks_on.(x)
  in
  let above check =
    if layers.layer.(check) = layer then List.find_opt rises layers.checks.(check).ancilla else None
  in
  List.sort compare (List.filter_map above layers.checks_on.(edge))

let of_rows (layers : Layers.t) (flux_rows : int list list) : t =
  let copy_above = Hashtbl.create 256 in
  let layer = Layers.edge_layer layers and ends = Layers.ends layers in
  let face x y verticals =
    let x, y = if layer x <= layer y then (x, y) else (y, x) in
    let is_face =
      layer y = layer x + 1
      && ends x = ends y
      && List.sort compare verticals = verticals_above layers ~layer:(layer x) x
      && not (Hashtbl.mem copy_above x)
    in
    if is_face then Hashtbl.replace copy_above x y;
    is_face
  in
  let add (cycles, well_formed) row =
    match List.partition (fun x -> layers.vertical.(x)) row with
    | [], [ x; y ] when layer x = layer y && ends x = ends y -> ((x, y) :: cycles, well_formed)
    | verticals, [ x; y ] -> (cycles, face x y verticals && well_formed)
    | _ -> (cycles, false)
  in
  let cycles, well_formed = List.fold_left add ([], true) flux_rows in
  { copy_above; cycles; well_formed }

(* Every layer has as many edges as the first, and every edge below the last layer has a face. *)
let thickens (t : t) (layers : Layers.t) : bool =
  let in_layer layer = List.length (Layers.edges_of_layer layers layer) in
  let first = in_layer 0 in
  layers.complete && t.well_formed
  && List.for_all (fun layer -> in_layer layer = first) (List.init layers.layers Fun.id)
  && List.for_all
       (fun x -> Layers.edge_layer layers x = layers.layers - 1 || Hashtbl.mem t.copy_above x)
       layers.edges
