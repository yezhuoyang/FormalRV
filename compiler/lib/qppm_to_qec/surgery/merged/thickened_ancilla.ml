(* The ancilla of a window on one block: [layers] copies of the skeleton's edges, each pair of labels joined by
   [copies] parallel edges, and a vertical qubit between two layers at each vertex. Its qubits are numbered layer
   by layer, core edges then pair edges, and after them the vertical qubits.

   An external label is one whose information vertex a system joins to another block by bridges. Its vertical
   qubits and the faces that hold them are the system's (bridge qubits and system flux rows), so that every row
   stays in one slot; the part has neither. *)

open Qec_ast
open Surgery_algebra
module Products = Measured_products

type t = {
  skeleton : Code_skeleton.t;
  layers : int;
  copies : int;
  external_ : (int, int) Hashtbl.t;  (** the label of an external vertex *)
  inner : int;  (** the vertices that are not external *)
  place : int array;  (** the place of each of them among themselves, -1 for an external one *)
  layer : int;  (** the edges of one layer *)
  at_vertex : int list array;  (** the edges of a layer at each vertex *)
  qubits : int;
}

let vertices (t : t) : int = Array.length t.skeleton.qubits
let core_edges (t : t) : int = Array.length t.skeleton.core
let pair_edges (t : t) : int = Array.length t.skeleton.pairs * t.copies

(* The qubit of an edge of a layer: a core edge, or a copy of a pair. *)
let edge_qubit (t : t) ~(layer : int) (edge : int) : int = (layer * t.layer) + edge
let pair_edge (t : t) (pair : int) (copy : int) : int = core_edges t + (pair * t.copies) + copy

(* The qubits at vertex [v] between [layer] and the next one: none for an external vertex. *)
let vertical_qubits (t : t) ~(layer : int) (v : int) : int list =
  if layer < 0 || layer > t.layers - 2 || Hashtbl.mem t.external_ v then []
  else [ (t.layers * t.layer) + (layer * t.inner) + t.place.(v) ]

(* The ancilla qubits of the new check at a vertex of a layer. *)
let check_qubits (t : t) ~(layer : int) (v : int) : int list =
  List.sort compare
    (List.map (edge_qubit t ~layer) t.at_vertex.(v)
    @ vertical_qubits t ~layer:(layer - 1) v
    @ vertical_qubits t ~layer v)

let external_vertices (s : Code_skeleton.t) (labels : int list) : (int, int) Hashtbl.t =
  let window = s.measured.window in
  let found = Hashtbl.create 8 in
  List.iter
    (fun label ->
      match Hashtbl.find_opt s.measured.information label with
      | Some q -> Hashtbl.replace found s.vertex.(q) label
      | None -> Products.refuse "%s: external label %d is not measured" window label)
    labels;
  if labels <> [] && s.pairs <> [||] then
    Products.refuse "%s: a part with external labels measures single labels only" window;
  found

let thicken ~(layers : int) ~(copies : int) ~(external_ : int list) (s : Code_skeleton.t) : t =
  let external_ = external_vertices s external_ in
  let vertices = Array.length s.qubits in
  let inner_vertices = List.filter (fun v -> not (Hashtbl.mem external_ v)) (List.init vertices Fun.id) in
  let place = Array.make vertices (-1) in
  List.iteri (fun i v -> place.(v) <- i) inner_vertices;
  let inner = List.length inner_vertices in
  let layer = Array.length s.core + (Array.length s.pairs * copies) in
  let qubits = (layers * layer) + ((layers - 1) * inner) in
  let t =
    {
      skeleton = s;
      layers;
      copies;
      external_;
      inner;
      place;
      layer;
      at_vertex = Array.make vertices [];
      qubits;
    }
  in
  let add edge v = t.at_vertex.(v) <- edge :: t.at_vertex.(v) in
  Array.iteri (fun edge (_, vertices) -> List.iter (add edge) vertices) s.core;
  Array.iteri
    (fun pair (a, b) ->
      for copy = 0 to copies - 1 do
        add (pair_edge t pair copy) a;
        add (pair_edge t pair copy) b
      done)
    s.pairs;
  t

(* A list over the layers, and over the vertices of each. *)
let over_layers (layers : int) (f : int -> 'a list) : 'a list = List.concat (List.init (max 0 layers) f)

let over_vertices (t : t) (f : layer:int -> int -> 'a) : 'a list =
  over_layers t.layers (fun layer -> List.init (vertices t) (f ~layer))

(* The check of each vertex in each layer, on its data qubit in the first. *)
let new_checks (t : t) : part_row list =
  over_vertices t (fun ~layer v ->
      let data =
        if layer = 0 then Some (Code_skeleton.letter t.skeleton v, t.skeleton.qubits.(v)) else None
      in
      PrNew (false, data, check_qubits t ~layer v))

(* Each check of the code that anticommutes with a vertex gets its edge of the first layer. *)
let deformed_checks (t : t) : part_row list =
  Array.to_list
    (Array.mapi (fun edge (check, _) -> PrDeform (check, edge_qubit t ~layer:0 edge)) t.skeleton.core)

(* A face between two layers, per edge: its qubits in the part, and the vertical qubits of external vertices, as
   (label, layer), that the system supplies as bridges. *)
let faces (t : t) : (int list * (int * int) list) list =
  let vertices_of edge =
    if edge < core_edges t then snd t.skeleton.core.(edge)
    else
      let a, b = t.skeleton.pairs.((edge - core_edges t) / t.copies) in
      [ a; b ]
  in
  over_layers (t.layers - 1) (fun layer ->
      List.init t.layer (fun edge ->
          let ends = vertices_of edge in
          let own =
            edge_qubit t ~layer edge
            :: edge_qubit t ~layer:(layer + 1) edge
            :: List.concat_map (vertical_qubits t ~layer) ends
          in
          let outer v = Option.map (fun label -> (label, layer)) (Hashtbl.find_opt t.external_ v) in
          (List.sort compare own, List.filter_map outer ends)))

(* The cycle of two neighbouring copies of a pair, in each layer. *)
let cycles (t : t) : part_row list =
  over_layers t.layers (fun layer ->
      over_layers (Array.length t.skeleton.pairs) (fun pair ->
          List.init (t.copies - 1) (fun copy ->
              let qubit copy = edge_qubit t ~layer (pair_edge t pair copy) in
              PrFlux [ qubit copy; qubit (copy + 1) ])))

(* The new check of a vertex in a layer, as the rows name it. *)
let check_index (t : t) ~(layer : int) (v : int) : int = (layer * vertices t) + v

(* What the window gives: each operator is the product of the new checks at its vertices, in every layer. *)
let given_operators (t : t) : part_row list =
  List.mapi
    (fun j (operator, at) ->
      let at = ones (vertices t) at in
      let checks = over_layers t.layers (fun layer -> List.map (check_index t ~layer) at) in
      PrGives (j, false, operator, checks, []))
    t.skeleton.operators
