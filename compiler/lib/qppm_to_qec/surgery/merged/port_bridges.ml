(* The bridges of a window that joins a data block to port blocks: for each product, [copies] parallel qubits in
   every layer between the information vertices of its two factors, and the vertical qubits of those two vertices.
   A bridge row is a qubit with the two new checks it joins, each as (slot, check); slot 0 is the data block and
   slot p + 1 the port block p. *)

open Qec_ast
module Block = Lp_block_window

(* One product: its factor on the data block, and its factor on a port block. *)
type product = { data : Measured_products.factor; port : int; on_port : Measured_products.factor }

type t = {
  products : product array;
  data_block : Block.t;
  port_block : int -> Block.t;  (** the window of a port block *)
  layers : int;
  copies : int;
}

(* The qubits of product [j]: the vertical qubits of its data vertex, its copies layer by layer, the vertical
   qubits of its port vertex. *)
let per_product (t : t) : int = (t.layers * t.copies) + (2 * (t.layers - 1))
let data_vertical (t : t) (j : int) (layer : int) : int = (j * per_product t) + layer

let copy (t : t) (j : int) ~(layer : int) (i : int) : int =
  (j * per_product t) + (t.layers - 1) + (layer * t.copies) + i

let port_vertical (t : t) (j : int) (layer : int) : int =
  (j * per_product t) + (t.layers - 1) + (t.layers * t.copies) + layer

let count (t : t) : int = Array.length t.products * per_product t

(* The new check of a label's information vertex in a layer. *)
let check_of (block : Block.t) (_, label) (layer : int) : int =
  (layer * block.vertices) + List.assoc label block.info_vertex

let over n f = List.concat (List.init n f)

let rows (t : t) : system_row list =
  let of_product j =
    let p = t.products.(j) in
    let data layer = (0, check_of t.data_block p.data layer)
    and port layer = (p.port + 1, check_of (t.port_block p.port) p.on_port layer) in
    over t.layers (fun layer -> List.init t.copies (fun i -> (copy t j ~layer i, [ data layer; port layer ])))
    @ List.init (t.layers - 1) (fun layer -> (data_vertical t j layer, [ data layer; data (layer + 1) ]))
    @ List.init (t.layers - 1) (fun layer -> (port_vertical t j layer, [ port layer; port (layer + 1) ]))
  in
  List.map
    (fun (qubit, ends) -> SrBridge (qubit, ends))
    (List.sort compare (over (Array.length t.products) of_product))

(* The faces of a slot's core edges through an external information vertex, with the vertical qubits there:
   [vertical label layer]. *)
let core_faces (slot : int) (block : Block.t) (vertical : int -> int -> int) : system_row list =
  List.map
    (fun (own, outer) ->
      SrFlux (slot, own, List.sort compare (List.map (fun (label, layer) -> vertical label layer) outer)))
    block.ext_faces

(* The faces of a product's bridge between two layers, and the cycles of its copies in a layer. *)
let bridge_faces (t : t) (j : int) : system_row list =
  let slot = t.products.(j).port + 1 in
  let face layer i =
    let qubits =
      [ copy t j ~layer i; copy t j ~layer:(layer + 1) i; data_vertical t j layer; port_vertical t j layer ]
    in
    SrFlux (slot, [], List.sort compare qubits)
  and cycle layer i = SrFlux (slot, [], [ copy t j ~layer i; copy t j ~layer (i + 1) ]) in
  over (t.layers - 1) (fun layer -> List.init t.copies (face layer))
  @ over t.layers (fun layer -> List.init (t.copies - 1) (cycle layer))

(* The flux rows of the system, each in the round of one slot: the data block's faces, then for each port block
   its faces and those of its products. *)
let flux_rows (t : t) ~(ports : int) : system_row list =
  let data_product = Hashtbl.create 16 and port_product = Hashtbl.create 16 in
  Array.iteri
    (fun j p ->
      Hashtbl.replace data_product (snd p.data) j;
      Hashtbl.replace port_product (p.port, snd p.on_port) j)
    t.products;
  let of_port port =
    let vertical label = port_vertical t (Hashtbl.find port_product (port, label)) in
    core_faces (port + 1) (t.port_block port) vertical
    @ over (Array.length t.products) (fun j -> if t.products.(j).port = port then bridge_faces t j else [])
  in
  core_faces 0 t.data_block (fun label -> data_vertical t (Hashtbl.find data_product label))
  @ over ports of_port

(* The other letter of each product's labels flips the first copy in the first layer. *)
let frame_rows (t : t) : system_row list =
  let other (letter, label) = ((match letter with Qppm_ast.Z -> Qppm_ast.X | _ -> Qppm_ast.Z), label) in
  let row j p =
    let data, data_label = other p.data and port, port_label = other p.on_port in
    SrBy ([ (0, data, data_label); (p.port + 1, port, port_label) ], [ SbBridge (copy t j ~layer:0 0) ])
  in
  List.mapi row (Array.to_list t.products)
