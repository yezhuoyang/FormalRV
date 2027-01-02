(* The layers of a surgery part, read from its rows alone.

   Layer 0 holds the new checks on data qubits, the vertices of the skeleton. A vertical qubit lies in exactly two
   new checks, one a layer above the other; every other ancilla qubit is an edge, whose new checks lie in one
   layer. A new check is a copy of the vertex below it. *)

open Qec_ast

type check = { negative : bool; data : (Qppm_ast.pkind * int) option; ancilla : int list }

type t = {
  checks : check array;  (** the new checks *)
  checks_on : int list array;  (** the new checks that hold each ancilla qubit *)
  vertices : int list;  (** the new checks of layer 0 *)
  layer : int array;  (** of each new check, -1 for one that no vertical qubit reaches *)
  vertex : int array;  (** the vertex that a new check is a copy of *)
  vertical : bool array;
  edges : int list;
  layers : int;
  complete : bool;  (** every layer has a copy of every vertex, and every edge lies in one layer *)
}

(* The layer of an edge: that of the new checks it lies in, -1 when it has none or several. *)
let edge_layer (t : t) (qubit : int) : int =
  match t.checks_on.(qubit) with
  | [] -> -1
  | check :: rest ->
      if List.for_all (fun other -> t.layer.(other) = t.layer.(check)) rest then t.layer.(check) else -1

(* The vertices that an edge joins. *)
let ends (t : t) (qubit : int) : int list =
  List.sort compare (List.map (fun check -> t.vertex.(check)) t.checks_on.(qubit))

let edges_of_layer (t : t) (layer : int) : int list = List.filter (fun x -> edge_layer t x = layer) t.edges

(* The data qubit of a vertex, with its measured letter. *)
let site (t : t) (vertex : int) : Qppm_ast.pkind * int = Option.get t.checks.(vertex).data

(* The layers above [vertices], one after another: [climb check] are the checks reached from a check by a vertical
   qubit for the first time. The number of layers, and whether each has as many checks as the first. *)
let climb_layers (vertices : int list) (climb : depth:int -> int -> int list) : int * bool =
  let rec above depth same frontier =
    match List.concat_map (climb ~depth) frontier with
    | [] -> (depth, same)
    | next -> above (depth + 1) (same && List.compare_lengths next vertices = 0) (List.rev next)
  in
  above 1 true vertices

let of_part (part : surgery_part) : t =
  let checks =
    Array.of_list
      (List.filter_map
         (function PrNew (negative, data, ancilla) -> Some { negative; data; ancilla } | _ -> None)
         part.prows)
  in
  let checks_on = Array.make part.pancilla [] in
  Array.iteri (fun i c -> List.iter (fun x -> checks_on.(x) <- i :: checks_on.(x)) c.ancilla) checks;
  let count = Array.length checks in
  let layer = Array.make count (-1) and vertex = Array.make count (-1) in
  let vertical = Array.make part.pancilla false in
  let vertices = List.filter (fun i -> checks.(i).data <> None) (List.init count Fun.id) in
  List.iter
    (fun i ->
      layer.(i) <- 0;
      vertex.(i) <- i)
    vertices;
  let climb ~depth check =
    List.filter_map
      (fun x ->
        match checks_on.(x) with
        | [ a; b ] ->
            let other = if a = check then b else a in
            if layer.(other) < 0 then (
              layer.(other) <- depth;
              vertex.(other) <- vertex.(check);
              vertical.(x) <- true;
              Some other)
            else None
        | _ -> None)
      checks.(check).ancilla
  in
  let layers, same = climb_layers vertices climb in
  let edges = List.filter (fun x -> not vertical.(x)) (List.init part.pancilla Fun.id) in
  let t = { checks; checks_on; vertices; layer; vertex; vertical; edges; layers; complete = false } in
  let complete =
    vertices <> [] && same
    && Array.for_all (fun l -> l >= 0) layer
    && List.for_all (fun x -> edge_layer t x >= 0) edges
  in
  { t with complete }
