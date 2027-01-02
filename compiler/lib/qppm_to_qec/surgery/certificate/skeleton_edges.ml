(* The edges of a part's skeleton, which is its layer 0. A core edge deforms a check of the code. The others are
   augmentation edges: parallel copies of an edge between the information vertices of one product. *)

open Surgery_algebra
module Layers = Part_layers

type t = {
  core : (int * int) list;  (** the edges that deform a check, each with its check *)
  pairs : (int list * int) list;
      (** the vertices that augmentation edges join, each with the number of copies *)
}

let of_part (layers : Layers.t) (deformed : (int * int) list) : t =
  let check_of edge = List.find_map (fun (check, x) -> if x = edge then Some check else None) deformed in
  let kind edge =
    match check_of edge with
    | Some check -> Either.Left (edge, check)
    | None -> Either.Right (Layers.ends layers edge)
  in
  let core, joined = List.partition_map kind (Layers.edges_of_layer layers 0) in
  let copies pair = List.length (List.filter (( = ) pair) joined) in
  { core; pairs = List.map (fun pair -> (pair, copies pair)) (List.sort_uniq compare joined) }

(* The fewest parallel copies of an augmentation edge; None when there is none. *)
let least_copies (t : t) : int option =
  match List.map snd t.pairs with [] -> None | first :: rest -> Some (List.fold_left min first rest)

let anticommutes (layers : Layers.t) (check : Code.oper) (vertex : int) : bool =
  let letter, qubit = Layers.site layers vertex in
  match Code.letter_at check qubit with Some p -> p <> code_pauli letter | None -> false

(* Each core edge holds the vertices that anticommute with its check, and every such check has a core edge. *)
let core_is_anticommuting (t : t) (layers : Layers.t) (code : Code.block) (deformed : (int * int) list) : bool
    =
  let stabilizers = Array.of_list code.Code.stabs in
  let matches (edge, check) =
    List.sort compare layers.checks_on.(edge)
    = List.sort compare (List.filter (anticommutes layers stabilizers.(check)) layers.vertices)
  in
  let attached = List.map fst deformed in
  let covered check stabilizer =
    List.mem check attached || not (List.exists (anticommutes layers stabilizer) layers.vertices)
  in
  List.for_all matches t.core && List.for_all Fun.id (List.mapi covered code.Code.stabs)

(* The information vertices of each product: for its labels below [canonical] in their block of [per_block]
   labels, the one qubit where the label's X and Z rows meet. *)
let information (layers : Layers.t) (code : Code.block) ~(per_block : int) ~(canonical : int)
    (products : (Qppm_ast.pkind * int) list list) : int list list =
  let log_x = Array.of_list code.Code.log_x and log_z = Array.of_list code.Code.log_z in
  let on_qubit = Hashtbl.create 256 in
  List.iter (fun vertex -> Hashtbl.replace on_qubit (snd (Layers.site layers vertex)) vertex) layers.vertices;
  let vertex (_, label) =
    if label mod per_block >= canonical then None
    else
      let x = Code.support log_x.(label) in
      match List.filter (fun q -> List.mem q x) (Code.support log_z.(label)) with
      | [ qubit ] -> Hashtbl.find_opt on_qubit qubit
      | _ -> None
  in
  List.map (List.filter_map vertex) products

(* Every vertex of [set] can be reached from the first along augmentation edges within it. *)
let joined (t : t) (set : int list) : bool =
  let edge v w = List.mem_assoc (List.sort compare [ v; w ]) t.pairs in
  let rec grow reached rest =
    match List.partition (fun v -> List.exists (edge v) reached) rest with
    | [], rest -> rest = []
    | next, rest -> grow (next @ reached) rest
  in
  match List.sort_uniq compare set with [] -> true | first :: rest -> grow [ first ] rest

(* The augmentation edges have weight 2 and join the information vertices of each product, and no others; the
   copies of an edge are chained by cycles in each layer. [sets]: the information vertices of each product. *)
let augments (t : t) (layers : Layers.t) (faces : Part_faces.t) (sets : int list list) : bool =
  let within_a_product = function
    | [ v; w ], _ -> List.exists (fun set -> List.mem v set && List.mem w set) sets
    | _ -> false
  in
  let cycle_ends = List.map (fun (x, _) -> Layers.ends layers x) faces.cycles in
  let chained (pair, copies) =
    List.length (List.filter (( = ) pair) cycle_ends) = (copies - 1) * layers.layers
  in
  let all = List.concat sets in
  List.for_all within_a_product t.pairs
  && List.for_all (joined t) sets
  && List.for_all chained t.pairs
  && List.compare_lengths (List.sort_uniq compare all) all = 0
