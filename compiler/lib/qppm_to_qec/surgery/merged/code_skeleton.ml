(* The skeleton of a window on one block: a hypergraph on the data qubits that carry a measured letter
   (Measured_vertices). Its core edges are the code's checks that anticommute with a vertex's letter; each pair of
   consecutive labels of a product is joined by an edge between their information vertices. *)

open Surgery_algebra
module Products = Measured_products

type t = {
  measured : Products.t;
  qubits : int array;  (** the data qubit of each vertex *)
  vertex : int array;  (** the vertex of each data qubit, -1 for none *)
  letters : Qppm_ast.pkind option array;  (** the measured letter of each data qubit *)
  core : (int * int list) array;  (** a check of the code and its anticommuting vertices *)
  pairs : (int * int) array;  (** the information vertices of consecutive labels of a product *)
  extra : Products.factor list list;  (** declared rows that the window measures beside the products *)
  operators : (Products.factor list * Bytes.t) list;
      (** everything it measures, the products first, each with its vertices *)
}

let letter (s : t) (v : int) : Qppm_ast.pkind = Option.get s.letters.(s.qubits.(v))

(* The vertices where an operator of the code anticommutes with the measured letter. *)
let anticommuting (vertex : int array) (letters : Qppm_ast.pkind option array) (o : Code.oper) : int list =
  List.filter_map
    (fun (q, p) ->
      if vertex.(q) >= 0 && p <> code_pauli (Option.get letters.(q)) then Some vertex.(q) else None)
    o.Code.sites

(* An information vertex belongs to its label alone among the measured rows. *)
let check_information (m : Products.t) : unit =
  let rows = Array.make m.code.Code.n 0 in
  List.iter
    (List.iter (fun f -> List.iter (fun q -> rows.(q) <- rows.(q) + 1) (Products.support m f)))
    m.products;
  Hashtbl.iter
    (fun label q ->
      if rows.(q) <> 1 then
        Products.refuse "%s: the information qubit %d of label %d lies in %d measured rows" m.window q label
          rows.(q))
    m.information

let core_edges (m : Products.t) vertex letters : (int * int list) array =
  let edge check o =
    match List.sort_uniq compare (anticommuting vertex letters o) with
    | [] -> None
    | vertices -> Some (check, vertices)
  in
  Array.of_list (List.filter_map Fun.id (List.mapi edge m.code.Code.stabs))

let label_pairs (m : Products.t) vertex : (int * int) array =
  let at label = vertex.(Hashtbl.find m.information label) in
  let rec consecutive = function
    | (_, a) :: ((_, b) :: _ as rest) -> (at a, at b) :: consecutive rest
    | _ -> []
  in
  Array.of_list (List.concat_map consecutive m.products)

(* The declared rows outside the products whose support lies on vertices of their letter. *)
let candidates (m : Products.t) vertex letters : Products.factor list =
  let on_vertices ((letter, _) as f) =
    List.for_all (fun q -> vertex.(q) >= 0 && letters.(q) = Some letter) (Products.support m f)
  in
  let of_label label =
    if Hashtbl.mem m.letter_of label then []
    else List.filter on_vertices [ (Qppm_ast.X, label); (Qppm_ast.Z, label) ]
  in
  List.concat (List.init m.code.Code.k of_label)

(* What the window measures: the kernel of the skeleton's incidence is the span of the products, or of them and
   the declared rows that are returned. *)
let measured_operators (m : Products.t) ~vertices ~vertex ~letters ~core ~pairs =
  let on_vertices = Products.positions m ~n:vertices vertex in
  let edges =
    List.map (fun (_, edge) -> bits_of vertices edge) (Array.to_list core)
    @ List.map (fun (a, b) -> bits_of vertices [ a; b ]) (Array.to_list pairs)
  in
  let in_kernel v = List.for_all (fun edge -> dot edge v = 0) edges in
  let kernel = Lp_canonical.kernel vertices edges in
  let products = List.map (fun p -> (p, on_vertices p)) m.products in
  List.iteri
    (fun j (_, v) ->
      if not (in_kernel v) then
        Products.refuse "%s: product %d is not in the kernel of the skeleton (internal)" m.window j)
    products;
  let reduce, add, _ = Lp_canonical.echelon vertices in
  List.iter
    (fun (_, v) -> if not (add v) then Products.refuse "%s: the products are dependent" m.window)
    products;
  let extra =
    if List.length kernel <= List.length products then []
    else
      let independent f =
        let v = on_vertices [ f ] in
        if in_kernel v && add v then Some ([ f ], v) else None
      in
      let extra = List.filter_map independent (candidates m vertex letters) in
      if List.exists (fun u -> Lp_canonical.weight vertices (reduce u) <> 0) kernel then
        Products.refuse
          "%s: the measured supports carry a codeword that is neither a product nor a declared row: the \
           window would measure an operator it cannot name"
          m.window;
      extra
  in
  (List.map fst extra, products @ extra)

let of_products (m : Products.t) : t =
  let n = m.code.Code.n in
  let letters = Measured_vertices.letters m in
  let qubits = Array.of_list (List.filter (fun q -> letters.(q) <> None) (List.init n Fun.id)) in
  let vertex = Array.make n (-1) in
  Array.iteri (fun v q -> vertex.(q) <- v) qubits;
  check_information m;
  let core = core_edges m vertex letters in
  let pairs = label_pairs m vertex in
  let extra, operators = measured_operators m ~vertices:(Array.length qubits) ~vertex ~letters ~core ~pairs in
  { measured = m; qubits; vertex; letters; core; pairs; extra; operators }
