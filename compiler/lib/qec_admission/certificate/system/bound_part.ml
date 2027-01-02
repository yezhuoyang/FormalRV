(* A certified part as the slots that bind it read it: what it measures, in the coordinates of its `gives`. *)

open Surgery_algebra
open Surgery_refusal
open Surgery_parts

type t = {
  view : part_view;
  gives : Part_products.given array;
  position : (int, int) Hashtbl.t; (* of each `gives` index in that array *)
  given_by : Bytes.t array; (* of each: the new checks it names *)
  kernel : (Bytes.t * Bytes.t) list; (* the part's kernel, with the coordinates of each class *)
  relations : Bytes.t list; (* among the classes of the gives *)
  operator : int list -> Bytes.t option; (* labels that pair to 1 exactly with the given positions *)
  news_on : int list array; (* the new checks on each ancilla *)
}

let news part = Array.length part.view.rows.news
let ancilla part = part.view.rows.part.pancilla

(* The coordinates of a class in the gives, by their echelon form. *)
let coordinates (view : part_view) echelon ~gives cls =
  let left = Bytes.copy cls and coords = bv gives in
  List.iter
    (fun (row, combination, pivot) ->
      if get left pivot then (
        xor_into left row;
        xor_into coords combination))
    echelon;
  if first_one left <> None then
    refuse_part view.rows.part "a kernel class outside its products (internal: the part-level A-S4 holds)";
  coords

let of_view (view : part_view) : t =
  let gives = Array.of_list view.gives in
  let count = Array.length gives and labels = Array.length view.declared_flips in
  let position = Hashtbl.create (max 1 count) in
  Array.iteri (fun i (g : Part_products.given) -> Hashtbl.replace position g.index i) gives;
  let classes = Array.map (fun (g : Part_products.given) -> g.labels) gives in
  let echelon, relations = rref labels (Array.to_list classes) in
  let solver = solver labels (Array.to_list classes) in
  (* the solver's answer is verified *)
  let operator wanted =
    let pairs_right v i = dot v classes.(i) = if List.mem i wanted then 1 else 0 in
    match solver.solve wanted with
    | Some v when List.for_all (pairs_right v) (List.init count Fun.id) -> Some v
    | _ -> None
  in
  {
    view;
    gives;
    position;
    given_by =
      Array.map (fun (g : Part_products.given) -> bits_of (Array.length view.rows.news) g.checks) gives;
    kernel = List.map (fun (u, c) -> (u, coordinates view echelon ~gives:count c)) view.kernel;
    relations;
    operator;
    news_on = Part_rows.news_on view.rows;
  }
