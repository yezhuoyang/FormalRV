(* The logical checks of a part (bridge qubits inside the part). The kernel K of the E-incidence holds logical
   classes outside the span of the products; one ancilla qubit per dimension of K / W, with a row over Q that
   vanishes on W, so that the window measures exactly the products (lemma, step 3). *)

open Surgery_algebra
open Part_support

type t = {
  rows : Bytes.t array;
  orbit : (int * int) array; (* under a shift: the first label of each row's orbit, and the place in it *)
}

(* The span of the products' classes, in echelon form, and what is left of a class modulo it. *)
let modulo_products (s : Part_support.t) =
  let on_support p = List.filter_map (fun q -> Option.map (fun _ -> s.position.(q)) (letter_at p q)) in
  let span, _ =
    rref (Array.length s.rows)
      (List.map (fun p -> class_of_positions s (on_support p (Array.to_list s.qubits))) s.products)
  in
  fun c ->
    let c = Bytes.copy c in
    List.iter (fun (r, _, pivot) -> if get c pivot then xor_into c r) span;
    c

(* The coordinates of a vector in a basis in echelon form. *)
let coordinates basis v =
  let v = Bytes.copy v and c = bv (List.length basis) in
  List.iteri
    (fun i (r, _, pivot) ->
      if get v pivot then (
        xor_into v r;
        flip c i))
    basis;
  c

(* One row per vector of a basis of K / W. *)
let independent (s : Part_support.t) (on_kernel : solver) (classes : Bytes.t array) : t =
  let left = List.map (modulo_products s) (Array.to_list classes) in
  let basis, _ = rref (Array.length s.rows) left in
  let coords = Array.of_list (List.map (coordinates basis) left) in
  let row i =
    match
      on_kernel.solve (List.filter (fun t -> get coords.(t) i) (List.init (Array.length coords) Fun.id))
    with
    | Some row -> row
    | None -> refuse "no logical-check row for class %d (internal)" i
  in
  { rows = Array.init (List.length basis) row; orbit = [||] }

(* The rows of one orbit of labels: one functional per label, [L(u) anticommutes with that row]. *)
let orbit_rows (action : Part_shift.action) (on_kernel : solver) (classes : Bytes.t array) members =
  let first = List.hd members and order = action.shift.order in
  if List.length members <> 1 && List.length members <> order then
    refuse "label %d has an orbit of %d under the shift (1 or %d supported)" first (List.length members) order;
  let kernel = Array.length classes in
  let values j = bits_of kernel (List.filter (fun t -> get classes.(t) j) (List.init kernel Fun.id)) in
  let values = List.map values members in
  let solve value =
    match on_kernel.solve (ones kernel value) with
    | Some row -> row
    | None -> refuse "no logical-check row for label %d (internal)" first
  in
  (* a fixed functional: the group average is an invariant solution (the order is odd) *)
  let average row =
    let sum = bv (Array.length action.pos) and row = ref row in
    for _ = 1 to order do
      xor_into sum !row;
      row := Part_shift.moved action.pos !row
    done;
    [ (sum, (first, 0)) ]
  in
  match (List.length (fst (rref kernel values)), members) with
  | 0, _ -> []
  | _, [ _ ] -> average (solve (List.hd values))
  | 1, _ ->
      (* the functionals of the orbit span an invariant space; of rank 1 it is spanned by their sum (nonzero: the
         orbit is transitive and odd), and one invariant row replaces the family *)
      let sum = bv kernel in
      List.iter (xor_into sum) values;
      average (solve sum)
  | _ ->
      Part_shift.along action.pos members (solve (List.hd values))
      |> List.mapi (fun place (_, row) -> (row, (first, place)))

(* One functional per label of the commutant; together they vanish exactly on the products' span when the
   products are single rows. The rows of label orbits come first (block-cyclic ancilla), the fixed ones last. *)
let equivariant (s : Part_support.t) (action : Part_shift.action) on_kernel classes : t =
  let rows = List.map (orbit_rows action on_kernel classes) (Part_shift.orbits action.shift (commutant s)) in
  let moved, fixed = List.partition (fun orbit -> List.length orbit > 1) rows in
  let rows = Array.of_list (List.concat (moved @ fixed)) in
  { rows = Array.map fst rows; orbit = Array.map snd rows }

let of_kernel s action kernel =
  let on_kernel = solver (size s) kernel in
  let classes = Array.of_list (List.map (fun u -> class_of_positions s (ones (size s) u)) kernel) in
  match action with
  | None -> independent s on_kernel classes
  | Some action -> equivariant s action on_kernel classes
