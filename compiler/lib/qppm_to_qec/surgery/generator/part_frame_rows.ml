(* The frame rows `by R z` of a part: R runs over a basis of the operators (products of declared rows) that
   commute with the products, one row per independent flip pattern on Q; z are the ancilla readouts with
   z . d(q) = f(q) on Q. *)

open Qec_ast
open Surgery_algebra
open Part_support

(* A row for each independent flip pattern of a basis of the commutant, in labels over the 2k declared rows;
   products of rows count (revision 3, E1). *)
let independent (s : Part_support.t) ~ancilla (on_readout : solver) =
  let size = size s and labels = Array.length s.rows in
  let basis = ref [] in
  let reduced v =
    let v = Bytes.copy v in
    List.iter (fun (w, pivot) -> if get v pivot then xor_into v w) !basis;
    v
  in
  let row operator =
    let operator = ones labels operator in
    let flipped = bv size in
    List.iter (fun j -> xor_into flipped s.flips.(j)) operator;
    let left = reduced flipped in
    match ones size left with
    | [] -> None
    | pivot :: _ -> (
        basis := !basis @ [ (left, pivot) ];
        match on_readout.solve (ones size flipped) with
        | Some z -> Some (PrBy (List.map (fun j -> s.labels.(j)) operator, ones ancilla z))
        | None -> refuse "no frame row for a preserved operator (internal)")
  in
  List.filter_map row (null_space labels (List.map (class_of s.rows) s.products))

(* One row per flipped label of the commutant: a seed per orbit of labels, moved by the symmetry. *)
let equivariant (s : Part_support.t) shift ~anc_perm (on_readout : solver) =
  let size = size s and ancilla = Array.length anc_perm in
  let rows members =
    let first = List.hd members in
    match ones size s.flips.(first) with
    | [] -> []
    | flipped -> (
        match on_readout.solve flipped with
        | None -> refuse "no frame row for label %d (internal)" first
        | Some seed ->
            Part_shift.along anc_perm members seed
            |> List.map (fun (j, z) -> PrBy ([ s.labels.(j) ], ones ancilla z)))
  in
  List.concat_map rows (Part_shift.orbits shift (commutant s))
