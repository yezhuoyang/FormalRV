(* What a set of commuting products of declared logical rows touches on its block: the qubits Q with their
   letters, the base checks E that anticommute with them, and the declared rows as they are flipped on Q.

   Bit rows are over the positions of Q, or over the 2k labels (the declared X rows, then the Z rows). *)

open Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

type t = {
  code : Code.block;
  products : ps list;
  letter : Qppm_ast.pkind option array; (* of each data qubit: the one letter that the products have there *)
  qubits : int array; (* Q *)
  position : int array; (* of each data qubit in Q, or -1 *)
  touched : (int * int list) list; (* E: each check that anticommutes with a letter of Q, and where *)
  labels : (Qppm_ast.pkind * int) array;
  rows : ps array; (* of each label: the declared row *)
  flips : Bytes.t array; (* of each label: the positions where its row anticommutes with the letter *)
  classes : Bytes.t array; (* of each position: the labels whose row it flips *)
}

let size s = Array.length s.qubits
let letter s q = Option.get s.letter.(q)

(* The rows of E over Q. *)
let incidence s = List.map (fun (_, positions) -> bits_of (size s) positions) s.touched

(* The labels whose rows commute with every product. *)
let commutant s =
  List.filter (fun j -> List.for_all (commute s.rows.(j)) s.products) (List.init (Array.length s.rows) Fun.id)

(* The labels whose rows anticommute with [p]. *)
let class_of (rows : ps array) (p : ps) : Bytes.t =
  let labels = Array.length rows in
  bits_of labels (List.filter (fun j -> not (commute rows.(j) p)) (List.init labels Fun.id))

(* The sum of the classes of the positions. *)
let class_of_positions s positions =
  let c = bv (Array.length s.rows) in
  List.iter (fun i -> xor_into c s.classes.(i)) positions;
  c

let require_commuting products =
  List.iteri
    (fun i p ->
      List.iteri
        (fun j q -> if i < j && not (commute p q) then refuse "products %d and %d anticommute" i j)
        products)
    products

(* One letter for each qubit, over all products. *)
let letters n products =
  let letter = Array.make n None in
  List.iteri
    (fun j p ->
      for q = 0 to n - 1 do
        match (letter_at p q, letter.(q)) with
        | None, _ -> ()
        | Some l, None -> letter.(q) <- Some l
        | Some l, Some l' when l = l' -> ()
        | Some _, Some _ ->
            refuse "letter conflict at data qubit %d (product %d): the set must be split by letter" q j
      done)
    products;
  letter

let of_products (code : Code.block) (products : (Qppm_ast.pkind * int) list list) : t =
  let n = code.n in
  let products = List.map (product_of_rows n code) products in
  require_commuting products;
  let letter = letters n products in
  let qubits = Array.of_list (List.filter (fun q -> letter.(q) <> None) (List.init n Fun.id)) in
  let size = Array.length qubits in
  let position = Array.make n (-1) in
  Array.iteri (fun i q -> position.(q) <- i) qubits;
  (* where an operator anticommutes with the letters of Q, read from its own sites *)
  let anticommutes (p : ps) (o : Code.oper) =
    List.map fst o.sites
    |> List.filter_map (fun q ->
           if q < n && position.(q) >= 0 then
             match letter_at p q with Some l when Some l <> letter.(q) -> Some position.(q) | _ -> None
           else None)
    |> List.sort_uniq compare
  in
  let touched =
    List.mapi (fun i (o : Code.oper) -> (i, anticommutes (of_oper n o) o)) code.stabs
    |> List.filter (fun (_, positions) -> positions <> [])
  in
  let of_kind kind = List.init code.k (fun i -> (kind, i)) in
  let declared = Array.of_list (code.log_x @ code.log_z) in
  let rows = Array.map (of_oper n) declared in
  let flips = Array.map2 (fun p o -> bits_of size (anticommutes p o)) rows declared in
  let classes = Array.init size (fun _ -> bv (2 * code.k)) in
  Array.iteri (fun j f -> List.iter (fun i -> flip classes.(i) j) (ones size f)) flips;
  {
    code;
    products;
    letter;
    qubits;
    position;
    touched;
    labels = Array.of_list (of_kind Qppm_ast.X @ of_kind Qppm_ast.Z);
    rows;
    flips;
    classes;
  }
