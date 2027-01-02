(* A declared symmetry of the code (phase 0b, Y5), and how it acts on a part. With one, a window whose products
   are single labels closed under the shift is generated equivariantly: the logical-check and frame rows of an
   orbit of labels are one seed row moved by the shift; the rows of a fixed label are averaged over the group
   (the order is odd), so the whole part is invariant. *)

open Surgery_algebra
open Part_support

(* A permutation [perm] of the data qubits, of order [order], that maps checks to checks, and the permutation
   [label] that it induces on the 2k labels (X rows, then Z rows): the row of label (label j) is perm applied to
   the row of label j, as an operator, or label j = j for a row whose class is fixed.
   [sym_name] and [stride]: the `.qec` declaration this shift is (`symmetry NAME of CODE shift=order
   labels=stride`), used to print the rows of the part as families; [perm] and [label] must be its maps. *)
type t = { perm : int array; order : int; label : int array; sym_name : string; stride : int }

(* The shift on the support of one window. *)
type action = {
  shift : t;
  pos : int array; (* positions of Q *)
  checks : int array; (* base checks *)
  plabel : int list; (* the label that each product is *)
}

(* The image of each position, refused unless Q and its letters are invariant. *)
let positions shift (s : Part_support.t) =
  Array.map
    (fun q ->
      let q' = shift.perm.(q) in
      if s.position.(q') < 0 || s.letter.(q') <> s.letter.(q) then
        refuse "the window is not invariant under the shift (data qubit %d)" q;
      s.position.(q'))
    s.qubits

let checks shift (code : Code.block) =
  let key move (o : Code.oper) = List.sort compare (List.map (fun (q, l) -> (move q, l)) o.sites) in
  let index = Hashtbl.create 4096 in
  List.iteri (fun i o -> Hashtbl.replace index (key Fun.id o) i) code.stabs;
  List.mapi
    (fun i o ->
      match Hashtbl.find_opt index (key (fun q -> shift.perm.(q)) o) with
      | Some j -> j
      | None -> refuse "the shift does not map check %d to a check" i)
    code.stabs
  |> Array.of_list

(* The products as labels: single rows, and closed under the shift. *)
let product_labels shift k products =
  let labels =
    List.map
      (function
        | [ (Qppm_ast.X, i) ] -> i
        | [ (Qppm_ast.Z, i) ] -> k + i
        | _ -> refuse "with a shift, every product must be one declared row")
      products
  in
  List.iter
    (fun j ->
      if not (List.mem shift.label.(j) labels) then
        refuse "the products are not closed under the shift (label %d)" j)
    labels;
  labels

let act shift (s : Part_support.t) (products : (Qppm_ast.pkind * int) list list) : action =
  let pos = positions shift s in
  let checks = checks shift s.code in
  { shift; pos; checks; plabel = product_labels shift s.code.k products }

(* A bit row moved by a permutation of its positions. *)
let moved (perm : int array) row =
  let size = Array.length perm in
  let image = bv size in
  List.iter (fun i -> flip image perm.(i)) (ones size row);
  image

(* The orbits of the labels, each from its first member on. *)
let orbits shift labels =
  let seen = Array.make (Array.length shift.label) false in
  let rec orbit j =
    if seen.(j) then []
    else begin
      seen.(j) <- true;
      j :: orbit shift.label.(j)
    end
  in
  List.filter (( <> ) []) (List.map orbit labels)

(* The row of each member of an orbit, from the row of the first. *)
let along perm orbit seed =
  let row = ref seed in
  List.map
    (fun label ->
      let here = !row in
      row := moved perm here;
      (label, here))
    orbit
