(* The products that a surgery window measures on one block of a lifted-product code, named by the code's declared
   logical rows. *)

open Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

(* A letter on a logical label. *)
type factor = Qppm_ast.pkind * int

type t = {
  window : string;  (** the name that a refusal gives *)
  code : Code.block;
  canonical : int;
      (** the canonical labels are those below it (the residual pairs of a code with k > r^2 l come after) *)
  log_x : Code.oper array;
  log_z : Code.oper array;
  products : factor list list;
  letter_of : (int, Qppm_ast.pkind) Hashtbl.t;  (** the letter that a label is measured in *)
  information : (int, int) Hashtbl.t;  (** the information qubit of a measured label *)
}

let row (m : t) ((letter, label) : factor) : Code.oper =
  match letter with Qppm_ast.X -> m.log_x.(label) | _ -> m.log_z.(label)

let support (m : t) (f : factor) : int list = Code.support (row m f)

(* The one qubit where a label's X and Z rows meet. *)
let information_qubit (m : t) (label : int) : int =
  let xs = support m (Qppm_ast.X, label) in
  match List.filter (fun q -> List.mem q xs) (support m (Qppm_ast.Z, label)) with
  | [ q ] -> q
  | l ->
      refuse "%s: the X and Z rows of label %d meet on %d qubits (a canonical basis meets on one)" m.window
        label (List.length l)

(* The letter of each measured label; a label is in one factor of one product. *)
let letters ~(window : string) ~(labels : int) (products : factor list list) : (int, Qppm_ast.pkind) Hashtbl.t
    =
  let letter_of = Hashtbl.create 64 in
  let add product (letter, label) =
    if letter = Qppm_ast.Y then
      refuse
        "%s: product %d has a Y factor (the one-way permutation of the paper's Lemma \
         hypergraph-intertwining-one-way is not built)"
        window product;
    if label < 0 || label >= labels then
      refuse "%s: product %d names label %d of %d" window product label labels;
    if Hashtbl.mem letter_of label then
      refuse "%s: label %d is in two factors: the products are not logically disjoint" window label;
    Hashtbl.replace letter_of label letter
  in
  List.iteri
    (fun j product ->
      if product = [] then refuse "%s: product %d is empty" window j;
      List.iter (add j) product)
    products;
  letter_of

let create ?canonical ~(window : string) (code : Code.block) (products : factor list list) : t =
  let labels = code.Code.k in
  let m =
    {
      window;
      code;
      canonical = Option.value ~default:labels canonical;
      log_x = Array.of_list code.Code.log_x;
      log_z = Array.of_list code.Code.log_z;
      products;
      letter_of = letters ~window ~labels products;
      information = Hashtbl.create 64;
    }
  in
  List.iter
    (List.iter (fun (_, label) -> Hashtbl.replace m.information label (information_qubit m label)))
    products;
  m

(* A product's qubits among [n] positions, a qubit at [position]. *)
let positions (m : t) ~(n : int) (position : int array) (product : factor list) : Bytes.t =
  let v = bv n in
  List.iter (fun f -> List.iter (fun q -> flip v position.(q)) (support m f)) product;
  v
