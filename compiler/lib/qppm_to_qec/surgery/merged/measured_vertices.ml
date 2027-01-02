(* The data qubits that a window's skeleton has as vertices, each with its measured letter.

   A measured row of letter L lies in one column (Z) or row (X) of the code: the canonical rows of letter L that
   share qubits with it, transitively. The vertices of that column are all its qubits but the information qubits
   of the labels not measured there: the classical code of the column, punctured on the unmeasured information
   coordinates and on nothing else (the paper's remark after Lemma monomial-matrix-no-ancilla-logical: a puncture
   that keeps the rank of the incidence leaves no logical operator on the ancilla). *)

module Products = Measured_products

(* The canonical rows of one letter through each data qubit. *)
let rows_at (m : Products.t) (letter : Qppm_ast.pkind) : int list array =
  let rows = Array.make m.code.Code.n [] in
  for label = 0 to m.canonical - 1 do
    List.iter (fun q -> rows.(q) <- label :: rows.(q)) (Products.support m (letter, label))
  done;
  rows

(* The canonical labels of the column of [label]: [rows_at] are the rows of its letter. *)
let column (m : Products.t) (rows_at : int list array) ((letter, label) : Products.factor) :
    (int, unit) Hashtbl.t =
  let found = Hashtbl.create 64 and queue = Queue.create () in
  let visit label =
    if not (Hashtbl.mem found label) then (
      Hashtbl.replace found label ();
      Queue.add label queue)
  in
  visit label;
  while not (Queue.is_empty queue) do
    let next = Queue.pop queue in
    List.iter (fun q -> List.iter visit rows_at.(q)) (Products.support m (letter, next))
  done;
  found

(* The measured letter of each data qubit, None off the vertices. *)
let letters (m : Products.t) : Qppm_ast.pkind option array =
  let letter_at = Array.make m.code.Code.n None in
  let set letter label q =
    match letter_at.(q) with
    | None -> letter_at.(q) <- Some letter
    | Some other when other = letter -> ()
    | Some _ ->
        Products.refuse "%s: data qubit %d carries X in one measured column and Z in another (label %d)"
          m.window q label
  in
  let z_rows = lazy (rows_at m Qppm_ast.Z) and x_rows = lazy (rows_at m Qppm_ast.X) in
  let read = Hashtbl.create 16 in
  let read_column ((letter, label) as factor) =
    let labels = column m (Lazy.force (if letter = Qppm_ast.X then x_rows else z_rows)) factor in
    let unmeasured = Hashtbl.create 64 in
    Hashtbl.iter
      (fun u () ->
        Hashtbl.replace read (letter, u) ();
        if Hashtbl.find_opt m.letter_of u <> Some letter then
          Hashtbl.replace unmeasured (Products.information_qubit m u) ())
      labels;
    Hashtbl.iter
      (fun u () ->
        List.iter
          (fun q -> if not (Hashtbl.mem unmeasured q) then set letter label q)
          (Products.support m (letter, u)))
      labels
  in
  let add ((letter, label) as factor) =
    if label >= m.canonical then List.iter (set letter label) (Products.support m factor)
    else if not (Hashtbl.mem read factor) then read_column factor
  in
  List.iter (List.iter add) m.products;
  letter_at
