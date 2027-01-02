(* C2, the signed product of Pauli rows that a merge declares.  The checks use this table; the expansion they check
   has its own (`Expand_operands.factor_row_of`). *)

(* p q = i^k r: the letter r (None: the identity) and k *)
let times p q =
  match (p, q) with
  | Code.PX, Code.PZ -> (Some Code.PY, 3)
  | Code.PZ, Code.PX -> (Some Code.PY, 1)
  | Code.PX, Code.PY -> (Some Code.PZ, 1)
  | Code.PY, Code.PX -> (Some Code.PZ, 3)
  | Code.PY, Code.PZ -> (Some Code.PX, 1)
  | Code.PZ, Code.PY -> (Some Code.PX, 3)
  | _ -> (None, 0)

(* The product of rows, each its sign and its letters at named sites, multiplied in order: the letters and the
   phase in quarter turns.  It is an observable only when the phase is real. *)
let product (rows : (bool * (string * Code.pauli) list) list) : (string * Code.pauli) list * int =
  let site (letters, phase) (key, letter) =
    match List.assoc_opt key letters with
    | None -> (letters @ [ (key, letter) ], phase)
    | Some before ->
        let letter, turns = times before letter in
        let others = List.remove_assoc key letters in
        ((match letter with Some p -> others @ [ (key, p) ] | None -> others), phase + turns)
  in
  let row (letters, phase) (negative, sites) =
    List.fold_left site (letters, if negative then phase + 2 else phase) sites
  in
  List.fold_left row ([], 0) rows
