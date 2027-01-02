(* The checks of the merged code of a window: the code's checks with Z on the ancilla that deforms them, the new
   checks with X on theirs, and the flux rows, all Z. The ancilla's qubits come after the code's. *)

open Surgery_algebra
module Layers = Part_layers

type t = {
  qubits : int;
  checks : Code.oper list;
  consistent : bool;  (** the checks commute, and no product of them is -1 *)
  logicals : int;  (** logical qubits: qubits less independent checks *)
}

let of_part (code : Code.block) (layers : Layers.t) ~(ancilla : int) ~(deformed : (int * int) list)
    ~(flux : int list list) : t =
  let on letter = List.map (fun x -> (code.Code.n + x, letter)) in
  let gained = group_deformations ~checks:(List.length code.Code.stabs) ~ancilla deformed in
  let stabilizer i (o : Code.oper) = { o with Code.sites = o.Code.sites @ on Code.PZ gained.(i) } in
  let added (c : Layers.check) =
    let data = match c.data with Some (letter, q) -> [ (q, code_pauli letter) ] | None -> [] in
    { Code.negative = c.negative; sites = data @ on Code.PX c.ancilla }
  in
  let checks =
    List.mapi stabilizer code.Code.stabs
    @ List.map added (Array.to_list layers.checks)
    @ List.map (fun qubits -> { Code.negative = false; sites = on Code.PZ qubits }) flux
  in
  let qubits = code.Code.n + ancilla in
  let rank, consistent = Code.symplectic_analysis qubits checks in
  { qubits; checks; consistent; logicals = qubits - rank }

(* The largest number of qubits in a check, and of checks on a qubit. *)
let weight (checks : Code.oper list) : int =
  List.fold_left (fun most (o : Code.oper) -> max most (List.length o.Code.sites)) 0 checks

let degree ~(qubits : int) (checks : Code.oper list) : int =
  let on = Array.make qubits 0 in
  List.iter (fun (o : Code.oper) -> List.iter (fun (q, _) -> on.(q) <- on.(q) + 1) o.Code.sites) checks;
  Array.fold_left max 0 on
