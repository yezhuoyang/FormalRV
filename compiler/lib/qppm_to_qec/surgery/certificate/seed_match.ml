(* Whether a code is copies of a canonical lifted-product code, and its skeleton that code's punctured classical
   code. *)

module Canonical = Lp_canonical
module Layers = Part_layers

(* The code is [blocks] blocks of the seed's code side by side. *)
let same_code ~(blocks : int) (seed : Canonical.seed) (code : Code.block) : bool =
  let x_checks, z_checks = Canonical.checks seed in
  let checks =
    Array.append (Array.map (Code.uniform Code.PX) x_checks) (Array.map (Code.uniform Code.PZ) z_checks)
  in
  let per_block = Array.length checks and qubits = code.Code.n / blocks in
  let is_copy i (o : Code.oper) =
    let offset = i / per_block * qubits in
    let sites = List.map (fun (q, p) -> (q + offset, p)) checks.(i mod per_block).Code.sites in
    List.sort compare sites = List.sort compare o.Code.sites
  in
  List.length code.Code.stabs = blocks * per_block && List.for_all Fun.id (List.mapi is_copy code.Code.stabs)

(* A vertex on a pivot fibre of the left block, in a block of [qubits] qubits: (pivot, information) for the letter
   Z, (information, pivot) for X. *)
let on_pivot_fibre (canonical : Canonical.canonical) (layers : Layers.t) ~(qubits : int) (vertex : int) : bool
    =
  let seed = canonical.cseed in
  let letter, qubit = Layers.site layers vertex in
  let qubit = qubit mod qubits in
  let fibre = qubit / seed.l in
  let row = fibre / Canonical.cols_ seed and col = fibre mod Canonical.cols_ seed in
  let pivot i = List.mem i canonical.pivots and information i = List.mem i canonical.info in
  qubit < Canonical.left_qubits seed
  && match letter with Qppm_ast.Z -> pivot row && information col | _ -> information row && pivot col

let monomial (seed : Canonical.seed) : bool =
  Array.for_all (Array.for_all (fun polynomial -> List.length polynomial = 1)) seed.a

(* A bound on the least weight of a syndrome of the skeleton, whose augmentation edges have [least_copies]. *)
let least_syndrome_weight (seed : Canonical.seed) ~(least_copies : int option) : int =
  let doubled = match least_copies with None -> true | Some copies -> copies >= 2 in
  if monomial seed && Canonical.rows_ seed >= 2 && doubled then 2 else 1
