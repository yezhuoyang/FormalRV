(* The circuit that measures one declared check through a check qubit of its own (design 4.2). *)

open Sysc_ir

type t = {
  prep : prog list;  (** from |0> to the state that controls the ladder, or stays its target *)
  ladder : (int * Code.pauli * prog) list;
      (** the gates, in the order of the check's sites: the site, the Pauli it applies there, the gate *)
  read : prog list;
}

(* A positive check of Z letters alone is collected on the check qubit; any other check is controlled by it. *)
let of_check ~(anc : qubit) ~(dq : int -> qubit) ~(out : band) (h : Code.oper) : t =
  let controls = h.negative || Code.uniform_kind h <> Some Code.PZ in
  let gate (site, letter) =
    let g =
      if controls then G2 (Expand_operands.ctrl_gate letter, anc, dq site) else G2 ("CNOT", dq site, anc)
    in
    (site, letter, Op g)
  in
  {
    prep =
      ((if controls then [ Op (G1 ("H", anc)) ] else []) @ if h.negative then [ Op (G1 ("Z", anc)) ] else []);
    ladder = List.map gate h.sites;
    read = [ Op (Meas ((if controls then Sys_ast.BX else Sys_ast.BZ), anc, out)) ];
  }

let gates (c : t) : prog list = List.map (fun (_, _, gate) -> gate) c.ladder
let whole (c : t) : prog = seq_all (c.prep @ gates c @ c.read)
