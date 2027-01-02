(* What a canonical merge declares: a helper qubit, and for each round two check qubits and two outcome bits. Bit 0 is the
   product's, bit 1 the helper's own X check. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

type t = {
  rounds : int;
  round : string;  (** the loop variable of the rounds *)
  helper : qubit;
  check : int -> qubit;  (** the two check qubits of a round *)
  outcome : int -> band;  (** its two outcome bits *)
}

let read (e : env) (m : Qec_ast.merged_blk) ~(rounds : int) : t =
  require_width "canonical surgery ancilla" m.manc (Lit 1);
  require_width "canonical surgery check workspace" m.mcheck_anc (Lit (2 * rounds));
  require_width "canonical surgery outcomes" m.mout (Lit (2 * rounds));
  let helper_group, helper_offset = anc_group e m.manc and group, offset = anc_group e m.mcheck_anc in
  let round = fresh e "rv_s" in
  let in_round base j = fold (Add (base, Add (Mul (Var round, Lit 2), Lit j))) in
  {
    rounds;
    round;
    helper = QG (helper_group, helper_offset);
    check = (fun j -> QG (group, in_round offset j));
    outcome = (fun j -> BQ (Rec, in_round m.mout.lo j, Lit 1));
  }

let helper_check (b : t) : prog list =
  let check = b.check 1 in
  [ Op (G1 ("H", check)); Op (G2 ("CNOT", check, b.helper)); Op (Meas (Sys_ast.BX, check, b.outcome 1)) ]

let in_rounds (b : t) (round : prog list) : prog = For (b.round, Lit 0, Lit b.rounds, seq_all round)

(** The merge is open for its extraction and its split, which read its last round's outcome. *)
let open_seam ?lattice (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) ~(helper : qubit)
    ~(rounds : int) : unit =
  let parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (rounds - 1)))), Lit 2) in
  e.seam <- Some { helper; parity; target; mname = Some m.mname; fan = m.mfan; more_helpers = []; lattice }
