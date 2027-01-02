(* Rounds and preparations that a premise stands for (`premise=pipelined_round`, `premise=one_round_prep`). *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_premise

(* One SE round over the whole block: no member range, no phase. *)
let one_plain_round (rounds : idx) (site : Qec_ast.extract_site) =
  lit_eq rounds (Lit 1) && site.erange = None && site.ephase = None

(* The run of such extractions at the head of the list, and what follows it. *)
let rec plain_rounds : Qec_ast.prog list -> Qec_ast.extract_site list * Qec_ast.prog list = function
  | Stmt (Extract (rounds, Some site)) :: rest when one_plain_round rounds site ->
      let sites, after = plain_rounds rest in
      (site :: sites, after)
  | rest -> ([], rest)

(* One extraction as the premise, on each of its blocks: the premise holds the data qubits and the measure
   qubits and writes nothing, then the measure qubits are read into the round's syndrome bits. The measure
   qubits are one group, requested before the premise and released after the readout; the data qubits are free
   once the premise ends, and the block's next route may run beside the readout. *)
let premised_round (e : env) (site : Qec_ast.extract_site) : prog list =
  let plan =
    match
      Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name:None ~last_parents:None (Some site)
    with
    | Ok plan -> plan
    | Error m -> refuse "%s: pipelined_round: %s" e.unit_name m
  in
  let slots, _ = Qec_extraction_targets.slots plan in
  let checks = per_round e in
  let on_block (factor, present, position) =
    let measured = fresh e "rv_pm" in
    premise_noted "pipelined_round";
    let qubits = premise_blocks e [ factor ] @ List.init checks (fun i -> QG (measured, Lit i)) in
    let bit i = fold (Add (site.edst.lo, Add (Mul (position, Lit checks), Lit i))) in
    let read i = Op (Meas (Sys_ast.BZ, QG (measured, Lit i), BQ (Syn, bit i, Lit 1))) in
    when_present e present
      (seq_all
         (Def (measured, Lit checks, GPhys)
         :: Op (Premise ("pipelined_round", qubits, []))
         :: List.init checks read))
  in
  Hashtbl.replace premised (e.unit_name, "extract:" ^ pp (fold site.edst.lo)) ();
  List.map on_block slots

(* A transversal gate and the rounds of its blocks (`transversal CX c t; extract c; extract t`): Zhou2025's SE
   round after the gate, pipelined with the next move. The decode of the syndrome bits stays the compiler's;
   the workspace of the round (`using`) is not needed. *)
let gate_and_rounds : Statement_run.t =
 fun expand e -> function
  | (Stmt (Transversal _) as gate) :: (Stmt (Extract (rounds, Some site)) :: _ as after)
    when premise_on "pipelined_round" && one_plain_round rounds site && e.families = None && e.seam = None
         && premise_code_ok "pipelined_round" [ e.code ] ->
      let pre = flush_pending e in
      let gate = expand e gate in
      let sites, rest = plain_rounds after in
      Some ([ pre; gate; seq_all (List.concat_map (premised_round e) sites) ], rest)
  | _ -> None

(* |0> or |+> on a block, whose encoding becomes the premise's one round. *)
let preparation : Statement_run.t =
 fun _ e ->
  let premise qubits written =
    premise_noted "one_round_prep";
    Hashtbl.replace premised (e.unit_name, "prep:" ^ written) ();
    Op (Premise ("one_round_prep", qubits, []))
  in
  function
  | Stmt (PrepState ((PSPlus | PSZero), PFresh b)) :: rest
    when premise_on "one_round_prep"
         && lit_eq (width_of b) (Lit 1)
         && premise_code_ok "one_round_prep" [ e.code ] ->
      let pre = flush_pending e in
      let group, first = port_of e b.lo in
      let qubits = List.init e.code.n (fun i -> QG (group, fold (Add (first, Lit i)))) in
      Some ([ pre; premise qubits (pp (fold b.lo)) ], rest)
  | Stmt (PrepState ((PSPlus | PSZero), PLogical f)) :: rest
    when premise_on "one_round_prep" && premise_code_ok "one_round_prep" [ factor_code e f ] ->
      (* an existing block prepared again (a reset) *)
      let pre = flush_pending e in
      let qubits = premise_blocks e [ f ] in
      Some ([ pre; premise qubits (f.lfam ^ ":" ^ pp (fold f.patch)) ], rest)
  | _ -> None
