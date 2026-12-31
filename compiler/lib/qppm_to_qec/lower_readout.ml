(* The optional pass `dead-port-read` on VQEC (docs/design/QPPM_TO_QEC_PASSES.md §8.10;
   Lean: FormalRV/Compile/Passes/Readout/ReadoutPass.lean, `readoutPass`).

   R1's policy (`Measurement_lowering.dead_port_readout`): every measurement of one port factor of kind X or Z
   becomes a destructive readout of its block, when the code's logical-0 representative of that
   kind is uniform (every non-identity factor is that kind) and positive, with k = 1 or
   `port-read-any-k`.  Under a layout file too: every port is a
   `LogicalAncilla` block of the ancilla code (`Lower_passes`), the [code] the pass reads its width
   from, whatever codes the data families use.  The readout band is the representative's support.
   Only a port prepared earlier in the same loop trip is read out (R1: the port's preparation is
   at the measurement's loop depth): a port prepared before an enclosing loop is measured again
   by the next trip.

   The rewrite changes no meaning: a readout leaf means the measurement of its port factor
   (Lean `LayoutM.vevalL_readoutPass`).  Resolution marks the port consumed, so a later reference to it is
   refused, as R1 refuses it (Lean: `Lays.readout` puts a mask on the port). *)

open Lower_ir

let enabled ~(layout : 'a option) =
  ignore layout;
  !(Optional_passes.dead_port_read.cell)

(** The readout band's width for a port of [kind], when the code reads that kind out. *)
let width (code : Code.block) (kind : Qppm_ast.pkind) : int option =
  let pauli = match kind with Qppm_ast.X -> Some Code.PX | Qppm_ast.Z -> Some Code.PZ | _ -> None in
  match pauli with
  | None -> None
  | Some pauli -> (
      match Code.logical_row code pauli 0 with
      | Some row
        when (code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
             && Code.uniform_kind row = Some pauli
             && not row.Code.negative ->
          Some (List.length (Code.support row))
      | _ -> None)

(** The source slots a preparation binds (`Local_plan.preparation`'s ports). *)
let prepared (species : Qppm_ast.magic_species) (slot : Gexpr.idx) : Gexpr.idx list =
  let width = match species with Qppm_ast.CczState -> 3 | AutoCczState -> 9 | TState | YPlus -> 1 in
  List.init width (fun i -> Gexpr.norm (Gexpr.fold (if i = 0 then slot else Gexpr.Add (slot, Gexpr.Lit i))))

(** The pass on one body, from the slots prepared earlier in the current loop trip ([local]); returns the
    rewritten body and the slots prepared once it has run. A loop body starts from none. A port a branch arm
    or a guard prepares is counted too: a later use of it is refused either way. A callee's body is rewritten
    with its gadget. *)
let rec apply_in ~(code : Code.block) (local : Gexpr.idx list) (p : prog) : prog * Gexpr.idx list =
  match p with
  | Leaf (Measure { operands = [ (Port (e, kind, _) as op) ]; dst; _ })
    when List.mem (Gexpr.norm (Gexpr.fold e)) local -> (
      match width code kind with
      | Some w -> (Leaf (Readout { operand = op; dst; width = w; reset = false }), local)
      | None -> (p, local))
  | Leaf (Prepare { species; slot }) -> (p, prepared species slot @ local)
  | Skip | Leaf _ | Dead | Call _ | Stop _ -> (p, local)
  | Seq (a, b) ->
      let a', l1 = apply_in ~code local a in
      let b', l2 = apply_in ~code l1 b in
      (Seq (a', b'), l2)
  | For (v, lo, hi, b, src) -> (For (v, lo, hi, fst (apply_in ~code [] b), src), local)
  | ForDown (v, hi, b, src) -> (ForDown (v, hi, fst (apply_in ~code [] b), src), local)
  | If (g, a, b) ->
      (* Each arm's result extends [local]; keep one copy of it. *)
      let a', la = apply_in ~code local a in
      let b', lb = apply_in ~code local b in
      let fresh = List.filteri (fun i _ -> i < List.length la - List.length local) la in
      (If (g, a', b'), fresh @ lb)
  | When (s, b) ->
      let b', lb = apply_in ~code local b in
      (When (s, b'), lb)
  | WhenNot (s, b) ->
      let b', lb = apply_in ~code local b in
      (WhenNot (s, b'), lb)

let apply ~(code : Code.block) (p : prog) : prog = fst (apply_in ~code [] p)
