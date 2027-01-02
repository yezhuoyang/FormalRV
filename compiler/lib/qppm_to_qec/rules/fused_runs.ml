(* R1, runs of statements that one operation of the target replaces.  A rule reads the head of a program and
   answers with the operation and the statements after the run; [at_head] tries the rules in their order. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Measurement_lowering
open Gate_patterns
open Fused_two_qubit
open Fused_ccz
open Transversal_rules
open Ccz_lowering
open Fused_toffoli

type run = { before : ast option;  (** lowered before the operation *) operation : unit -> prog; rest : ast }

let followed_by (rest : ast) (operation : unit -> prog) : run = { before = None; operation; rest }

(* A pattern on the first [length] statements, for a pass that may be switched off. *)
let pattern (enabled : bool) (length : int) (matches : ast list -> 'a option) (p : ast) : ('a * ast) option =
  match if enabled then spine_take length p else None with
  | Some (items, rest) -> Option.map (fun found -> (found, rest)) (matches items)
  | None -> None

(* The qubits of a three-qubit gate are distinct, or that is an obligation. *)
let note_distinct (factors : pfactor list) : unit =
  let key f = key f.qubit in
  let positive = function Lit n -> n > 0 | _ -> false in
  let separated f g = positive (fold (Sub (key f, key g))) || positive (fold (Sub (key g, key f))) in
  let rec distinct = function [] -> true | f :: rest -> List.for_all (separated f) rest && distinct rest in
  if not (distinct factors) then incr fused_cx_obligations

let three_qubit_gate ~(toffoli : bool) (c : ctx) a b target () : prog =
  match if !autoccz_enabled then lower_autoccz ~toffoli c a b target else None with
  | Some p -> p
  | None -> lower_ccz ~toffoli c a b target

let toffoli (c : ctx) (p : ast) : run option =
  match if !fuse_toffoli_enabled then match_toffoli p else None with
  | None -> None
  | Some (a, b, target, before, after, rest) ->
      note_distinct [ a; b; target ];
      incr fused_toffoli_count;
      let rest = match after with Some q -> App (q, rest) | None -> rest in
      Some { before; operation = three_qubit_gate ~toffoli:true c a b target; rest }

let ccz (c : ctx) (p : ast) : run option =
  match if !fuse_ccz_enabled then match_ccz p else None with
  | None -> None
  | Some (a, b, target, rest) ->
      note_distinct [ a; b; target ];
      incr fused_ccz_count;
      Some (followed_by rest (three_qubit_gate ~toffoli:false c a b target))

let hadamard_cx_hadamard (c : ctx) (p : ast) : run option =
  match pattern !fuse_hcxh_enabled 47 match_hcxh p with
  | None -> None
  | Some ((control, target), rest) ->
      if not (check_pauli_factors "fused CZ" [ control; target ]) then incr fused_cx_obligations;
      incr fused_hcxh_count;
      Some (followed_by rest (fun () -> lower_fused c control target))

let cx_pair (c : ctx) (p : ast) : run option =
  match pattern !fuse_cx_pair_enabled 23 match_fused_pair p with
  | None -> None
  | Some ((control, target, other), rest) ->
      if not (check_pauli_factors "fused CX pair" [ control; target; other ]) then incr fused_cx_obligations;
      incr fused_cx_pair_count;
      Some (followed_by rest (fun () -> lower_fused ~more:[ other ] c control target))

(* A qubit read in X, set to zero, and corrected on the outcome.  The outcome is stored in a source register,
   as that of every other measurement: the guard reads that cell, and the store orders it after the read. *)
let read_and_reset (c : ctx) (q : pfactor) (row : Code.oper) (record : csite) () : prog =
  incr reset_read_count;
  let zero = of_factor c q and read = of_factor c { q with kind = X } in
  let at = resource_cursors c in
  let bits = { lo = at.records; hi = fold (Add (at.records, Lit (List.length (Code.support row)))) } in
  set_resource_cursors c { at with records = bits.hi };
  let outcome = SelBits (CRec, bits, c.depth) in
  bind_slot c record outcome;
  store_after record outcome
    (seq_all
       [
         Stmt (MeasLogical (read, bits));
         Stmt (PrepState (PSZero, prep_factor PSZero zero));
         Stmt (Decode (Lit 1, Some (CRec, bits)));
       ])

let reset_read (c : ctx) (p : ast) : run option =
  match pattern !reset_read_enabled 17 match_reset_read p with
  | None -> None
  | Some ((q, record, guard, body), rest) -> (
      let logical_x (code : Code.block) = if code.k = 1 then Code.logical_row code Code.PX 0 else None in
      match Option.bind (reset_read_code c (fun () -> (of_factor c q).lfam)) logical_x with
      | None -> None
      | Some row ->
          if Code.uniform_kind row <> Some Code.PX || row.negative then
            refuse "reset read needs a positive uniform X logical row";
          let rest = if body = Nop then rest else App (Cond (guard, body), rest) in
          Some (followed_by rest (read_and_reset c q row record)))

let cx (c : ctx) (p : ast) : run option =
  Option.map
    (fun (control, target, rest) -> followed_by rest (fun () -> lower_fused c control target))
    (fusable_cx p)

let hadamard (c : ctx) (p : ast) : run option =
  Option.map (fun (q, rest) -> followed_by rest (fun () -> lower_h c q)) (fusable_h p)

(* A window that a transversal rule has lowered already *)
let transversal (window : ctx -> ast -> (prog * ast) option) (c : ctx) (p : ast) : run option =
  Option.map (fun (gates, rest) -> followed_by rest (fun () -> gates)) (window c p)

let rules : (ctx -> ast -> run option) list =
  [
    toffoli;
    ccz;
    hadamard_cx_hadamard;
    reset_read;
    cx_pair;
    cx;
    hadamard;
    transversal transversal_autoccz_window;
    transversal transversal_s_window;
    transversal transversal_port_window;
  ]

let at_head (c : ctx) (p : ast) : run option = List.find_map (fun rule -> rule c p) rules
