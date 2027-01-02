(* R1, a loop of CNOTs from one control as one fan-out. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Fused_two_qubit
open Fused_fanout
open Transversal_rules

(* One parity bit for each trip, from [first] up, that copies the record the trip's guard reads. *)
let copied_records (c : ctx) ~(first : idx) v lo hi (pred : gpred) (read : csite) : prog * Drops.t =
  let scoped = { c with c_binders = (v, of_gexpr lo, of_gexpr hi) :: c.c_binders } in
  let source, drops = of_csite scoped read in
  let bit = fold (Add (first, Sub (Var v, of_gexpr lo))) in
  let at = resource_cursors c in
  set_resource_cursors c { at with records = fold (Add (at.records, of_gexpr (Sub (hi, lo)))) };
  let copy =
    ParityRec
      ("rv_rowbit", Lit 1, fold (of_gpred pred), [ source ], { lo = bit; hi = fold (Add (bit, Lit 1)) })
  in
  (ForRange (v, of_gexpr lo, of_gexpr hi, Stmt copy), drops)

(* `record-fanout`: each trip computes the record that guards its CNOT.  The parities of all trips come first
   and select the targets of one fan-out. *)
let of_records ~(lower : lower) (c : ctx) (n : int) v lo hi body : (prog * Drops.t * int) option =
  match if !record_fanout_enabled && c.code.Code.k = 1 then record_row v body else None with
  | None -> None
  | Some (parity, control, target) ->
      incr fused_cx_obligations;
      incr fused_fanout_count;
      let first = (resource_cursors c).records in
      let parities, drops, n =
        match parity with
        | Ite (pred, Cond (read, _), _) ->
            let copies, drops = copied_records c ~first v lo hi pred read in
            (copies, drops, n)
        | _ -> lower c n (ForRange (v, lo, hi, parity))
      in
      let width = fold (Sub ((resource_cursors c).records, first)) and trips = of_gexpr (Sub (hi, lo)) in
      if fold (Sub (width, trips)) <> Lit 0 || fold (Sub (trips, width)) <> Lit 0 then
        refuse "record-fanout: the row's parities take %s records for %s trips" (pp width) (pp (fold trips));
      let fan = lower_fanout ~select:first c v lo hi (PNonzero (Lit 1)) control target in
      Some (Seq (parities, fan), drops, n)

(* `fuse-fanout`: the trips whose parameter condition holds.  That the targets are distinct, and none the
   control, is required of the source and kept as an obligation. *)
let of_condition (c : ctx) (n : int) v lo hi body : (prog * Drops.t * int) option =
  match body with
  | Ite (pred, body, Nop) when !fuse_fanout_enabled -> (
      match fanout_target v body with
      | None -> None
      | Some (control, target) ->
          incr fused_cx_obligations;
          incr fused_fanout_count;
          let fan =
            match lower_fanout_ghz c v lo hi pred control target with
            | Some ghz -> ghz
            | None -> lower_fanout c v lo hi pred control target
          in
          Some (fan, Drops.zero, n))
  | _ -> None

let lower ~(lower : lower) (c : ctx) (n : int) v lo hi body : (prog * Drops.t * int) option =
  match of_records ~lower c n v lo hi body with Some fan -> Some fan | None -> of_condition c n v lo hi body
