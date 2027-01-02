(* R1, a call.  It stays a call: with the body of the gadget in its place, the size of a program would depend
   on its parameters.  What the gadget writes becomes the caller's, in the caller's names, so that a later
   statement can read it. *)

open Gexpr
open Qec_ast
open Lowering_context
open Record_exports
open Gadget_table

(* The records of the callee.  Its bands count from zero, so they move to [records], the base that the call
   passes; the source index takes the call's arguments only.  The depth becomes the caller's: a loop around
   the call must move the band, and the loops inside the callee have done so already. *)
let record_of_callee (c : ctx) bindings ~(records : idx) (e : cexport) : cexport =
  let actual w = fold (subst_idx bindings w) in
  let e = protect_export_binder bindings records e in
  {
    e with
    esrc = actual e.esrc;
    ebnd = Option.map (fun (v, lo, hi) -> (v, actual lo, actual hi)) e.ebnd;
    eband = { lo = fold (Add (records, actual e.eband.lo)); hi = fold (Add (records, actual e.eband.hi)) };
    edepth = c.depth;
  }

(* The ancillas that the callee prepares are in the same source register as the caller's. *)
let port_of_callee (c : ctx) bindings ~(ancillas : idx) (port : aexport) : aexport =
  let actual w = fold (subst_idx bindings w) in
  match port with
  | PreparedPort (source, patch, _) ->
      PreparedPort (actual source, fold (Add (ancillas, actual patch)), c.depth)
  | UncertainPort (source, why) -> UncertainPort (Option.map actual source, why)

let call_of (c : ctx) (callee : lowered) (name : string) (actuals : idx list) : prog * Drops.t =
  let invocation =
    try
      Call_summary.instantiate ~source_base:c.src_base ~actuals ~data_base:c.wire_off
        ~start:(resource_cursors c) ~data_family:c.q_band.fam ~logical_family:c.lanc_band.fam
        ~self_rank:callee.lself_rank callee.lsummary
    with Call_summary.Refused why -> refuse "call `%s`: %s" name why
  in
  let bindings = Call_summary.bindings invocation in
  let records = c.c_next and ancillas = c.lanc_next in
  c.c_exports <- List.map (record_of_callee c bindings ~records) callee.lcmap @ c.c_exports;
  c.anc_env <- List.map (port_of_callee c bindings ~ancillas) callee.lamap @ c.anc_env;
  set_resource_cursors c (Call_summary.finish invocation);
  (Call (name, Call_summary.arguments invocation), callee.ldrops)

(* The inverse of a gadget is a gadget of its own, under its own name.  A gadget that did not lower gives its
   own reason. *)
let lower (c : ctx) (declared : string list) (lg : lenv) (name : string) (arguments : Gexpr.expr list) :
    prog * Drops.t =
  if c.layout <> None && fold c.wire_off <> Lit 0 then
    refuse "mapped gadget calls require the fixed global wire layout; shifted calls need specialization";
  let actuals = List.map of_gexpr arguments in
  match (lenv_find lg name, failure_of name) with
  | Some callee, _ -> call_of c callee name actuals
  | None, _ when not (List.mem name declared) -> refuse "%s" (undeclared_gadget name)
  | None, Some why -> refuse "%s" (refused_callee name why)
  | None, None -> refuse "%s" (cyclic_gadget name)
