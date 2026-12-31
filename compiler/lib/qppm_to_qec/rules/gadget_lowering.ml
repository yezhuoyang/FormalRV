(* R1, every gadget lowered once, its exports compacted, until the table is stable. *)

open Gexpr
open Qppm_ast
open Qec_shift
open Lowering_context
open Operand_lowering
open Gadget_table
open Statement_lowering

(* Gadget definitions are emitted once; calls remain in the target. Dependencies
   are settled by the bounded table pass below. Recursive_contract checks every
   self edge and supplies the stationary resource recurrence before layout. *)

let recursive_check f =
  match f () with result -> result | exception Recursive_contract.Refused reason -> refuse "%s" reason

let self_call_count g = recursive_check (fun () -> Recursive_contract.child_count g)

(* Export lists are newest first. Repeated leaf calls reuse literal scratch
   names, so carrying every overwritten binding makes nested call summaries
   grow like the expanded circuit. Keep only bindings that a later reader can
   still reach. Only a definite, unconditional literal writer shadows; loop,
   symbolic, opaque and unsupported entries remain conservative barriers. *)
(* With `rank-copies` the latest literal writer shadows older writers of its slot even when it is
   runtime-guarded.  A read takes the first export, newest first, that selects or may alias it
   ([of_csite], [match_export]), and that depends only on the export's register, source, binder,
   opacity and escape; two literal unbound exports of one slot agree on all five, so the newer one
   answers every read the older one could (as a definition, or as a guarded barrier that asks for
   the source register), and loop lifting ([lift_exports]) and calls treat the two alike.  Only
   needed for the copies, whose summaries otherwise double per level (each node calls the level
   below twice); off, the summaries are R1's, byte for byte. *)
let shadowing_writer (maybe_written : bool) : bool =
  (not maybe_written) || !(Optional_passes.rank_copies.cell)

let compact_record_exports (exports : cexport list) : cexport list =
  let covered = Hashtbl.create 16 in
  List.filter
    (fun e ->
      match e.esrc with
      | Lit n when e.ebnd = None && (not e.eopaque) && e.eunsupported_escape = None ->
          let key = (e.esrc_reg, n) in
          if Hashtbl.mem covered key then false
          else (
            if shadowing_writer e.emaybe_written then Hashtbl.replace covered key ();
            true)
      | _ -> true)
    exports

let compact_port_exports (exports : aexport list) : aexport list =
  let covered = Hashtbl.create 16 in
  List.filter
    (function
      | PreparedPort (Lit n, _, _) ->
          if Hashtbl.mem covered n then false
          else (
            Hashtbl.add covered n ();
            true)
      | UncertainPort (Some (Lit n), _) -> not (Hashtbl.mem covered n)
      | _ -> true)
    exports

(* Frame tails (`--opt surgery-windows`, Surgery_windows_pass): widths appended to a gadget's frame after its
   body, by gadget name, so that callers lay the gadget out with room for what a QEC -> QEC pass places there.
   Empty unless that pass asks; the body's own placement never changes. [tail_start] records, per lowered
   gadget, the cursors where its tail begins (its frame without the tail). *)
let tail_reserve : (string, Recursive_contract.resources) Hashtbl.t = Hashtbl.create 8
let tail_start : (string, Recursive_contract.resources) Hashtbl.t = Hashtbl.create 8

let lower_pass ?plans (c : ctx) (declared : string list) (gs : Qppm_ast.gadget list) (acc : lenv) : lenv =
  List.fold_left
    (fun a (g : Qppm_ast.gadget) ->
      if lenv_find a g.gname <> None then a
      else
        try
          let signature =
            match List.assoc_opt g.gname c.call_signatures with
            | Some signature -> signature
            | None -> (
                try
                  Call_summary.signature ~parameters:g.gparams ~data_family:c.q_band.fam
                    ~logical_family:c.lanc_band.fam
                with Call_summary.Refused why -> refuse "gadget `%s`: %s" g.gname why)
          in
          (* Gadget resources start at zero; its data base is a caller-supplied formal. *)
          let gc =
            {
              c with
              syn_next = Lit 0;
              anc_next = Lit 0;
              lanc_next = Lit 0;
              c_next = Lit 0;
              src_next = Lit 0;
              src_base = Var src_base_formal;
              blk_next = 0;
              c_slots = [];
              wire_off = (match c.layout with None -> Var data_base_formal | Some _ -> Lit 0);
            }
          in
          (* Probe local consumption with zero-width self calls, then lay out the
           body against the solved full callee width W(d). Call substitution
           supplies d-1 exactly once. A zero-width final layout would overlap
           parent and child allocations. *)
          let recursion = recursive_check (fun () -> Recursive_contract.analyze g) in
          let effects = Qppm_effects.lookup gc.effects g.gname in
          (* A failed probe is a failed pass, never permission to use zero-width
           recursive frames. A later fixpoint pass may supply a missing callee. *)
          let a, recursion_report =
            match recursion with
            | None -> (a, None)
            | Some plan ->
                let stub =
                  recursive_stub plan ~data_family:gc.q_band.fam ~ancilla_family:gc.lanc_band.fam effects
                in
                let zero : Recursive_contract.resources =
                  { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0; source = Lit 0 }
                in
                let a0 = a @ [ stub zero ] in
                let probe =
                  {
                    gc with
                    syn_next = Lit 0;
                    anc_next = Lit 0;
                    lanc_next = Lit 0;
                    c_next = Lit 0;
                    src_next = Lit 0;
                    blk_next = 0;
                    c_slots = [];
                    c_exports = [];
                  }
                in
                let saved = !unprepared_total in
                Fun.protect
                  ~finally:(fun () -> unprepared_total := saved)
                  (fun () -> ignore (with_frame (fun () -> lower_in probe declared a0 0 g.gbody)));
                let report =
                  recursive_check (fun () ->
                      Recursive_contract.solve_report plan
                        {
                          syndrome = probe.syn_next;
                          physical = probe.anc_next;
                          logical = probe.lanc_next;
                          records = probe.c_next;
                          source = probe.src_next;
                        })
                in
                (* Keep the solved report on the real self-call interface as well.
                 An emitted recursive definition need not have an external caller;
                 its finite plan must carry its own resource evidence. The zero-width
                 probe still has no report and is never captured. *)
                let final_stub = { (stub report.solved) with lrecursion = Some report } in
                (a @ [ final_stub ], Some report)
          in
          let capture = Option.map (fun emit -> emit (Some g.gname)) plans in
          let p, dr, _ = with_frame (fun () -> lower_in ?capture gc declared a 0 g.gbody) in
          (match recursion with
          | Some contract when not (Recursive_contract.emitted_guarded contract p) ->
              refuse "gadget `%s`: emitted recursive call lost positive-rank protection" g.gname
          | _ -> ());
          Hashtbl.remove failed g.gname;
          Hashtbl.replace tail_start g.gname (resource_cursors gc);
          (match Hashtbl.find_opt tail_reserve g.gname with
          | Some r -> set_resource_cursors gc (Resource_frame.advance ~start:(resource_cursors gc) r)
          | None -> ());
          (* Store the emitted body with its actual final cursors. Resource frames are
           added on callee entry, rather than baked into each local instruction. *)
          (* drop the stub before recording the real entry *)
          let a = List.filter (fun (l : lowered) -> l.lname <> g.gname) a in
          (* Final cursors already include the child reservations. *)
          a
          @ [
              {
                lname = g.gname;
                lsummary =
                  (let r = resource_cursors gc in
                   Call_summary.create (Call_summary.with_source signature (fold r.source <> Lit 0)) r);
                lbody = Qec_pairs.split_qec_pairs p;
                ldrops = dr;
                lcmap = compact_record_exports gc.c_exports;
                lamap = compact_port_exports gc.anc_env;
                lself_rank = None;
                lrecursion = recursion_report;
              };
            ]
          (* A reason recorded here may be transient — the gadget may only be
           waiting on a callee that a later pass lowers.  It is overwritten each
           pass and removed on success, so what survives the fixpoint is the
           reason that actually stopped it. *)
        with
        | Refuse1 e ->
            note_failure g.gname e;
            a
        | Gexpr.Refused e ->
            note_failure g.gname e;
            a)
    acc gs

(** Iterate to a fixpoint, bounded by the gadget count. An acyclic call graph of m gadgets is fully lowered
    after at most m passes; anything still missing is a cycle. *)
let rec lower_to_fix ?plans (c : ctx) (declared : string list) (gs : Qppm_ast.gadget list) (fuel : int)
    (acc : lenv) : lenv =
  if fuel = 0 then acc
  else
    let acc' = lower_pass ?plans c declared gs acc in
    if List.length acc' = List.length acc then acc' else lower_to_fix ?plans c declared gs (fuel - 1) acc'

(** The gadget table, or the first gadget that cannot be lowered — with its real error. A gadget skipped by
    `lower_pass` may only have been waiting on a callee; the real reason is recovered by re-lowering it here.
*)
let lower_env_of (c : ctx) (gs : Qppm_ast.gadget list) : lenv =
  (try ignore (Qppm_admission.check_names { Qppm_ast.empty_file with gadgets = gs })
   with Qppm_admission.Refused why -> refuse "%s" why);
  let declared = List.map (fun (g : Qppm_ast.gadget) -> g.gname) gs in
  let lg = lower_to_fix c declared gs (List.length gs + 4) [] in
  match List.find_opt (fun (g : Qppm_ast.gadget) -> lenv_find lg g.gname = None) gs with
  | None -> lg
  | Some g -> (
      match with_frame (fun () -> lower_in c declared lg 0 g.gbody) with
      | _ -> refuse "gadget `%s` lowers in isolation but was not reached by the fixpoint" g.gname
      | exception Refuse1 e -> refuse "gadget `%s`: %s" g.gname e
      | exception Gexpr.Refused e -> refuse "gadget `%s`: %s" g.gname e)
