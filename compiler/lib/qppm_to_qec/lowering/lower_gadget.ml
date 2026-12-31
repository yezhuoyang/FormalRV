(* The pass chain on one gadget: its selection, its callees, and its lowered body. *)

open Gexpr
open Qec_ast
open Qec_shift
module V = Lower_ir

let refuse = Lowering_context.refuse

(* S3 + S4: every unit to VQEC *)

(* Under a layout, a gadget placed in one family (Data_footprint) reads its data wires from
   its data base like a gadget without a layout; every other gadget keeps the absolute global
   wires it always had. *)
let selection_env ?(placements = fun _ -> Data_footprint.Global) ?(placement = Data_footprint.Global)
    (c : Lowering_context.ctx) ~(gadget : bool) : Lower_select.env =
  {
    code = c.code;
    data = c.q_band;
    layout = c.layout;
    binders = [];
    wire_off =
      (if gadget then
         match (c.layout, placement) with
         | None, _ | Some _, Data_footprint.Placed _ -> Var data_base_formal
         | Some _, _ -> Lit 0
       else Lit 0
         (* L4's data base (`Mode.base`): `lit 0`, a syntactic zero, except `rv_database` when placed *));
    zero_off =
      (match (c.layout, placement) with Some _, Data_footprint.Placed _ when gadget -> false | _ -> true);
    placement;
    placements;
    resolution_cache = Lower_select.Resolutions.create 32;
  }

let select_gadget ?(placements = fun _ -> Data_footprint.Global) (c : Lowering_context.ctx)
    (g : Qppm_ast.gadget) : V.gadget =
  (* A synthesis item's copy for family F (Clone_by_family.synth_items) is addressed family-locally:
     no data base, and wire w is F's block w / k, logical w mod k (F's map with its start at 0). *)
  let env =
    match List.assoc_opt g.gname !Clone_by_family.family_local with
    | Some fam when c.layout <> None ->
        {
          (selection_env ~placements
             ~placement:(Data_footprint.Placed { fam with Code_layout.lo = Lit 0 })
             c ~gadget:false)
          with
          Lower_select.zero_off = true;
        }
    | _ -> selection_env ~placements ~placement:(placements g.gname) c ~gadget:true
  in
  {
    name = g.gname;
    source = g;
    body =
      Compile_profile.stage ("qec select " ^ g.gname) (fun () ->
          Code_layout.with_facts (Code_layout.facts_of_unit (Some g.gname)) (fun () ->
              Lower_select.select env (Lower_desugar.desugar g.gbody)));
  }

(* The lowered gadgets *)

type lowered = {
  name : string;
  summary : Call_summary.t;
  body : prog;
  drops : drops;
  exports : Lower_ssa.export list;
  ports : Lower_ssa.port_export list;
  recursion : Recursive_contract.report option;
  band_of : Lower_ssa.def -> band * int;
  patch_of : Lower_ssa.pdef -> idx * int;
      (** A lowered gadget: its printed body and both halves of its summary, what resolution needs (the
          outcomes and ports it exports, as definitions) and what allocation needs (its widths, and the bands
          and blocks its definitions received in its own frame). *)
}

type lenv = lowered list

let find (a : lenv) (name : string) : lowered option =
  List.find_opt (fun (l : lowered) -> String.equal l.name name) a

let resolve_callee (l : lowered) : Lower_resolve.callee =
  { parameters = Call_summary.parameters l.summary; exports = l.exports; ports = l.ports }

let alloc_callee (l : lowered) : Alloc_state.callee =
  { summary = l.summary; self_rank = None; drops = l.drops; band_of = l.band_of; patch_of = l.patch_of }

(** A self-recursive gadget's allocation interface while its own body is laid out (R1 [recursive_stub]): the
    recurrence's widths, called at positive rank only. Its exports are opaque, so no definition of it is ever
    interpreted. *)
let recursion_stub (c : Lowering_context.ctx) (plan : Recursive_contract.t) (widths : Resource_frame.t) :
    Alloc_state.callee =
  let none _ = failwith "a recursive stub defines nothing" in
  {
    summary =
      Call_summary.create
        (Call_summary.signature ~parameters:(Recursive_contract.formals plan) ~data_family:c.q_band.fam
           ~logical_family:c.lanc_band.fam)
        widths;
    self_rank = Some (Recursive_contract.rank plan);
    drops = drops_zero;
    band_of = none;
    patch_of = none;
  }

let resolve_unit (c : Lowering_context.ctx) ~find ~declared (body : V.prog) =
  Lower_resolve.unit ~kept:!Record_exports.store_regs ~effects:c.effects ~find ~declared body

let alloc_start (c : Lowering_context.ctx) ~find : Alloc_state.state =
  Lower_alloc.start ~code:c.code ~layout:c.layout ~data_family:c.q_band.fam ~logical_family:c.lanc_band.fam
    ~find

(* S6 + S7 per gadget *)

(** Lower one gadget against the gadgets already lowered: resolve it once, then allocate it. A self-recursive
    gadget is first allocated against a zero-width stub of itself; `Recursive_contract` solves its widths from
    that probe; the final allocation uses the solved stub. *)
let lower_gadget (c : Lowering_context.ctx) (declared : string list) (a : lenv) (g : V.gadget) : lenv =
  let src = g.source in
  try
    let signature =
      match List.assoc_opt src.gname c.call_signatures with
      | Some signature -> signature
      | None -> (
          try
            Call_summary.signature ~parameters:src.gparams ~data_family:c.q_band.fam
              ~logical_family:c.lanc_band.fam
          with Call_summary.Refused why -> refuse "gadget `%s`: %s" src.gname why)
    in
    let recursion = Gadget_lowering.recursive_check (fun () -> Recursive_contract.analyze src) in
    let effects = Qppm_effects.lookup c.effects src.gname in
    let self_resolve = Option.map (fun plan -> Lower_resolve.recursive_callee plan effects) recursion in
    let find6 name =
      match self_resolve with
      | Some callee when String.equal name src.gname -> Some callee
      | _ -> Option.map resolve_callee (find a name)
    in
    let r, resolved =
      Compile_profile.stage ("qec resolve " ^ src.gname) (fun () ->
          resolve_unit c ~find:find6 ~declared g.body)
    in
    let find7 stub name =
      match stub with
      | Some stub when String.equal name src.gname -> Some stub
      | _ -> Option.map alloc_callee (find a name)
    in
    let stub, report =
      match recursion with
      | None -> (None, None)
      | Some plan ->
          let zero : Recursive_contract.resources =
            { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0; source = Lit 0 }
          in
          let probe = alloc_start c ~find:(find7 (Some (recursion_stub c plan zero))) in
          ignore
            (Compile_profile.stage ("qec recursive probe " ^ src.gname) (fun () ->
                 Lower_alloc.lower probe 0 r));
          let report =
            Gadget_lowering.recursive_check (fun () ->
                Recursive_contract.solve_report plan (Alloc_state.cursors probe))
          in
          (Some (recursion_stub c plan report.solved), Some report)
    in
    let st = alloc_start c ~find:(find7 stub) in
    let p, dr, _ = Compile_profile.stage ("qec allocate " ^ src.gname) (fun () -> Lower_alloc.lower st 0 r) in
    (match recursion with
    | Some contract when not (Recursive_contract.emitted_guarded contract p) ->
        refuse "gadget `%s`: emitted recursive call lost positive-rank protection" src.gname
    | _ -> ());
    Hashtbl.remove Gadget_table.failed src.gname;
    (* a frame tail a QEC -> QEC pass asked for (Gadget_lowering.tail_reserve, surgery and merge windows): where the gadget's
       own frame ends, then its frame widened by the tail; empty unless such a pass asks *)
    let finish = Alloc_state.cursors st in
    Hashtbl.replace Gadget_lowering.tail_start src.gname finish;
    let finish =
      match Hashtbl.find_opt Gadget_lowering.tail_reserve src.gname with
      | Some t -> Resource_frame.advance ~start:finish t
      | None -> finish
    in
    let a = List.filter (fun (l : lowered) -> l.name <> src.gname) a in
    a
    @ [
        {
          name = src.gname;
          summary = Call_summary.create signature finish;
          body = p;
          drops = dr;
          exports = Lower_resolve.compact_exports resolved.exports;
          ports = Lower_resolve.compact_ports resolved.ports;
          recursion = report;
          band_of = Alloc_state.band_of st.tables;
          patch_of = Alloc_state.patch_of st.tables;
        };
      ]
  with
  | Lowering_context.Refuse1 e ->
      Gadget_table.note_failure src.gname e;
      a
  | Gexpr.Refused e ->
      Gadget_table.note_failure src.gname e;
      a

(* S5: the stratified dependency order *)

(** Lower every gadget exactly once, in dependency order.

    A gadget is ready when every live callee other than itself is already lowered. Sweeps go in declaration
    order, and a sweep may use gadgets lowered earlier in the same sweep; a gadget that is never ready (its
    callee failed, or a cycle) is left out. This is the order `Gadget_lowering.lower_to_fix` reaches by
    retrying every unlowered gadget each sweep: a retry succeeds exactly when its live callees are present,
    and otherwise fails the same way every time. Here nothing is attempted before it can succeed. *)
let order (c : Lowering_context.ctx) (declared : string list) (gs : V.gadget list) : lenv =
  let ready (a : lenv) (g : V.gadget) =
    List.for_all (fun callee -> callee = g.name || find a callee <> None) (V.live_callees g.body)
  in
  let sweep a =
    List.fold_left
      (fun a (g : V.gadget) ->
        if find a g.name <> None || not (ready a g) then a else lower_gadget c declared a g)
      a gs
  in
  let rec fix a =
    let a' = sweep a in
    if List.length a' = List.length a then a' else fix a'
  in
  fix []

(** Resolve and allocate a body against the lowered gadgets, from zero cursors. *)
let lower_body (c : Lowering_context.ctx) (declared : string list) (lg : lenv) (body : V.prog) =
  let r, _ = resolve_unit c ~find:(fun name -> Option.map resolve_callee (find lg name)) ~declared body in
  let st = alloc_start c ~find:(fun name -> Option.map alloc_callee (find lg name)) in
  let p, d, _ = Lower_alloc.lower st 0 r in
  (p, d, Alloc_state.cursors st)
