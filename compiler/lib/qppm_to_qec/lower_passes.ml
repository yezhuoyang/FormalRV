(* The `.qppm → .qec` pass chain.  docs/design/QPPM_TO_QEC_PASSES.md §2 and §8.

     S1 admit      Qppm_admission.prepare / select            (existing)
     S3 desugar    Lower_desugar
     S4 select     Lower_select                                QPPM core → VQEC
     S5 order      [order] below                               from VQEC live call edges
     S6 resolve    Lower_resolve                               VQEC → VQECᴿ   (def-use)
     S7 allocate   Lower_alloc                                 VQECᴿ → QEC    (storage)
     S8 assemble   [assemble] below                            declarations, headers, gates

   S5 runs after S4 because a call in the dead arm of a literal `if` is never lowered and
   must not delay its caller; VQEC marks those arms.  Each gadget is resolved once and then
   allocated; a self-recursive gadget is allocated twice, first against a zero-width stub of
   itself to measure one level, then against its solved recurrence.

   This is the production path: `Qec_lowering` compiles every program
   this chain covers with it, and falls back to `Rules1.compile` only for an optional pass the
   chain does not implement.  A multi-code layout runs here too, its gadgets
   placed by `Data_footprint`.
   On every covered input the chain produces the same file as R1 (tools/r1_corpus_oracle.ml
   --chain). *)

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

(** A lowered gadget: its printed body and both halves of its summary, what resolution needs (the outcomes and
    ports it exports, as definitions) and what allocation needs (its widths, and the bands and blocks its
    definitions received in its own frame). *)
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
}

type lenv = lowered list

let find (a : lenv) (name : string) : lowered option =
  List.find_opt (fun (l : lowered) -> String.equal l.name name) a

let resolve_callee (l : lowered) : Lower_resolve.callee =
  { parameters = Call_summary.parameters l.summary; exports = l.exports; ports = l.ports }

let alloc_callee (l : lowered) : Lower_alloc.callee =
  { summary = l.summary; self_rank = None; drops = l.drops; band_of = l.band_of; patch_of = l.patch_of }

(** A self-recursive gadget's allocation interface while its own body is laid out (R1 [recursive_stub]): the
    recurrence's widths, called at positive rank only. Its exports are opaque, so no definition of it is ever
    interpreted. *)
let recursion_stub (c : Lowering_context.ctx) (plan : Recursive_contract.t) (widths : Resource_frame.t) :
    Lower_alloc.callee =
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

let alloc_start (c : Lowering_context.ctx) ~find : Lower_alloc.state =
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
                Recursive_contract.solve_report plan (Lower_alloc.cursors probe))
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
    let finish = Lower_alloc.cursors st in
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
          band_of = Lower_alloc.band_of st.tables;
          patch_of = Lower_alloc.patch_of st.tables;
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
  (p, d, Lower_alloc.cursors st)

(* S8: assembly *)

(* Only the immutable prelude result is retained across source-register retries.
   The site-fact hook still refers to Site_facts' current table: this value is local to
   one public compile: its ordinary retry path performs no intervening layout or
   site-fact computation.  It is not a cross-compilation cache.  Resolution, allocation and optional VQEC passes are
   deliberately absent: they observe retained records or maintain attempt counters. *)
type prepared_selection = {
  code : Code.block;
  fam : string;
  layout : Code_layout.t option;
  analysis : Qppm_admission.analyzed;
  call_signatures : (string * Call_summary.signature) list;
  vgadgets : V.gadget list;
  vbody : V.prog option;
  obligations : string list;
  carried : (string option * Requires.clause) list;
  unreadable : string list;
  site_facts : string -> (idx * idx) list;
}

let reset_attempt_state () =
  Operand_lowering.unprepared_total := 0;
  Hashtbl.reset Gadget_table.failed;
  Hashtbl.reset Gadget_table.pitched;
  Gadget_table.bound_obligations := [];
  Hashtbl.reset Record_exports.unresolved_slots

(* Restore the post-selection baseline only when starting a retry.  Do not restore
   it on return or exception: consumers observe the final attempt's obligations.
   Monotone fresh names, source-retention demand and surgery tails are not reset. *)
let restore_selection (p : prepared_selection) =
  reset_attempt_state ();
  Code_layout.obligations := p.obligations;
  Code_layout.carried := p.carried;
  Code_layout.unreadable := p.unreadable;
  Code_layout.site_facts := p.site_facts

let prepare_analyzed ?(fam = "LogicData") ?layout (code : Code.block) (analysis : Qppm_admission.analyzed) :
    prepared_selection =
  let selected =
    try Qppm_admission.select code analysis with Qppm_admission.Refused why -> refuse "%s" why
  in
  let code = Qppm_admission.selected_code selected in
  let analysis = Qppm_admission.selected_source selected in
  let f = Qppm_admission.source analysis in
  (* facts of each gadget's formals at its call sites, over the admitted source's names *)
  Option.iter (fun fs -> Compile_profile.stage "layout site facts" (fun () -> Site_facts.compute fs f)) layout;
  Code_layout.reset_obligations ();
  (* A family-local synthesis item copy (Clone_by_family.synth_items) of family F: each wire formal
     w is a wire of F, w + 1 <= k * (F's block count), so its block w / k is one of F's.  It is the copy's
     precondition (its callers, the staged compiler's word walks, pass the flat wire of an axis
     factor of F), carried as a `requires` conjunct of the copy and in force as a fact of its formals
     for its block checks (stated on the wire, not on w / k: `Nat_inequality` bounds a quotient by
     its numerator; in the site-fact form `a <= b`, so `--requires` does not print it twice). *)
  (match layout with
  | Some _ when !Clone_by_family.family_local <> [] -> (
      let own =
        List.filter_map
          (fun (g : Qppm_ast.gadget) ->
            match List.assoc_opt g.gname !Clone_by_family.family_local with
            | Some fam ->
                let k = fam.Code_layout.per in
                Some
                  ( g.gname,
                    List.map
                      (fun w ->
                        {
                          Requires.qvars = [];
                          premise = [];
                          disj =
                            [
                              {
                                Requires.rel = Requires.Le;
                                lhs = Gexpr.Add (Gexpr.Var w, Gexpr.Lit 1);
                                rhs = Gexpr.fold (Gexpr.Mul (Gexpr.Lit k, Code_layout.blocks fam));
                              };
                            ];
                        })
                      g.gparams )
            | None -> None)
          f.gadgets
      in
      List.iter (fun (g, cs) -> List.iter (Code_layout.carry (Some g)) cs) own;
      let site = !Code_layout.site_facts in
      Code_layout.site_facts :=
        fun g ->
          match List.assoc_opt g own with
          | Some cs -> Code_layout.facts_of_requires cs @ site g
          | None -> site g)
  | _ -> ());
  Option.iter
    (fun fs ->
      (try
         Code_layout.validate fs;
         Code_layout.validate_width ~params:f.Qppm_ast.params fs f.prog_qubits
       with Code_layout.Invalid s -> refuse "%s" s);
      List.iter
        (fun (family : Code_layout.family) ->
          if family.code.name = code.name && family.code <> code then
            refuse "layout: code %s conflicts with the selected ancilla code" code.name)
        fs)
    layout;
  let fam = match layout with Some (_ :: _ as fs) -> Code_layout.data_family fs | _ -> fam in
  if String.equal fam "LogicalAncilla" then
    refuse
      "data family `LogicalAncilla` aliases the reserved magic-state family; choose a distinct data family";
  let call_signatures =
    try
      ignore (Call_summary.signature ~parameters:[] ~data_family:fam ~logical_family:"LogicalAncilla");
      List.map
        (fun (g : Qppm_ast.gadget) ->
          ( g.gname,
            Call_summary.signature ~parameters:g.gparams ~data_family:fam ~logical_family:"LogicalAncilla" ))
        f.gadgets
    with Call_summary.Refused why -> refuse "%s" why
  in
  let wf = Code.check_wf code in
  if not wf.Code.wf_ok then
    refuse "declared stabilizer code is not well formed: %s" (String.concat "; " wf.Code.wf_notes);
  reset_attempt_state ();
  let c =
    {
      (Lowering_context.ctx_of_code ~fam code) with
      layout;
      effects = Qppm_admission.effects analysis;
      call_signatures;
    }
  in
  (* S3 + S4.  Under a layout, Data_footprint first places every gadget. *)
  let placements =
    match layout with
    | None -> fun _ -> Data_footprint.Global
    | Some fs ->
        Compile_profile.stage "layout final placement" (fun () ->
            Data_footprint.assign fs f.gadgets f.prog_body)
  in
  (* A gadget placed in a FAMILY states where its data base is: every wire of its footprint, at its data
     base, lies in the family, so `family.lo <= rv_database + (the footprint's lowest wire)`.  Carried
     as a `requires` conjunct of the gadget, it lets a reader of the `.qec` (the staged compiler's
     commute check) tell two blocks of the gadget apart without the natural subtraction clamping them
     to one.  Only for a family that starts at a literal wire above 0 (a specialized program); a
     symbolic start keeps the layout obligations the `.qec` already carries. *)
  Compile_profile.stage "layout carry lower bounds" (fun () ->
      match layout with
      | Some _ ->
          let tb = Data_footprint.table f.gadgets in
          List.iter
            (fun (g : Qppm_ast.gadget) ->
              (* Establish that a clause can be emitted before expanding the footprint. *)
              match placements g.gname with
              | Data_footprint.Placed fam
                when match Gexpr.fold fam.Code_layout.lo with Gexpr.Lit n -> n > 0 | _ -> false -> (
                  match Data_footprint.footprint tb g.gname with
                  | Data_footprint.Known ts ->
                      List.iter
                        (fun (t : Code_layout.term) ->
                          Code_layout.carry (Some g.gname)
                            {
                              Requires.qvars = [];
                              premise = [];
                              disj =
                                [
                                  {
                                    Requires.rel = Requires.Le;
                                    lhs = fam.Code_layout.lo;
                                    rhs =
                                      Gexpr.fold
                                        (Gexpr.Add (Gexpr.Var Qec_shift.data_base_formal, t.Code_layout.tlo));
                                  };
                                ];
                            })
                        ts
                  | Data_footprint.Unknown _ -> ())
              | _ -> ())
            f.gadgets
      | None -> ());
  (* `family-extents`: the upper end too.  A footprint term bounds a wire by [tlo, thi], `thi` naming
     the largest trip t of each loop it was bounded over (t + 1 = h, Code_layout.term).  At every
     call, the instantiated footprint is inside the family (Data_footprint.assign: proved at each
     site of a context that keeps the global layout, and contained in the caller's own footprint at
     a site of a placed caller), so `rv_database + thi + 1 <= family.hi` at the largest trips.  `thi`
     is read only where it cannot decrease in a trip (`rises`), so the same holds at every trip:
       ∀ t_1 < h_1 . ... . rv_database + thi + 1 <= family.hi
     and an empty loop has no trip to bound.  A reader of the `.qec` instantiates it at a loop of
     its own (the staged compiler's round-block check, Round_blocks.round_blocks).  Only for a
     family that ends at a literal wire, as the lower end; a term that is not read this way carries
     nothing. *)
  Compile_profile.stage "layout carry upper bounds" (fun () ->
      match layout with
      | Some _ when !(Optional_passes.family_extents.cell) ->
          let tb = Data_footprint.table f.gadgets in
          (* [e] does not decrease when the variable [t] grows: [t] stands only under sums, products,
          as the minuend of a subtraction, the numerator of a quotient by a literal, the exponent
          of a power of a literal base of at least 1, or the base of a power by a literal *)
          let rec rises t (e : Gexpr.idx) =
            match e with
            | Gexpr.Var _ | Gexpr.Lit _ -> true
            | Gexpr.Add (a, b) | Gexpr.Mul (a, b) -> rises t a && rises t b
            | Gexpr.Sub (a, b) -> rises t a && not (Gexpr.mentions t b)
            | Gexpr.Div (a, Gexpr.Lit d) when d > 0 -> rises t a
            | Gexpr.Pow (Gexpr.Lit b, x) when b >= 1 -> rises t x
            | Gexpr.Pow (a, Gexpr.Lit _) -> rises t a
            | e -> not (Gexpr.mentions t e)
          in
          List.iter
            (fun (g : Qppm_ast.gadget) ->
              match placements g.gname with
              | Data_footprint.Placed fam
                when match Gexpr.fold fam.Code_layout.hi with Gexpr.Lit _ -> true | _ -> false -> (
                  match Data_footprint.footprint tb g.gname with
                  | Data_footprint.Known ts ->
                      let taken = g.gparams @ f.Qppm_ast.params @ [ Qec_shift.data_base_formal ] in
                      List.iter
                        (fun (t : Code_layout.term) ->
                          (* the trips outermost first, each under a name of the clause's own *)
                          let eqs = List.rev t.Code_layout.eqs in
                          let used = ref taken in
                          let name i =
                            let rec pick j =
                              let n = if j = 0 then Printf.sprintf "t%d" i else Printf.sprintf "t%d_%d" i j in
                              if List.mem n !used then pick (j + 1)
                              else (
                                used := n :: !used;
                                n)
                            in
                            pick 0
                          in
                          let env = List.mapi (fun i (v, _) -> (v, Gexpr.Var (name (i + 1)))) eqs in
                          let s e = Gexpr.fold (Gexpr.subst_idx env e) in
                          let thi = s t.Code_layout.thi in
                          let qvars =
                            List.map
                              (fun (v, h) -> ((match List.assoc v env with Gexpr.Var n -> n | _ -> v), s h))
                              eqs
                          in
                          (* no bound variable of the footprint (`rv_fp...`) is left unnamed *)
                          let closed e =
                            let text = Gexpr.pp e and mark = "rv_fp" in
                            let n = String.length text and m = String.length mark in
                            let rec at i = i + m > n || (String.sub text i m <> mark && at (i + 1)) in
                            at 0
                          in
                          (* `2^e - 1` in a sum that ends `+ 1`: a power of a literal base of at least 1 is at
                  least 1, so the subtraction is exact and the two units cancel.  (A bound over
                  `v < 2^e` reads `2^e - 1`; left as a truncated subtraction, a reader of the
                  conjunct could not use it as a bound on `2^e`.) *)
                          let rec summands (e : Gexpr.idx) =
                            match e with Gexpr.Add (a, b) -> summands a @ summands b | e -> [ e ]
                          in
                          let exact_end thi =
                            let parts = summands thi in
                            let is_pow_pred = function
                              | Gexpr.Sub (Gexpr.Pow (Gexpr.Lit b, _), Gexpr.Lit 1) -> b >= 1
                              | _ -> false
                            in
                            match List.partition is_pow_pred parts with
                            | Gexpr.Sub (pw, _) :: more, rest ->
                                (* one unit cancels: the first such summand becomes its power, the `+ 1` goes *)
                                Some
                                  (Gexpr.fold
                                     (List.fold_left
                                        (fun acc x -> Gexpr.Add (acc, x))
                                        (Gexpr.Var Qec_shift.data_base_formal)
                                        ((pw :: more) @ rest)))
                            | _ -> None
                          in
                          if
                            List.for_all (fun (v, _) -> rises v thi) qvars
                            && closed thi
                            && List.for_all (fun (_, h) -> closed h) qvars
                          then
                            Code_layout.carry (Some g.gname)
                              {
                                Requires.qvars;
                                premise = [];
                                disj =
                                  [
                                    {
                                      Requires.rel = Requires.Le;
                                      lhs =
                                        (match exact_end thi with
                                        | Some e -> e
                                        | None ->
                                            Gexpr.fold
                                              (Gexpr.Add
                                                 ( Gexpr.Add (Gexpr.Var Qec_shift.data_base_formal, thi),
                                                   Gexpr.Lit 1 )));
                                      rhs = fam.Code_layout.hi;
                                    };
                                  ];
                              })
                        ts
                  | Data_footprint.Unknown _ -> ())
              | _ -> ())
            f.gadgets
      | _ -> ());
  let vgadgets =
    Compile_profile.stage "qec select gadgets" (fun () -> List.map (select_gadget ~placements c) f.gadgets)
  in
  let vbody =
    Option.map
      (fun b ->
        Compile_profile.stage "qec select program" (fun () ->
            Code_layout.with_facts (Code_layout.facts_of_unit None) (fun () ->
                Lower_select.select (selection_env ~placements c ~gadget:false) (Lower_desugar.desugar b))))
      f.prog_body
  in
  {
    code;
    fam;
    layout;
    analysis;
    call_signatures;
    vgadgets;
    vbody;
    obligations = !Code_layout.obligations;
    carried = !Code_layout.carried;
    unreadable = !Code_layout.unreadable;
    site_facts = !Code_layout.site_facts;
  }

(* The gadgets a call chain from the program body [pb] reaches. *)
let reached_gadgets (f : Qppm_ast.qppm_file) (pb : Qppm_ast.ast) : (string, unit) Hashtbl.t =
  let reached = Hashtbl.create 16 in
  let rec calls p =
    match p with
    | Qppm_ast.App (a, b) | Qppm_ast.Ite (_, a, b) ->
        calls a;
        calls b
    | Qppm_ast.ForRange (_, _, _, b)
    | Qppm_ast.ForRangeH (_, _, _, b)
    | Qppm_ast.ForRangeDown (_, _, b)
    | Qppm_ast.Cond (_, b)
    | Qppm_ast.CondNot (_, b)
    | Qppm_ast.Embed (_, b) ->
        calls b
    | Qppm_ast.Call (g, _, _) -> visit g
    | _ -> ()
  and visit g =
    if not (Hashtbl.mem reached g) then begin
      Hashtbl.replace reached g ();
      match List.find_opt (fun (h : Qppm_ast.gadget) -> h.gname = g) f.gadgets with
      | Some h -> calls h.gbody
      | None -> ()
    end
  in
  calls pb;
  reached

let rec compile_prepared (p : prepared_selection) : Rules1.result =
  let code = p.code and fam = p.fam and layout = p.layout in
  let f = Qppm_admission.source p.analysis in
  (* The selection context is never retained: each allocation attempt starts with
     fresh mutable context fields and discovers records through the existing resolver. *)
  let c =
    {
      (Lowering_context.ctx_of_code ~fam code) with
      layout;
      effects = Qppm_admission.effects p.analysis;
      call_signatures = p.call_signatures;
    }
  in
  let declared = Qppm_admission.declared p.analysis in
  let vgadgets = p.vgadgets and vbody = p.vbody in
  (* The optional VQEC passes (Optional_passes). *)
  let readout p = if Lower_readout.enabled ~layout then Lower_readout.apply ~code:c.code p else p in
  (* `fuse-fanout` under a layout: the family's code must be the ancilla code (Lower_fuse.match_fan) *)
  let family_ok family =
    match layout with
    | None -> true
    | Some fs -> (
        try Code_layout.code_for fs ~ancilla:c.code family = c.code with Code_layout.Invalid _ -> false)
  in
  (* `reset-read`: the code of the read qubit's family (the file's code without a layout) *)
  let reset_code family =
    match layout with
    | None -> Some c.code
    | Some fs -> (
        try Some (Code_layout.code_for fs ~ancilla:c.code family) with Code_layout.Invalid _ -> None)
  in
  (* `cover-fanout`: the family a block can be laid over, as `Lower_alloc` decides it at the layout *)
  let cover_ok v lo hi mask (t : Qec_ast.lfactor) =
    Lower_alloc.fan_cover ~layout ~ancilla:c.code
      {
        Qec_ast.fbinder = v;
        flo = lo;
        fhi = hi;
        fmask = mask;
        ffactor = t;
        finput = false;
        fsrc = None;
        frec = None;
      }
    <> None
  in
  let passes p =
    readout (Lower_fuse.apply ~family_ok ~one_logical:(c.code.Code.k = 1) ~reset_code ~cover_ok p)
  in
  let vgadgets =
    List.map
      (fun (g : V.gadget) ->
        Lower_fuse.current_unit := g.name;
        { g with body = passes g.body })
      vgadgets
  in
  Lower_fuse.current_unit := "program";
  let vbody = Option.map passes vbody in
  (* S5 + S6 + S7 *)
  let lg = Compile_profile.stage "qec resolve and allocate gadgets" (fun () -> order c declared vgadgets) in
  (* Diagnosis lays an unlowered gadget out on its own, from zero cursors: its reason is the
     refusal its first run meets. *)
  let reason_for (lg : lenv) (g : V.gadget) : (string * string) option =
    if find lg g.name <> None then None
    else
      match lower_body c declared lg g.body with
      | _ -> Some (g.name, "not reached by the fixpoint (internal)")
      | exception Lowering_context.Refuse1 e -> Some (g.name, e)
      | exception Gexpr.Refused e -> Some (g.name, e)
  in
  let refusals =
    Compile_profile.stage "qec diagnose refusals" (fun () -> List.filter_map (reason_for lg) vgadgets)
  in
  (* Settle each recorded reason against the final environment: a caller's re-derivation
     reads its callee's reason, and the chain can be any depth. *)
  let refusals =
    let rec settle (rs : (string * string) list) (fuel : int) =
      if fuel <= 0 then rs
      else begin
        List.iter (fun (nm, why) -> Gadget_table.note_failure nm why) rs;
        let rs' =
          Compile_profile.stage
            (Printf.sprintf "qec settle round, %d refused, fuel %d" (List.length rs) fuel)
            (fun () -> List.filter_map (reason_for lg) vgadgets)
        in
        if rs' = rs then rs' else settle rs' (fuel - 1)
      end
    in
    Compile_profile.stage "qec settle refusals" (fun () -> settle refusals (List.length f.gadgets + 1))
  in
  (let reached = Option.map (reached_gadgets f) f.prog_body in
   List.iter
     (fun (name, why) ->
       Compile_profile.note
         (Printf.sprintf "REFUSED %s%s: %s" name
            (match reached with Some r when not (Hashtbl.mem r name) -> " (unreachable)" | _ -> "")
            why))
     refusals);
  let zero : Resource_frame.t =
    { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0; source = Lit 0 }
  in
  let body, dr, finish =
    Compile_profile.stage "qec lower program body" (fun () ->
        match vbody with
        | None -> (Skip, drops_zero, zero)
        | Some b -> (
            match lower_body c declared lg b with
            | result -> result
            | exception Lowering_context.Refuse1 e -> refuse "program body: %s" e
            | exception Gexpr.Refused e -> refuse "program body: %s" e))
  in
  let result =
    Compile_profile.stage "qec assemble" (fun () ->
        assemble ~layout ~fam ~code ~f ~finish ~lg ~body ~dr ~refusals)
  in
  (* Unreachable gadgets under a layout.  A gadget no call chain from the program body reaches never
     runs.  Under a multi-family layout one whose operands cannot be placed (its wires are over its
     own formals, bounded by no caller) is dropped from the output, with its reason on stderr,
     instead of failing the program; it is not part of what the program executes.  Without a
     layout, or when the gadget is reachable, nothing changes. *)
  match (layout, f.prog_body) with
  | Some _, Some pb ->
      let reached = reached_gadgets f pb in
      let dead = List.filter (fun (n, _) -> not (Hashtbl.mem reached n)) result.Rules1.refusals in
      if dead = [] then result
      else begin
        List.iter
          (fun (n, why) -> Printf.eprintf "Unreachable gadget %s is not lowered and is dropped: %s\n%!" n why)
          dead;
        let names = List.map fst dead in
        {
          result with
          Rules1.refusals = List.filter (fun (n, _) -> not (List.mem n names)) result.Rules1.refusals;
          file =
            {
              result.Rules1.file with
              Qec_ast.gadgets =
                List.filter
                  (fun (g : Qec_ast.gadget) -> not (List.mem g.Qec_ast.gname names))
                  result.Rules1.file.Qec_ast.gadgets;
            };
        }
      end
  | _ -> result

(** L6: every declaration is derived from the lowered units and the final cursors. *)
and assemble ~layout ~fam ~code ~(f : Qppm_ast.qppm_file) ~(finish : Resource_frame.t) ~(lg : lenv) ~body ~dr
    ~refusals : Rules1.result =
  (* S-ACCX routing pairs read out by `dead-port-read`: per-readout complementary pairs, as R1 emits. *)
  let body = Qec_pairs.split_qec_pairs body in
  let total =
    let t = List.fold_left (fun a (l : lowered) -> drops_add a l.drops) dr lg in
    { t with Qec_ast.anc_unprepared = !Operand_lowering.unprepared_total }
  in
  let lanc_blocks = fold finish.logical in
  let prog_blocks =
    match layout with
    | Some fs -> Code_layout.block_count fs
    | None -> (
        match f.prog_qubits with
        | Some e ->
            let per = Lowering_context.data_per_block code in
            fold (Div (Add (of_gexpr e, Lit (per - 1)), Lit per))
        | None -> Lit 1)
  in
  let gadgets =
    List.map
      (fun (l : lowered) ->
        {
          Qec_ast.gname = l.name;
          gformals =
            Call_summary.declaration ~code:code.Code.name ~data_blocks:prog_blocks ~logical_blocks:lanc_blocks
              l.summary;
          gbody = Qec_pairs.split_qec_pairs l.body;
          grequires = [];
          gmagic_in = [];
          gtotals =
            {
              t_qubits = prog_blocks;
              t_bits =
                Qec_totals.max_idx (Call_summary.widths l.summary).syndrome
                  (Call_summary.widths l.summary).records;
              t_anc = (Call_summary.widths l.summary).physical;
            };
        })
      lg
  in
  (* The merged-code declarations the body actually uses, never a fixed list. *)
  let widths = Hashtbl.create 8 in
  let rec scan = function
    | Skip | Call _ -> ()
    | Stmt (MergeOp (t, _)) | Stmt (CondMerge (_, t, _)) ->
        let k = List.length t in
        if k >= 1 then Hashtbl.replace widths k ()
    | Stmt _ -> ()
    | Seq (a, b) ->
        scan a;
        scan b
    | ForRange (_, _, _, b) | Guard (_, b) -> scan b
  in
  scan body;
  List.iter (fun g -> scan g.Qec_ast.gbody) gadgets;
  let merged_decls =
    Hashtbl.fold
      (fun k () acc ->
        (match layout with
        | None -> (Code.merged_type_name code k, code.Code.name, k)
        | Some _ -> (Qec_families.merged_name k, Qec_families.operand_base, k))
        :: acc)
      widths []
    |> List.sort compare
  in
  let tot =
    {
      t_qubits = prog_blocks;
      t_bits = Qec_totals.max_idx finish.syndrome finish.records;
      t_anc = finish.physical;
    }
  in
  let result =
    {
      Rules1.file =
        {
          params = f.Qppm_ast.params;
          witness = (match f.Qppm_ast.witness_decl with Some w -> w | None -> []);
          codes =
            (match layout with
            | None -> [ code ]
            | Some fs ->
                List.sort_uniq
                  (fun a b -> compare a.Code.name b.Code.name)
                  ((code :: Code_layout.codes fs) @ Lower_alloc.cover_codes ()));
          merged_decls;
          gadgets;
          prog_formals =
            (match layout with
            | None ->
                [
                  FFam (code.Code.name, prog_blocks, fam); FFam (code.Code.name, lanc_blocks, "LogicalAncilla");
                ]
            | Some fs -> Code_layout.formals fs @ [ FFam (code.Code.name, lanc_blocks, "LogicalAncilla") ]);
          prog_q = (match f.prog_qubits with Some _ -> Some prog_blocks | None -> None);
          prog_c =
            Some
              (Qec_totals.max_idx
                 (match f.prog_bits with Some e -> of_gexpr e | None -> Lit 0)
                 tot.Qec_ast.t_bits);
          prog_anc = Some tot.Qec_ast.t_anc;
          body;
          ftotals = tot;
          fsurgery = [];
        };
      recursion_contracts = List.filter_map (fun (l : lowered) -> l.recursion) lg;
      recursion_layouts =
        List.filter_map
          (fun (l : lowered) ->
            Option.map (fun report -> (report, Call_summary.widths l.summary)) l.recursion)
          lg;
      drops = total;
      refusals;
      pitched = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) Gadget_table.pitched []);
      bounds = List.sort_uniq compare !Gadget_table.bound_obligations;
      unresolved =
        List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) Record_exports.unresolved_slots []);
    }
  in
  let result =
    match layout with
    | None -> result
    | Some fs ->
        let blocks = Code_layout.block_families fs in
        let extra = List.tl blocks |> List.map (fun b -> Var b.Code_layout.bname) in
        let rec calls = function
          | Call (name, args) -> Call (name, args @ extra)
          | Seq (a, b) -> Seq (calls a, calls b)
          | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, calls b)
          | Guard (g, b) -> Guard (g, calls b)
          | p -> p
        in
        let first = List.hd blocks in
        let formals xs =
          List.map
            (function
              | FFam (_, _, name) when name = fam -> FFam (first.bcode.name, first.bblocks, name) | x -> x)
            xs
          @ List.map
              (fun (b : Code_layout.block_family) -> FFam (b.bcode.name, b.bblocks, b.bname))
              (List.tl blocks)
        in
        let file =
          {
            result.file with
            body = calls result.file.body;
            gadgets =
              List.map
                (fun g -> { g with gformals = formals g.gformals; gbody = calls g.gbody })
                result.file.gadgets;
          }
        in
        let inferred =
          Compile_profile.stage "qec assemble: totals" (fun () ->
              Qec_totals.totals_env file.gadgets file.body)
        in
        let declared = Option.value file.prog_c ~default:file.ftotals.t_bits in
        {
          result with
          file =
            { file with ftotals = { file.ftotals with t_bits = Qec_totals.max_idx declared inferred.t_bits } };
        }
  in
  (match
     Compile_profile.stage "qec assemble: admit families" (fun () ->
         match layout with
         | None -> Result.map (fun _ -> ()) (Qec_data_capacity.admit result.file)
         | Some _ -> (
             try
               ignore (Qec_families.admit ~allow_default:false result.file);
               Ok ()
             with Qec_families.Invalid message -> Error message))
   with
  | Ok _ -> ()
  | Error message -> refuse "%s" message);
  (* the unproved layout obligations, as `requires` conjuncts (Qec_families.carry_obligations) *)
  let result =
    match layout with
    | None -> result
    | Some _ ->
        Compile_profile.stage "qec assemble: carry obligations" (fun () ->
            { result with file = (Qec_families.carry_obligations result.file).Qec_families.file })
  in
  (match
     Compile_profile.stage "qec assemble: global capacity" (fun () ->
         Qec_global_capacity.validate result.file)
   with
  | Ok () -> ()
  | Error message -> refuse "%s" message);
  (match
     Compile_profile.stage "qec assemble: scalar scope" (fun () -> Qec_scalar_scope.validate result.file)
   with
  | Ok () -> ()
  | Error message -> refuse "%s" message);
  result

(** One admitted-source attempt, retaining the existing uncached entry point. *)
let compile_analyzed ?fam ?layout code analysis =
  compile_prepared (prepare_analyzed ?fam ?layout code analysis)

(** Public entry, same contract as `Rules1.compile`. *)
let compile ?fam ?layout code source =
  let run () =
    (* a gadget two families need is cloned, one copy per family (Clone_by_family); unchanged otherwise *)
    let source =
      match layout with
      | Some fs ->
          let cloned, log =
            try Compile_profile.stage "layout clone families" (fun () -> Clone_by_family.apply fs source)
            with Clone_by_family.Refused why -> refuse "%s" why
          in
          List.iter (Printf.eprintf "Clone by family: %s\n%!") log;
          cloned
      | None -> source
    in
    let analysis = try Qppm_admission.prepare source with Qppm_admission.Refused why -> refuse "%s" why in
    let prepared = ref None in
    Rules1.with_source_register (fun () ->
        try
          match layout with
          | None -> compile_analyzed ?fam code analysis
          | Some _ ->
              let p =
                match !prepared with
                | Some p ->
                    Compile_profile.stage "qec reuse selection" (fun () -> restore_selection p);
                    p
                | None ->
                    let p = prepare_analyzed ?fam ?layout code analysis in
                    (* A failed prelude is never cached.  First-attempt reset ordering
                   remains in prepare_analyzed; only later attempts replay it. *)
                    prepared := Some p;
                    p
              in
              compile_prepared p
        with Lowering_context.Refuse1 why ->
          refuse "%s" (Qppm_hygiene.source_diagnostic source (Qppm_admission.source analysis) why))
  in
  match layout with None -> run () | Some _ -> Gexpr.with_physical_fold_cache run

(** The program body's VQEC as L3 and L4 produce it inside [compile], for fragment censuses
    (tools/r1_corpus_oracle.ml --census). [None] for a file without a body. *)
let body_vqec ?(fam = "LogicData") (code : Code.block) (source : Qppm_ast.qppm_file) : V.prog option =
  let analysis = Qppm_admission.prepare source in
  let selected = Qppm_admission.select code analysis in
  let code = Qppm_admission.selected_code selected in
  let f = Qppm_admission.source (Qppm_admission.selected_source selected) in
  let c = Lowering_context.ctx_of_code ~fam code in
  Option.map
    (fun b -> Lower_select.select (selection_env c ~gadget:false) (Lower_desugar.desugar b))
    f.prog_body

(** Every gadget's VQEC, as [compile] selects it (for fragment censuses). *)
let gadgets_vqec ?(fam = "LogicData") (code : Code.block) (source : Qppm_ast.qppm_file) : V.gadget list =
  let analysis = Qppm_admission.prepare source in
  let selected = Qppm_admission.select code analysis in
  let code = Qppm_admission.selected_code selected in
  let f = Qppm_admission.source (Qppm_admission.selected_source selected) in
  let c = Lowering_context.ctx_of_code ~fam code in
  List.map (select_gadget c) f.gadgets
