(* The pass chain on a program: what is decided for all gadgets before the first is lowered. *)

open Gexpr
module V = Lower_ir
open Lower_gadget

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
