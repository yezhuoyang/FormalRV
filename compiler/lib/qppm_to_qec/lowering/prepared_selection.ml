(* The pass chain on a program: what is decided for all gadgets before the first is lowered. *)

module V = Lower_ir
open Lower_gadget

(** What the attempts of one compile share; a compile tries again when it finds source registers that it must
    keep (`Rules1.with_source_register`). It is not a cache between compiles: [site_facts] refers to the
    current table of `Site_facts`. Resolution, allocation and the optional VQEC passes are not here, because
    they read retained records or count attempts. *)
type prepared_selection = {
  program : Admitted_program.t;
  vgadgets : V.gadget list;
  vbody : V.prog option;
  obligations : string list;
  carried : (string option * Requires.clause) list;
  unreadable : string list;
  site_facts : string -> (Gexpr.idx * Gexpr.idx) list;
}

(** Back to the state after the selection, at the start of another attempt. Not on return or on an exception:
    readers see the obligations of the last attempt. Fresh names, the source registers to keep and the tails
    of surgeries go on. *)
let restore_selection (p : prepared_selection) =
  Lowered_file.forget_last_attempt ();
  Code_layout.obligations := p.obligations;
  Code_layout.carried := p.carried;
  Code_layout.unreadable := p.unreadable;
  Code_layout.site_facts := p.site_facts

(* Under a layout, each gadget in the family that its wires fix, with the bounds that follow. *)
let place (layout : Code_layout.t) (source : Qppm_ast.qppm_file) : string -> Data_footprint.placement =
  let stage name f = Compile_profile.stage ("layout " ^ name) f and gadgets = source.gadgets in
  let placements =
    stage "final placement" (fun () -> Data_footprint.assign layout gadgets source.prog_body)
  in
  stage "carry lower bounds" (fun () -> Family_bounds.lower_ends ~placements gadgets);
  if !(Optional_passes.family_extents.cell) then
    stage "carry upper bounds" (fun () -> Family_bounds.upper_ends ~placements ~params:source.params gadgets);
  placements

let prepare_analyzed ?(fam = "LogicData") ?layout (code : Code.block) (analysis : Qppm_admission.analyzed) :
    prepared_selection =
  let code, analysis = Admitted_program.select code analysis in
  let source = Qppm_admission.source analysis in
  (* facts of each gadget's formals at its call sites, over the admitted source's names *)
  Option.iter
    (fun families -> Compile_profile.stage "layout site facts" (fun () -> Site_facts.compute families source))
    layout;
  Code_layout.reset_obligations ();
  if layout <> None then Family_bounds.of_copies source.gadgets;
  let program = Admitted_program.check ~fam ?layout code analysis in
  Lowered_file.forget_last_attempt ();
  let c = Admitted_program.context program in
  let placements =
    match layout with None -> fun _ -> Data_footprint.Global | Some families -> place families source
  in
  let vgadgets =
    Compile_profile.stage "qec select gadgets" (fun () ->
        List.map (select_gadget ~placements c) source.gadgets)
  in
  let vbody =
    Option.map
      (fun body ->
        Compile_profile.stage "qec select program" (fun () ->
            Code_layout.with_facts (Code_layout.facts_of_unit None) (fun () ->
                Lower_select.select (selection_env ~placements c ~gadget:false) (Lower_desugar.desugar body))))
      source.prog_body
  in
  {
    program;
    vgadgets;
    vbody;
    obligations = !Code_layout.obligations;
    carried = !Code_layout.carried;
    unreadable = !Code_layout.unreadable;
    site_facts = !Code_layout.site_facts;
  }
