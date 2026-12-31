(* What a compile leaves to be proved.  The output is an input of the next stage, not a certificate: each obligation is
   printed with it and none is claimed to be discharged. *)

let bound (b : Gadget_table.bound_obligation) =
  Printf.sprintf "layout %s: forall %s <= %s < %s, %s <= %s" b.register (Gexpr.pp b.lower) b.binder
    (Gexpr.pp b.upper) (Gexpr.pp b.demand) (Gexpr.pp b.ceiling)

(* A `requires` conjunct that the layout added, and the unit whose text holds it. *)
let carried (file : Qec_ast.qec_file) (home, clause) =
  let unit_name =
    match home with
    | Some gadget -> "gadget " ^ gadget
    | None when file.gadgets = [] ->
        "the program: NOT CARRIED, the .qec has no program-level requires and this file no gadget"
    | None -> "the program, restated on every gadget (the .qec has no program-level requires)"
  in
  Printf.sprintf "layout requires, carried as a `requires` conjunct of %s: %s" unit_name
    (Requires.clause_text clause)

let lines ~(layout : bool) (lowering : Qec_lowering.lowering) (source : Qppm_ast.qppm_file)
    (lowered : Rules1.result) : string list =
  [
    "Generated QEC input; resource and source-correctness proofs are pending.";
    Printf.sprintf "Layout obligations: %d. These require discharge before source correctness is claimed."
      (List.length lowered.bounds);
  ]
  @ List.map bound lowered.bounds
  @ List.map (( ^ ) "conservative pitch: ") lowered.pitched
  @ (if layout && lowering = Qec_lowering.Chain then [ Qec_lowering.layout_status ] else [])
  @ Lowering_run.open_proofs lowering source
  @ List.map (( ^ ) "layout requires: ") !Code_layout.obligations
  @ List.map (carried lowered.file) !Code_layout.carried
  @ List.map
      (( ^ ) "layout requires NOT CARRIED (the requires reader cannot read it back): ")
      !Code_layout.unreadable
