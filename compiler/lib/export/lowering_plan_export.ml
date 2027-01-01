(* Faithful serialization of native lowering evidence. No recursive body is
   reconstructed here and no metadata field is treated as a proof. *)
open Lean_export

let resources (r : Recursive_contract.resources) =
  record
    [
      ("syndrome", idx r.syndrome);
      ("physical", idx r.physical);
      ("logical", idx r.logical);
      ( "records",
        idx
          (if r.source = Gexpr.Lit 0 then r.records
           else failwith "Lean export: host-input source cells (mask=input) have no Lean form yet") );
    ]

let record_export (e : Lowering_context.cexport) =
  record
    [
      ("source", idx e.esrc);
      ("register", source_creg e.esrc_reg);
      ("maybeWritten", boolean e.emaybe_written);
      ("isOpaque", boolean e.eopaque);
      ("unsupportedEscape", option string e.eunsupported_escape);
      ("binder", option (fun (v, lo, hi) -> tuple [ string v; idx lo; idx hi ]) e.ebnd);
      ("band", band e.eband);
      ("depth", nat e.edepth);
    ]

let port_export = function
  | Lowering_context.PreparedPort (source, patch, depth) ->
      node "prepared" [ idx source; idx patch; nat depth ]
  | UncertainPort (source, reason) -> node "uncertain" [ option idx source; string reason ]

let losses (d : Qec_ast.drops) =
  record
    [
      ("mixedAxis", nat d.mixed_axis);
      ("axisErased", nat d.axis_erased);
      ("outcomeSlot", nat d.outcome_slot);
      ("condMerged", nat d.cond_merged);
      ("condFlattened", nat d.cond_flattened);
      ("magicSiteErased", nat d.magic_site_erased);
      ("ancUnprepared", nat d.anc_unprepared);
      ("yPrepUnfreed", nat d.y_prep_unfreed);
      ("prepStateErased", nat d.prep_state_erased);
      ("rotDetail", nat d.rot_detail);
      ("frameP", nat d.frame_p);
      ("frameC", nat d.frame_c);
    ]

let unshared _ doc = doc

let state ?(share = unshared) (s : Gadget_table.plan_state) =
  record
    [
      ("resources", share "Resources" (resources s.resources));
      ( "recordSlots",
        list
          (fun (name, selector) ->
            share "(String × FormalRV.QParamQEC.Syntax.CSel)" (tuple [ string name; csel selector ]))
          s.record_slots );
      ("recordExports", list (fun e -> share "RecordExport" (record_export e)) s.record_exports);
      ("ports", list (fun p -> share "PortExport" (port_export p)) s.ports);
      ("binders", list (fun (v, lo, hi) -> tuple [ string v; idx lo; idx hi ]) s.binders);
      ("wireOffset", idx s.wire_offset);
      ("depth", nat s.depth);
      ("blockNext", nat s.block_next);
    ]

let report (r : Recursive_contract.report) =
  let row a b = record [ ("localCost", idx a); ("solved", idx b) ] in
  record
    [
      ("name", string r.name);
      ("formals", list string r.formals);
      ("rank", string r.rank);
      ("children", nat r.children);
      ("actuals", list (list idx) r.actuals);
      ( "rows",
        list
          (fun x -> x)
          [
            row r.local.syndrome r.solved.syndrome;
            row r.local.physical r.solved.physical;
            row r.local.logical r.solved.logical;
            row r.local.records r.solved.records;
          ] );
    ]

let callee ?(share = unshared) ?(body = target_prog) (c : Gadget_table.lowered) =
  record
    [
      ("name", string c.lname);
      ("formals", list string (Call_summary.formals c.lsummary));
      ("body", body c.lbody);
      ("losses", losses c.ldrops);
      ("widths", share "Resources" (resources (Call_summary.widths c.lsummary)));
      ("records", list (fun e -> share "RecordExport" (record_export e)) c.lcmap);
      ("ports", list (fun p -> share "PortExport" (port_export p)) c.lamap);
      ("selfRank", option string c.lself_rank);
      ("recursion", option report c.lrecursion);
    ]

let rec plan (p : Gadget_table.lowering_plan) =
  node "node"
    [
      record
        [
          ("source", source_prog p.source_node);
          ("target", target_prog p.target_node);
          ("before", state p.before);
          ("after", state p.after);
          ("serialBefore", nat p.serial_before);
          ("serialAfter", nat p.serial_after);
          ("losses", losses p.losses);
          ("loopPitch", option resources p.loop_pitch);
          ("callee", option (callee ~share:unshared ~body:target_prog) p.callee);
        ];
      list plan p.children;
    ]

(* Share typed data definitions, never proof results. Unfolding them gives the
   same Plan constructors as the ordinary serializer. The table is per artifact. *)
let plans_document ?(share_metadata = false) ~compact roots =
  if not compact then ("", render (list (fun (owner, p) -> tuple [ option string owner; plan p ]) roots))
  else
    let table = Hashtbl.create 1024 and definitions = Buffer.create 4096 in
    let share typ doc =
      let body = render doc in
      match Hashtbl.find_opt table (typ, body) with
      | Some name -> text name
      | None ->
          let name = "nativePlanData" ^ string_of_int (Hashtbl.length table) in
          Hashtbl.add table (typ, body) name;
          Buffer.add_string definitions
            ("private noncomputable def " ^ name ^ " : " ^ typ ^ " := " ^ body ^ "\n\n");
          text name
    in
    let rec shared_source p = share "FormalRV.QParamPPM.QParamPPMAST" (source_prog_layer shared_source p) in
    let rec shared_target p = share "FormalRV.QParamQEC.Syntax.Prog" (target_prog_layer shared_target p) in
    let metadata_share = if share_metadata then share else unshared in
    let callee_body = if share_metadata then shared_target else target_prog in
    let rec compact_plan (p : Gadget_table.lowering_plan) =
      share "Plan"
        (node "node"
           [
             record
               [
                 ("source", shared_source p.source_node);
                 ("target", shared_target p.target_node);
                 ("before", share "State" (state ~share:metadata_share p.before));
                 ("after", share "State" (state ~share:metadata_share p.after));
                 ("serialBefore", nat p.serial_before);
                 ("serialAfter", nat p.serial_after);
                 ("losses", share "Losses" (losses p.losses));
                 ("loopPitch", option resources p.loop_pitch);
                 ( "callee",
                   option
                     (fun c -> share "Callee" (callee ~share:metadata_share ~body:callee_body c))
                     p.callee );
               ];
             list compact_plan p.children;
           ])
    in
    let body = render (list (fun (owner, p) -> tuple [ option string owner; compact_plan p ]) roots) in
    (Buffer.contents definitions, body)

let source_checks ~compact ~source_text =
  (if compact then
     "artifact_source_lines_def sourceLines := "
     ^ render (string source_text)
     ^ "\n\n" ^ "theorem source_lines_checked : FormalRV.Compile.ArtifactRead.executableLines false\n"
     ^ "    (FormalRV.Compile.ArtifactRead.lines (sourceText.getD \"\")) = sourceLines := by\n"
     ^ "  unfold sourceText sourceTextValue\n" ^ "  simp only [Option.getD_some]\n"
     ^ "  unfold FormalRV.Compile.ArtifactRead.lines FormalRV.Compile.ArtifactSurface.significantChars\n"
     ^ "  simp only [String.toList_ofList, String.toList_append,\n"
     ^ "    FormalRV.Compile.ArtifactSurface.splitLines_eq_splitOn]\n"
     ^ "  apply (beq_iff_eq).mp\n  decide +kernel\n\n#verify_clean source_lines_checked\n\n"
   else "")
  ^ "theorem source_text_checked : FormalRV.Compile.ArtifactRead.source (sourceText.getD \"\") =\n"
  ^ "    some source := by\n"
  ^ (if compact then
       "  unfold FormalRV.Compile.ArtifactRead.source\n" ^ "  rw [source_lines_checked]\n"
       ^ "  apply FormalRV.Compile.SourceFileEquality.source_eq_of_beq\n  decide +kernel\n\n"
     else
       "  unfold sourceText\n" ^ "  simp only [Option.getD_some]\n"
       ^ "  unfold FormalRV.Compile.ArtifactRead.source FormalRV.Compile.ArtifactRead.lines\n"
       ^ "    FormalRV.Compile.ArtifactSurface.significantChars\n"
       ^ "  simp only [String.toList_ofList]\n  rfl\n\n")
  ^ "#verify_clean source_text_checked\n\n"

(* Independently check the source parser boundary before the target/resource gates.
   This is explicitly a source certificate, never a complete lowering certificate. *)
let source_certificate ~namespace ~source_text ~source ~path =
  let namespace = checked_name "namespace" namespace in
  "import FormalRV.Compile.Artifact.ArtifactSourceText\nimport FormalRV.Compile.Artifact.ArtifactText\n\n"
  ^ "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n"
  ^ "set_option linter.unusedSimpArgs false\n\n" ^ "namespace " ^ namespace ^ "\n\n"
  ^ "noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile := " ^ serialize_source source ^ "\n\n"
  ^ "artifact_proof_literal_def sourceTextValue := "
  ^ render (string source_text)
  ^ "\n\n" ^ "noncomputable def sourceText : Option String := some sourceTextValue\n\n"
  ^ source_checks ~compact:true ~source_text
  ^ "artifact_proof_text_def actualSource from "
  ^ render (string path)
  ^ "\n\n" ^ "theorem source_file_fresh : actualSource = sourceText.getD \"\" := by rfl\n\n"
  ^ "#verify_clean source_file_fresh\n\n"
  ^ "theorem current_source_checked : FormalRV.Compile.ArtifactRead.source actualSource =\n"
  ^ "    some source := by rw [source_file_fresh]; exact source_text_checked\n\n"
  ^ "#verify_clean current_source_checked\n\nend " ^ namespace ^ "\n"

(* Cache the actual native trees independently of the text proof. This exports data
   only: consumers must still prove source association, every native gate, and the
   complete target-text association before claiming a whole-file certificate. *)
let native_plan_data ~namespace ~source ~target ~roots =
  let namespace = checked_name "namespace" namespace in
  let definitions, plans = plans_document ~compact:true roots in
  let definitions =
    String.split_on_char '\n' definitions
    |> List.map (fun line ->
           if String.starts_with ~prefix:"private noncomputable def " line then "artifact_data " ^ line
           else line)
    |> String.concat "\n"
  in
  "import FormalRV.Compile.NativePlan.NativePlanArtifact\nimport FormalRV.Compile.Artifact.ArtifactData\n\n"
  ^ "/-!\n# Native lowering plan from the compiler\n\n"
  ^ "Actual OCaml data only; not a whole-file correctness certificate.\n"
  ^ "Omit editor indexes for generated terms; kernel checking is unchanged.\n" ^ "-/\n\n"
  ^ "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n" ^ "namespace " ^ namespace ^ "\n\n"
  ^ "open FormalRV.Compile.NativeLoweringPlan\n\n"
  ^ "artifact_data noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile := "
  ^ serialize_source source ^ "\n\n"
  ^ "artifact_data noncomputable def target : FormalRV.QParamQEC.Syntax.File := " ^ serialize_target target
  ^ "\n\n" ^ definitions ^ "artifact_data noncomputable def plans : List (Option String × Plan) := " ^ plans
  ^ "\n\nend " ^ namespace ^ "\n"

let rec loop_binders = function
  | Qppm_ast.ForRange (v, _, _, b) | Qppm_ast.ForRangeH (v, _, _, b) | Qppm_ast.ForRangeDown (v, _, b) ->
      v :: loop_binders b
  | Qppm_ast.App (a, b) | Qppm_ast.Ite (_, a, b) -> loop_binders a @ loop_binders b
  | Qppm_ast.Cond (_, b) | Qppm_ast.Embed (_, b) -> loop_binders b
  | _ -> []

let file_loop_binders (f : Qppm_ast.qppm_file) =
  List.concat_map (fun (g : Qppm_ast.gadget) -> loop_binders g.gbody) f.gadgets
  @ Option.fold ~none:[] ~some:loop_binders f.prog_body

let target_fresh_bytes =
  "theorem target_file_fresh : actualTarget = qecText := by\n" ^ "  apply String.toList_injective\n"
  ^ "  unfold actualTarget qecText\n" ^ "  simp only [String.toList_ofList]\n" ^ "  rfl\n\n"

(* Keep the combined public gate, but release each kernel decision's working
   memory between passes. Every stage consumes the preceding proved gate. *)
let native_pass_checks =
  let stages =
    [
      "Coverage";
      "Reservations";
      "Measurements";
      "Calls";
      "Headers";
      "Operands";
      "Records";
      "Allocation";
      "PortBounds";
    ]
  in
  let rec emit previous = function
    | [] -> ""
    | stage :: rest ->
        let name = "native" ^ stage ^ "Checked" in
        "private theorem " ^ name ^ " :\n" ^ "    FormalRV.Compile.NativePlan" ^ stage
        ^ ".checkFile normalizedSource target plans = true := by\n"
        ^ (match previous with
          | None -> ""
          | Some earlier ->
              "  unfold FormalRV.Compile.NativePlan" ^ stage ^ ".checkFile\n" ^ "  rw [" ^ earlier ^ "]\n")
        ^ "  decide +kernel\n\n" ^ emit (Some name) rest
  in
  emit None stages ^ "theorem port_bounds_checked :\n"
  ^ "    FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true :=\n"
  ^ "  nativePortBoundsChecked\n\n#verify_clean port_bounds_checked\n\n"

let scoped_artifact_tail ~fresh_bytes ~loop_scoped ~files ~namespace ~definitions ~plans =
  let checker = if loop_scoped then "SourceNormalization" else "SourceFormalRenaming" in
  let certificate = if loop_scoped then "NormalizedDataCertificate" else "DataCertificate" in
  let checked name proposition =
    "theorem " ^ name ^ " : " ^ proposition ^ " := by\n  decide +kernel\n\n" ^ "#verify_clean " ^ name
    ^ "\n\n"
  in
  checked "normalized_source_checked"
    ("FormalRV.Compile." ^ checker ^ ".checkFile source normalizedSource = true")
  ^ definitions ^ "noncomputable def plans : List (Option String × Plan) := " ^ plans ^ "\n\n"
  ^ (if fresh_bytes then native_pass_checks
     else
       checked "port_bounds_checked"
         "FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true")
  ^ checked "code_selection_checked" "FormalRV.Compile.CodeSelection.check source target = true"
  ^ checked "emitted_extraction_checked" "FormalRV.Compile.EmittedExtraction.checkFile target = true"
  ^ checked "recursion_checked" "FormalRV.Compile.NativePlanRecursion.checkFile normalizedSource plans = true"
  ^ checked "capacity_checked" "FormalRV.Compile.QecGlobalCapacity.checkFile target = true"
  ^ checked "data_capacity_checked" "FormalRV.Compile.QecDataCapacity.checkFile target = true"
  ^ "theorem scoped_artifact_checked : FormalRV.Compile.NativeScopedArtifact." ^ certificate ^ "\n"
  ^ "    (sourceText.getD \"\") qecText source normalizedSource target plans :=\n"
  ^ "  ⟨source_text_checked, normalized_source_checked, target_text_checked, port_bounds_checked,\n"
  ^ "    code_selection_checked, emitted_extraction_checked, recursion_checked, capacity_checked,\n"
  ^ "    data_capacity_checked⟩\n\n#verify_clean scoped_artifact_checked\n\n"
  ^ (match files with
    | None -> ""
    | Some (source_path, target_path) ->
        "artifact_proof_text_def actualSource from "
        ^ render (string source_path)
        ^ "\n"
        ^ (if fresh_bytes then "artifact_line_text_def" else "artifact_checked_text")
        ^ " actualTarget from "
        ^ render (string target_path)
        ^ "\n\n" ^ "theorem source_file_fresh : actualSource = sourceText.getD \"\" := by rfl\n\n"
        ^ (if fresh_bytes then target_fresh_bytes
           else "theorem target_file_fresh : actualTarget = qecText := by rfl\n\n")
        ^ "theorem data_files_checked : FormalRV.Compile.NativeScopedArtifact." ^ certificate ^ "\n"
        ^ "    actualSource actualTarget source normalizedSource target plans := by\n"
        ^ "  rw [source_file_fresh, target_file_fresh]\n  exact scoped_artifact_checked\n\n"
        ^ "#verify_clean source_file_fresh\n#verify_clean target_file_fresh\n"
        ^ "#verify_clean data_files_checked\n\n")
  ^ "end " ^ namespace ^ "\n"

let artifact ?files ?(compact = false) ~namespace ~source_text ~source ~target ~roots ~qec_text () =
  let normalized = Qppm_hygiene.normalize source in
  let scoped = normalized <> source in
  let loop_scoped = file_loop_binders normalized <> file_loop_binders source in
  let share_metadata = compact in
  let compact = compact || scoped in
  let definitions, plans = plans_document ~share_metadata ~compact roots in
  let document =
    artifact_with_text
      ~imports:
        ([
           (if scoped then "FormalRV.Compile.NativePlan.NativeScopedArtifact"
            else "FormalRV.Compile.NativePlan.NativePlanArtifact");
         ]
        @ (if scoped then [ "FormalRV.Compile.Artifact.ArtifactData" ] else [])
        @ [ "FormalRV.Compile.Artifact.ArtifactRenderChunks" ]
        @ if compact then [ "FormalRV.Compile.Artifact.ArtifactSourceText" ] else [])
      ~text_as_chars:true ~large_data:compact ~share_programs:share_metadata ~source_text ~namespace ~source
      ~target ~qec_text ()
    ^ "\nnamespace " ^ namespace ^ "\n\n"
    ^ "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n"
    ^ "set_option linter.unusedSimpArgs false\n\n" ^ "open FormalRV.Compile.NativeLoweringPlan\n\n"
    ^ source_checks ~compact ~source_text
    ^ (if compact then
         "open FormalRV.Compile in\n" ^ "artifact_render_checked target_rows_checked :\n"
         ^ "  (ArtifactSurface.targetLines target).map String.toList against qecText.rows\n\n"
         ^ "open FormalRV.Compile in\n"
         ^ "theorem target_text_checked : ArtifactSurface.checkTarget qecText target = true :=\n"
         ^ "  ArtifactRenderChunks.target_checked qecText target qecText.rows\n"
         ^ "    qecText.checked target_rows_checked\n\n#verify_clean target_text_checked\n\n"
       else
         "open FormalRV.Compile in\n" ^ "artifact_checked_text qecLines of qecText\n\n"
         ^ "open FormalRV.Compile in\n" ^ "artifact_render_checked target_rows_checked :\n"
         ^ "  (ArtifactSurface.targetLines target).map String.toList against qecLines.rows\n\n"
         ^ "open FormalRV.Compile in\n"
         ^ "theorem target_text_checked : ArtifactSurface.checkTarget qecText target = true :=\n"
         ^ "  qecLines.source ▸ ArtifactRenderChunks.target_checked qecLines target qecLines.rows\n"
         ^ "    qecLines.checked target_rows_checked\n\n#verify_clean target_text_checked\n\n")
    ^ (let definitions, value =
         if share_metadata then shared_source_document ~prefix:"normalizedProgramData" normalized
         else ("", serialize_source normalized)
       in
       definitions
       ^ (if compact then "noncomputable " else "")
       ^ "def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := " ^ value ^ "\n\n")
    ^
    if scoped then
      scoped_artifact_tail ~fresh_bytes:share_metadata ~loop_scoped ~files ~namespace ~definitions ~plans
    else
      "-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.\n"
      ^ "theorem normalized_source_checked : normalizedSource = source := by rfl\n\n"
      ^ "#verify_clean normalized_source_checked\n\n" ^ definitions
      ^ (if compact then "noncomputable " else "")
      ^ "def plans : List (Option String × Plan) := " ^ plans ^ "\n\n"
      ^ (if share_metadata then native_pass_checks
         else
           "-- One kernel decision checks the combined gates; earlier interfaces are projections.\n"
           ^ "theorem port_bounds_checked :\n"
           ^ "    FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true := by\n"
           ^ "  decide +kernel\n\n#verify_clean port_bounds_checked\n\n")
      ^ "theorem source_port_bounds_checked :\n"
      ^ "    FormalRV.Compile.NativePlanPortBounds.checkFile source target plans = true := by\n"
      ^ "  rw [← normalized_source_checked]\n"
      ^ "  exact port_bounds_checked\n\n#verify_clean source_port_bounds_checked\n\n"
      ^ "theorem allocation_checked :\n"
      ^ "    FormalRV.Compile.NativePlanAllocation.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := port_bounds_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanPortBounds.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean allocation_checked\n\n" ^ "theorem source_allocation_checked :\n"
      ^ "    FormalRV.Compile.NativePlanAllocation.checkFile source target plans = true := by\n"
      ^ "  rw [← normalized_source_checked]\n"
      ^ "  exact allocation_checked\n\n#verify_clean source_allocation_checked\n\n"
      ^ "theorem records_checked :\n"
      ^ "    FormalRV.Compile.NativePlanRecords.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := allocation_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanAllocation.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean records_checked\n\n" ^ "theorem source_records_checked :\n"
      ^ "    FormalRV.Compile.NativePlanRecords.checkFile source target plans = true := by\n"
      ^ "  rw [← normalized_source_checked]\n"
      ^ "  exact records_checked\n\n#verify_clean source_records_checked\n\n" ^ "theorem operands_checked :\n"
      ^ "    FormalRV.Compile.NativePlanOperands.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := records_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanRecords.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean operands_checked\n\n" ^ "theorem source_checked :\n"
      ^ "    FormalRV.Compile.NativePlanOperands.checkFile source target plans = true := by\n"
      ^ "  rw [← normalized_source_checked]\n"
      ^ "  exact operands_checked\n\n#verify_clean source_checked\n\n" ^ "theorem headers_checked :\n"
      ^ "    FormalRV.Compile.NativePlanHeaders.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := operands_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanOperands.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean headers_checked\n\n" ^ "theorem calls_checked :\n"
      ^ "    FormalRV.Compile.NativePlanCalls.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := headers_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanHeaders.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean calls_checked\n\n" ^ "theorem measurements_checked :\n"
      ^ "    FormalRV.Compile.NativePlanMeasurements.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := calls_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanCalls.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean measurements_checked\n\n" ^ "theorem reservations_checked :\n"
      ^ "    FormalRV.Compile.NativePlanReservations.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := measurements_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanMeasurements.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean reservations_checked\n\n" ^ "theorem structure_checked :\n"
      ^ "    FormalRV.Compile.NativePlanCoverage.checkFile normalizedSource target plans = true := by\n"
      ^ "  have h := reservations_checked\n"
      ^ "  simp only [FormalRV.Compile.NativePlanReservations.checkFile, Bool.and_eq_true] at h\n"
      ^ "  exact h.1\n\n#verify_clean structure_checked\n\n"
      ^ "theorem roots_linked : checkRoots normalizedSource target plans = true :=\n"
      ^ "  (FormalRV.Compile.NativePlanCoverage.file_roots structure_checked).1\n\n"
      ^ "#verify_clean roots_linked\n\n"
      ^ "theorem artifact_checked : FormalRV.Compile.NativePlanArtifact.Certificate\n"
      ^ "    (sourceText.getD \"\") qecText source target plans :=\n"
      ^ "  ⟨source_text_checked, target_text_checked, source_port_bounds_checked⟩\n\n"
      ^ "#verify_clean artifact_checked\n\n"
      ^ "theorem code_selection_checked : FormalRV.Compile.CodeSelection.check source target = true := by\n"
      ^ "  decide +kernel\n\n#verify_clean code_selection_checked\n\n"
      ^ "theorem selected_artifact_checked : FormalRV.Compile.NativePlanArtifact.SelectedCertificate\n"
      ^ "    (sourceText.getD \"\") qecText source target plans :=\n"
      ^ "  ⟨artifact_checked, code_selection_checked⟩\n\n" ^ "#verify_clean selected_artifact_checked\n\n"
      ^ "theorem emitted_extraction_checked : FormalRV.Compile.EmittedExtraction.checkFile target = true := by\n"
      ^ "  decide +kernel\n\n#verify_clean emitted_extraction_checked\n\n"
      ^ "theorem extraction_artifact_checked : FormalRV.Compile.NativePlanArtifact.ExtractionCertificate\n"
      ^ "    (sourceText.getD \"\") qecText source target plans :=\n"
      ^ "  ⟨selected_artifact_checked, emitted_extraction_checked⟩\n\n"
      ^ "#verify_clean extraction_artifact_checked\n\n"
      ^ "theorem recursion_checked : FormalRV.Compile.NativePlanRecursion.checkFile source plans = true := by\n"
      ^ "  decide +kernel\n\n#verify_clean recursion_checked\n\n"
      ^ "theorem recursion_artifact_checked : FormalRV.Compile.NativePlanArtifact.RecursionCertificate\n"
      ^ "    (sourceText.getD \"\") qecText source target plans :=\n"
      ^ "  ⟨extraction_artifact_checked, recursion_checked⟩\n\n"
      ^ "#verify_clean recursion_artifact_checked\n\n"
      ^ "theorem capacity_checked : FormalRV.Compile.QecGlobalCapacity.checkFile target = true := by\n"
      ^ "  decide +kernel\n\n#verify_clean capacity_checked\n\n"
      ^ "theorem capacity_artifact_checked : FormalRV.Compile.NativePlanArtifact.CapacityCertificate\n"
      ^ "    (sourceText.getD \"\") qecText source target plans :=\n"
      ^ "  ⟨recursion_artifact_checked, capacity_checked⟩\n\n" ^ "#verify_clean capacity_artifact_checked\n\n"
      ^ "theorem data_capacity_checked : FormalRV.Compile.QecDataCapacity.checkFile target = true := by\n"
      ^ "  decide +kernel\n\n#verify_clean data_capacity_checked\n\n"
      ^ "theorem data_artifact_checked : FormalRV.Compile.NativePlanArtifact.DataCertificate\n"
      ^ "    (sourceText.getD \"\") qecText source target plans :=\n"
      ^ "  ⟨capacity_artifact_checked, data_capacity_checked⟩\n\n" ^ "#verify_clean data_artifact_checked\n\n"
      ^ (match files with
        | None -> ""
        | Some (source_path, target_path) ->
            (if compact then "artifact_proof_text_def" else "artifact_text_def")
            ^ " actualSource from "
            ^ render (string source_path)
            ^ "\n"
            (* qecText already carries the normalization proof. The fresh file needs an
       independent byte read and equality transport, not a second unused proof. *)
            ^ (if compact then "artifact_line_text_def" else "artifact_text_def")
            ^ " actualTarget from "
            ^ render (string target_path)
            ^ "\n\n"
            ^ (if compact then
                 "theorem source_file_fresh : actualSource = sourceText.getD \"\" := by rfl\n\n"
                 ^ target_fresh_bytes
               else
                 "theorem source_file_fresh : actualSource = sourceText.getD \"\" := by\n"
                 ^ "  have same : actualSource.toList = (sourceText.getD \"\").toList := by\n"
                 ^ "    unfold actualSource sourceText\n"
                 ^ "    simp only [Option.getD_some, String.toList_ofList]\n    all_goals decide +kernel\n"
                 ^ "  simpa only [String.ofList_toList] using! congrArg String.ofList same\n\n"
                 ^ "theorem target_file_fresh : actualTarget = qecText := by\n"
                 ^ "  have same : actualTarget.toList = qecText.toList := by\n"
                 ^ "    unfold actualTarget qecText\n"
                 ^ "    simp only [String.toList_ofList]\n    all_goals decide +kernel\n"
                 ^ "  simpa only [String.ofList_toList] using! congrArg String.ofList same\n\n")
            ^ "theorem files_checked : FormalRV.Compile.NativePlanArtifact.Certificate\n"
            ^ "    actualSource actualTarget source target plans := by\n"
            ^ "  rw [source_file_fresh, target_file_fresh]\n  exact artifact_checked\n\n"
            ^ "theorem selected_files_checked : FormalRV.Compile.NativePlanArtifact.SelectedCertificate\n"
            ^ "    actualSource actualTarget source target plans := by\n"
            ^ "  rw [source_file_fresh, target_file_fresh]\n  exact selected_artifact_checked\n\n"
            ^ "#verify_clean selected_files_checked\n\n"
            ^ "theorem extraction_files_checked : FormalRV.Compile.NativePlanArtifact.ExtractionCertificate\n"
            ^ "    actualSource actualTarget source target plans := by\n"
            ^ "  rw [source_file_fresh, target_file_fresh]\n  exact extraction_artifact_checked\n\n"
            ^ "#verify_clean extraction_files_checked\n\n"
            ^ "theorem recursion_files_checked : FormalRV.Compile.NativePlanArtifact.RecursionCertificate\n"
            ^ "    actualSource actualTarget source target plans := by\n"
            ^ "  rw [source_file_fresh, target_file_fresh]\n  exact recursion_artifact_checked\n\n"
            ^ "#verify_clean recursion_files_checked\n\n"
            ^ "theorem capacity_files_checked : FormalRV.Compile.NativePlanArtifact.CapacityCertificate\n"
            ^ "    actualSource actualTarget source target plans := by\n"
            ^ "  rw [source_file_fresh, target_file_fresh]\n  exact capacity_artifact_checked\n\n"
            ^ "#verify_clean capacity_files_checked\n\n"
            ^ "theorem data_files_checked : FormalRV.Compile.NativePlanArtifact.DataCertificate\n"
            ^ "    actualSource actualTarget source target plans := by\n"
            ^ "  rw [source_file_fresh, target_file_fresh]\n  exact data_artifact_checked\n\n"
            ^ "#verify_clean data_files_checked\n\n"
            ^ "#verify_clean source_file_fresh\n#verify_clean target_file_fresh\n"
            ^ "#verify_clean files_checked\n\n")
      ^ "end " ^ namespace ^ "\n"
  in
  if not scoped then document
  else
    String.split_on_char '\n' document
    |> List.map (fun line ->
           if
             String.starts_with ~prefix:"private noncomputable def " line
             || String.starts_with ~prefix:"noncomputable def " line
           then "artifact_data " ^ line
           else line)
    |> String.concat "\n"

(* The Lean file and the `.qec` text of a `.qppm` text. [files] are the paths of the two programs, which the
   Lean file reads again. *)
let compiled ~files ~compact ~namespace source_text =
  let source = Qppm_parse.parse_file source_text in
  let name, d = Option.value source.Qppm_ast.code_decl ~default:("surface", 3) in
  let code = Code.resolve ~declared:source.codes_decl name d in
  let roots = ref [] in
  let result = Rules1.compile ~plans:(fun owner p -> roots := (owner, p) :: !roots) code source in
  if
    result.refusals <> [] || result.unresolved <> [] || result.drops.anc_unprepared <> 0
    || Qec_ast.drops_lost result.drops <> 0
  then failwith "lowering has refusals, unresolved producers, unprepared ports or lost operations";
  let qec_text =
    Qec_print.render result.file ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file result.file) ^ "\n"
  in
  ( artifact ~files ~compact ~namespace ~source_text ~source ~target:result.file ~roots:(List.rev !roots)
      ~qec_text (),
    qec_text )
