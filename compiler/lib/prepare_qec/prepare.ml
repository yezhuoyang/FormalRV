(* One run of `prepare_qec`: a `.qppm` file to a `.qec` file at a code and a distance.  The verified pass chain lowers
   what it covers, the rule table R1 the rest ([Qec_lowering]).  A code of the source that is laid out already keeps its
   distance. *)

open Stage_log

(* `--closed-program`: only the gadgets that the program calls *)
let closed_program (text : string) : string =
  let text, dropped = Data_footprint.closed_program text in
  say
    "Closed program: retained the program call closure; removed %d unreachable gadget declarations and their \
     matching specs. Removed gadgets are not exported: %s"
    (List.length dropped) (String.concat ", " dropped);
  text

(* `--entry-contract`: the body of the program as one call of a gadget that carries the program's specification *)
let entry_contract (text : string) =
  let wrapped = Qppm_entry_contract.wrap text in
  say
    "Entry contract: %d readable program clauses carried by %s; source body retained in one identity call. \
     Unreadable clauses remain explicit projection gaps."
    wrapped.parsed_clauses wrapped.entry;
  Option.iter
    (fun width ->
      say
        "Entry contract: semantic dim bound to parsed QPPM q+c = %s; this is a logical contract width, not \
         physical qubit capacity. Original gadget dimension scopes are unchanged."
        (Gexpr.pp width))
    wrapped.dimension;
  ({ Source_rewrites.contract = wrapped.source; file = wrapped.file }, Some (wrapped.entry, wrapped.dimension))

let read_source (options : Prepare_options.t) (text : string) =
  if not (List.exists (String.starts_with ~prefix:"program") (String.split_on_char '\n' text)) then
    failwith "the source has gadgets and no `program`: a gadget is lowered with the program that calls it";
  let text = if options.closed_program then closed_program text else text in
  if options.entry_contract then entry_contract text
  else ({ Source_rewrites.contract = text; file = Qppm_parse.parse_file text }, None)

(* The rewrites put one expression into another, so no loop may hide a name there. (A formal may have a parameter's
   name: a copy of its gadget minds that.) *)
let distinct_variables (program : Source_rewrites.program) =
  { program with file = Qppm_hygiene.distinct_variables program.file }

let say_specialized (report : Qppm_specialize.report) =
  List.iter
    (fun (name, value) ->
      say "Specialized declared scalar %s=%d; output represents this parameter slice, not all source inputs."
        name value)
    report.specialized;
  if report.specialized_calls <> [] then
    say "Propagated constants through %d retained gadget interfaces using all in-file call sites."
      (List.length report.specialized_calls)

let resolve_code (options : Prepare_options.t) (file : Qppm_ast.qppm_file) : Code.block =
  let code = Code.resolve ~declared:file.codes_decl options.code options.distance in
  (* `--opt transversal-gates`: the gates that the code has by itself (docs/design/TRANSVERSAL_GATES.md) *)
  let code = if !(Optional_passes.transversal_gates.cell) then Code.with_builtin_tgates code else code in
  if code.d <> options.distance then
    failwith "declared code distance differs from the explicitly requested distance";
  if options.code = "surface" && options.distance < 2 then
    failwith (Printf.sprintf "the code `surface` has a distance of at least 2, not %d" options.distance);
  tell "Preparing QEC using %s [[%d,%d,%d]], %d source gadgets" code.name code.n code.k code.d
    (List.length file.gadgets);
  code

let compile (options : Prepare_options.t) =
  let before = Artifact_io.read_file options.source in
  let target_before = Artifact_io.read_optional options.target in
  tell "Reading complete QPPM source %s" options.source;
  let program, entry = read_source options before in
  let program = distinct_variables program in
  (* the source as it is written *)
  let program = Source_rewrites.(run_selected [ cat_cells ] program) in
  let file, report = Qppm_specialize.apply ~bindings:options.bindings program.file in
  let program = Source_rewrites.(run_selected (in_order options report.specialized) { program with file }) in
  say_specialized report;
  let catalogs = Code_catalogs.read options.catalogs ~codes:program.file.codes_decl in
  let file, report =
    Gadget_copies.apply options catalogs report { program.file with codes_decl = catalogs.codes }
  in
  let { Source_rewrites.contract; file } =
    Source_rewrites.(run_selected last { contract = program.contract; file })
  in
  (* the layout and the code *)
  let layout = Source_layout.read options report file.codes_decl in
  let file = Source_layout.apply layout report ~contract file in
  let code = resolve_code options file in
  let source =
    { Lowered_rewrites.options; catalogs; report; contract; entry; file; code; layout = layout.families }
  in
  let lowering, lowered = Lowering_run.lower source in
  Lowering_counts.check lowering report lowered;
  List.iter (say "# %s") (Open_obligations.lines ~layout:(layout.file <> None) lowering file lowered);
  (* the output, which the reader of the next stage must accept *)
  let contents = Qec_print.render lowered.file in
  ignore (Qec_text_input.parse contents);
  Source_layout.check_unchanged layout;
  Code_catalogs.check_unchanged catalogs;
  Artifact_io.replace_if_unchanged ~source_path:options.source ~source_before:before
    ~target_path:options.target ~target_before ~contents ();
  tell "Prepared %s (%d bytes); system compilation and proof remain separate." options.target
    (String.length contents)
