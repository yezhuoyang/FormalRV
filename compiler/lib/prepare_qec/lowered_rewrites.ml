(* The steps between the lowering of one attempt and its result: the declarations and preconditions that the output
   carries, and the optional rewrites of the lowered program.  `surgery-windows` lowers a program more than once; the
   first attempts are [quiet]. *)

open Stage_log

type source = {
  options : Prepare_options.t;
  catalogs : Code_catalogs.t;
  report : Qppm_specialize.report;
  contract : string; (* the source text whose specifications are carried *)
  entry : (string * Gexpr.idx option) option;
      (* `--entry-contract`: the entry gadget, and the program's width *)
  file : Qppm_ast.qppm_file;
  code : Code.block;
  layout : Code_layout.t option;
}

let numbers_of (report : Qppm_specialize.report) gadget =
  Option.value ~default:[] (List.assoc_opt gadget report.specialized_calls)

let declare_surgery (s : source) (file : Qec_ast.qec_file) =
  { file with fsurgery = Window_shapes.append_declarations file.fsurgery (Code_catalogs.carried s.catalogs) }

(* ---- `--requires`: the precondition of each gadget's specification, carried into the .qec ---- *)

let bind_entry (s : source) ~quiet (file : Qec_ast.qec_file) =
  match s.entry with
  | None -> file
  | Some (entry, dimension) ->
      Qppm_entry_contract.bind_dimension ~entry ~dimension file
      |> Qppm_entry_contract.specialize ~entry ~bindings:s.report.specialized ~on_drop:(fun clause ->
             if not quiet then
               say
                 "requires: gadget %s: conjunct not carried (its specialized constants leave the native \
                  integers): %s"
                 entry (Requires.clause_text clause))

let drop_false_at_calls ~quiet (file : Qec_ast.qec_file) =
  if not (Compact_layout.enabled ()) then file
  else begin
    let file, dropped = Qec_requires.drop_false_at_calls ~point:!Compact_layout.point file in
    if not quiet then
      List.iter
        (fun (gadget, conjunct) ->
          say "requires: gadget %s: conjunct false at a call after compact-layout, not carried: %s" gadget
            conjunct)
        dropped;
    file
  end

let carry_requires (s : source) ~quiet (file : Qec_ast.qec_file) =
  if not s.options.requires then file
  else begin
    let file, n =
      Qec_requires.attach ~fixed:(numbers_of s.report)
        ~globals:(if !(Optional_passes.specialize_requires.cell) then s.report.specialized else [])
        ~placed:!(Optional_passes.placed_requires.cell)
        ~source:s.contract file
    in
    let file = bind_entry s ~quiet file in
    if not quiet then say "Carried requires: %d gadgets" n;
    drop_false_at_calls ~quiet file
  end

(* `window-copies`: the values of a copy at the point, as `requires x = v` under the names of the lowered gadget *)
let carry_pins (s : source) ~quiet (file : Qec_ast.qec_file) =
  if !Split_residues.pins = [] then file
  else begin
    let normalized = Qppm_admission.source (Qppm_admission.prepare s.file) in
    let file, dropped = Split_residues.attach_pins ~source:s.file ~normalized !Split_residues.pins file in
    if not quiet then
      List.iter
        (fun (gadget, pin) ->
          say "window copies: pin %s of %s not carried (the lowered gadget has no such formal)" pin gadget)
        dropped;
    file
  end

(* ---- The optional rewrites, in their order ---- *)

let counted ~quiet enabled apply said (file : Qec_ast.qec_file) =
  if not (enabled ()) then file
  else begin
    let file, n = apply file in
    if not quiet then say said n;
    file
  end

let prefetch_magic ~quiet (file : Qec_ast.qec_file) =
  if not (Prefetch_magic.any_enabled ()) then file
  else begin
    let file, dropped = Prefetch_magic.apply file in
    if not quiet then
      List.iter (fun (gadget, why) -> say "prefetch-magic: `%s` left as it is: %s" gadget why) dropped;
    file
  end

let apply (s : source) ~(quiet : bool) (file : Qec_ast.qec_file) : Qec_ast.qec_file =
  declare_surgery s file |> carry_requires s ~quiet |> carry_pins s ~quiet
  (* its trips inherit the preconditions *)
  |> Spacelike_pass.apply
  |> counted ~quiet Merge_batches.enabled
       (Merge_batches.apply ~code:s.code ?layout:s.layout)
       "merge-batches: %d runs of surgeries became batches"
  |> counted ~quiet Defer_frames.enabled Defer_frames.apply
       "defer-frames: %d loops left their frame updates to a loop after them"
  |> counted ~quiet Factory_ancillas.enabled Factory_ancillas.apply
       "factory-ancillas: %d fix-ups took a block of their magic state"
  |> prefetch_magic ~quiet
