(* The lowering of one compile: the pass chain or the rule table R1, then the surgery windows over its result. *)

open Stage_log

(* The remarks on constructs that no Lean pass covers yet, printed and written with the output. *)
let open_proofs (lowering : Qec_lowering.lowering) (file : Qppm_ast.qppm_file) : string list =
  let chain = lowering = Qec_lowering.Chain in
  List.filter_map
    (fun (holds, status) -> if holds then Some status else None)
    [
      (chain && Qec_lowering.source_uses_s_accx file, Qec_lowering.s_accx_status);
      (chain && !(Optional_passes.reset_read.cell), Qec_lowering.reset_read_status);
      (chain && !(Optional_passes.record_fanout.cell), Qec_lowering.record_fanout_status);
      (Cat_cells.enabled (), Cat_cells.status);
    ]

type attempt = quiet:bool -> Rules1.result

(* `--opt cat-measure`: every measurement through a cat state, on the representatives that the catalogs' `cat` rows
   give.  A product on three blocks goes through a hole of a block of the layout. *)
let through_cat_states (s : Lowered_rewrites.source) (lowering : Qec_lowering.lowering) (lower : attempt) :
    attempt =
  if not (Cat_measure_pass.enabled ()) then lower
  else begin
    if lowering <> Qec_lowering.Chain then
      failwith "--opt cat-measure is lowered by the pass chain; an option selects R1";
    let holes family =
      match s.layout with Some families -> Code_layout.holes families family | None -> []
    in
    let through = Cat_measure_pass.lowerer ~holes ~catalog:(s.file.codes_decl, s.catalogs.surgery) lower in
    fun ~quiet ->
      let lowered, log = through ~quiet in
      if not quiet then List.iter (say "%s") log;
      lowered
  end

(* `--opt surgery-windows`: windows on whole orbits.  Their bands go in a tail of the gadget's frame, so the source is
   lowered again with each tail reserved.  `lp-windows` names the labels of the data code through its symmetry, which
   the output then declares. *)
let with_windows (s : Lowered_rewrites.source) (lower : attempt) : Rules1.result =
  if not (Window_affine.enabled ()) then lower ~quiet:false
  else begin
    let lowered, log =
      Surgery_windows_pass.lower_with_native_windows
        ~catalog:(s.file.codes_decl, s.catalogs.surgery)
        ~lower
        ~syms:(if !(Optional_passes.lp_windows.cell) then Code_catalogs.symmetries s.catalogs else [])
    in
    List.iter (say "%s") log;
    lowered
  end

(* `--opt literal-families` and `literal-base`: members and statements without `rv_database`, where every call passes
   it through from the program's 0 *)
let without_database (file : Qec_ast.qec_file) : Qec_ast.qec_file =
  List.fold_left
    (fun file pass ->
      let file, log = pass file in
      List.iter (say "%s") log;
      file)
    file
    [ Surgery_windows_pass.literal_families; Surgery_windows_pass.literal_base ]

let lower (s : Lowered_rewrites.source) : Qec_lowering.lowering * Rules1.result =
  (* a carry pipeline needs more records for its trips, which R1 reserves *)
  (if Spacelike_pass.enabled () then
     Statement_lowering.loop_record_need := fun p gadgets -> Spacelike_pass.record_need gadgets p);
  let lowering = Qec_lowering.lowering_of ~layout:s.layout in
  tell "Lowering with %s" (Qec_lowering.describe ?layout:s.layout lowering);
  List.iter (tell "  (%s)") (open_proofs lowering s.file);
  let attempt ~quiet =
    let lowered = Qec_lowering.compile_with lowering ?layout:s.layout s.code s.file in
    { lowered with file = Lowered_rewrites.apply s ~quiet lowered.file }
  in
  let lowered = with_windows s (through_cat_states s lowering attempt) in
  (lowering, { lowered with file = without_database lowered.file })
