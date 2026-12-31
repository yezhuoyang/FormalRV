(* What a lowering did beyond its rules: the operations it fused, the blocks it laid over logical rows, and the side
   condition of each `reset-read`. *)

open Stage_log

let names = String.concat ", "

(* `cover-gates`: the statements that lay a block over logical rows, by the family of the block *)
let say_covers (file : Qec_ast.qec_file) =
  let bodies = file.body :: List.map (fun (g : Qec_ast.gadget) -> g.gbody) file.gadgets in
  let families =
    List.concat_map Qec_ast.cover_layers bodies |> List.map (fun (f : Qec_ast.lfactor) -> f.lfam)
  in
  let count family = List.length (List.filter (( = ) family) families) in
  if families <> [] then
    say "Covering blocks (pass chain): %d statements lay a block over logical rows (%s)%s"
      (List.length families)
      (names (List.map (fun f -> Printf.sprintf "%s %d" f (count f)) (List.sort_uniq compare families)))
      (match Alloc_state.cover_codes () with
      | [] -> ""
      | codes -> "; declared " ^ names (List.map (fun (c : Code.block) -> c.name) codes))

(* Every application of `reset-read` is proved from the preconditions of its own unit, or the output is refused. *)
let check_reset_reads (report : Qppm_specialize.report) (file : Qec_ast.qec_file) =
  if !Lower_fuse.reset_reads <> [] then begin
    let fixed unit_name = report.specialized @ Lowered_rewrites.numbers_of report unit_name in
    let requires = List.map (fun (g : Qec_ast.gadget) -> (g.gname, g.grequires)) file.gadgets in
    let lines, proved = Reset_read_check.report (Reset_read_check.check ~requires ~fixed ()) in
    List.iter (say "%s") lines;
    if not proved then
      failwith
        "`reset-read`: the read qubit of an application is not proved apart from a qubit its guarded body \
         names (lines above); the proof reads the gadget's carried preconditions (`--requires`): state the \
         one that separates them, or compile without the option"
  end

let say_chain (report : Qppm_specialize.report) (file : Qec_ast.qec_file) =
  let made = List.filter (fun (_, count) -> !count > 0) Lower_fuse.counts in
  if made <> [] then
    say "Fused (pass chain): %s" (names (List.map (fun (k, count) -> Printf.sprintf "%s %d" k !count) made));
  say_covers file;
  check_reset_reads report file

let say_rules () =
  if !Fused_ccz.fuse_ccz_enabled then say "Fused CCZ-state Toffolis: %d" !Fused_ccz.fused_ccz_count;
  if !Fused_toffoli.fuse_toffoli_enabled then
    say "Fused Toffolis (target coupled in X, no Hadamard): %d" !Fused_toffoli.fused_toffoli_count;
  if !Fused_fanout.fuse_fanout_enabled then say "Fused fan-out loops: %d" !Fused_fanout.fused_fanout_count;
  if !Fused_two_qubit.fuse_cx_enabled || !Fused_two_qubit.fuse_cz_enabled then
    say
      "Fused lattice-surgery blocks: CX %d, CZ %d (unproved symbolic operand separations kept as \
       obligations: %d)"
      !Fused_two_qubit.fused_cx_count !Fused_two_qubit.fused_cz_count
      !Fused_two_qubit.fused_cx_obligations;
  if !Fused_two_qubit.fuse_cx_pair_enabled then
    say "Fused CX pairs (one control, fan-out): %d" !Fused_two_qubit.fused_cx_pair_count;
  if !Fused_two_qubit.fuse_hcxh_enabled then
    say "H.CX.H fused as one CZ: %d" !Fused_two_qubit.fused_hcxh_count;
  if !Measurement_lowering.reset_read_enabled then
    say
      "Hadamard readouts as X read and reset: %d (guard bodies after the reset naming a wire not proved \
       distinct: %d)"
      !Measurement_lowering.reset_read_count
      !Measurement_lowering.reset_read_obligations

(* A gadget that is refused, an operation that is lost and a record without a writer each end the compile. *)
let check_complete (lowered : Rules1.result) =
  if Qec_ast.drops_lost lowered.drops <> 0 || lowered.drops.anc_unprepared <> 0 then
    failwith ("incomplete lowering: " ^ Qec_ast.drops_report lowered.drops);
  if lowered.unresolved <> [] then failwith ("unresolved record producers: " ^ names lowered.unresolved)

let check (lowering : Qec_lowering.lowering) (report : Qppm_specialize.report) (lowered : Rules1.result) =
  if lowered.refusals <> [] then
    failwith (String.concat "\n" (List.map (fun (name, reason) -> name ^ ": " ^ reason) lowered.refusals));
  (match lowering with
  | Qec_lowering.Chain -> say_chain report lowered.file
  | Qec_lowering.R1 _ -> say_rules ());
  check_complete lowered
