(* The optional rewrites of the `.qppm` program before it is lowered, in the order in which they run.  Each is off
   unless `--opt` selects it, and each says what it did. *)

open Stage_log

(* [contract]: the source text whose specifications the output carries (`--requires`); a rewrite that changes what a
   specification says changes this text too *)
type program = { contract : string; file : Qppm_ast.qppm_file }
type rewrite = { selected : unit -> bool; run : program -> program }

let run_selected (rewrites : rewrite list) (program : program) : program =
  List.fold_left (fun p r -> if r.selected () then r.run p else p) program rewrites

let on_file selected (run : Qppm_ast.qppm_file -> Qppm_ast.qppm_file) =
  { selected; run = (fun p -> { p with file = run p.file }) }

(* a rewrite that returns the program and how many places it changed *)
let counted selected apply said =
  on_file selected (fun file ->
      let file, n = apply file in
      say said n;
      file)

(* a rewrite that returns the program and its log *)
let logged selected apply name =
  on_file selected (fun file ->
      let file, log = apply file in
      say_each name log;
      file)

let say_kept pass = List.iter (fun (gadget, why) -> say "%s: %s kept: %s" pass gadget why)
let say_left pass = List.iter (fun (gadget, why) -> say "%s: %s left as it is: %s" pass gadget why)

(* The cat form (`--opt cat-cells`) reads each body as the front end wrote it, so it runs before everything else. *)
let cat_cells =
  on_file Cat_cells.enabled (fun file ->
      let file, r = try Cat_cells.apply file with Cat_cells.Refused message -> failwith message in
      say "%s" (Cat_cells.report_line r);
      file)

let root_inline =
  on_file Root_inline.enabled (fun file ->
      let file, r = Root_inline.apply file in
      say "root-inline: %d calls inlined (%s)" (List.length r.inlined) (String.concat ", " r.inlined);
      say_kept "root-inline" r.kept;
      file)

let semiclassical_readout =
  on_file Semiclassical_readout.enabled (fun file ->
      let file, r = Semiclassical_readout.apply file in
      say
        "semiclassical-readout: %d readouts read bit by bit, %d of them recycling the exponent's wires, %d \
         dropping a coherent copy"
        r.readouts r.recycled r.copies;
      say_each "semiclassical-readout" r.notes;
      file)

(* It restates the specifications, so that everything after it reads the one zone (CainXu2026, F22). *)
let zone_to_use point =
  {
    selected = Zone_to_use.enabled;
    run =
      (fun p ->
        Zone_to_use.point := point "zone-to-use";
        let contract, file, r = Zone_to_use.apply ~source:p.contract p.file in
        say
          "zone-to-use: zone %s, %d qubits reserved, %d a window, %d used; register %d wires to %d; %d \
           reservations restated"
          (if r.zone = "" then "-" else r.zone)
          r.reserved r.stride r.used r.before r.after r.restated;
        say_each "zone-to-use" r.notes;
        { contract; file });
  }

let compact_layout point =
  on_file Compact_layout.enabled (fun file ->
      Compact_layout.point := point "compact-layout";
      let file, r = Compact_layout.apply file in
      say "compact-layout: %d wires to %d, %d wires reset" r.before r.after r.resets;
      say_each "compact-layout" r.notes;
      file)

let case_rotations =
  on_file Case_rotations.enabled (fun file ->
      let file, n = Case_rotations.apply file in
      say "case-rotations: %d readout rows to one rotation per bit over the last %d outcomes" n
        !Case_rotations.keep;
      file)

(* It adds the item gadgets of the certified Clifford+T words; the staged compiler lowers every `ppmrot` to the walk
   of its word, so no opaque `ppm_rotate` reaches the system layer. *)
let rotation_synthesis =
  on_file Rotation_synthesis.enabled (fun file ->
      let file, r =
        try Rotation_synthesis.apply file
        with Rotation_synthesis.Unsupported message -> failwith ("rotation synthesis: " ^ message)
      in
      say
        "Rotation synthesis: %d requests over %d axis shapes; %d item gadgets of the certified Clifford+T \
         words (depths 1-%d; deeper requests are empty)"
        r.requests r.shapes r.items Rotation_synthesis.max_depth;
      file)

let carry_fold =
  on_file Carry_fold.enabled (fun file ->
      let file, r = Carry_fold.apply file in
      say "carry-fold: %d adders run no carry CNOT onto the next cell (%s)" (List.length r.adders)
        (String.concat ", " r.adders);
      say_kept "carry-fold" r.skipped;
      file)

let data_quarters (f : Qppm_ast.qppm_file) =
  let bodies = Option.to_list f.prog_body @ List.map (fun (g : Qppm_ast.gadget) -> g.gbody) f.gadgets in
  List.fold_left (fun n body -> n + Pbc_frame.data_quarters body) 0 bodies

(* Quarters without a condition become a Clifford frame that the compiler tracks. *)
let clifford_frames =
  let run { contract; file } =
    let r = Clifford_frames.apply ~source:contract file in
    say
      "clifford-frames: %d quarters absorbed, %d re-emitted at boundaries, %d cancelled, %d measurements \
       conjugated"
      r.report.absorbed r.report.materialized r.report.cancelled r.report.conjugated_measurements;
    say_left "clifford-frames" r.refused;
    if !(Optional_passes.frame_families.cell) || !(Optional_passes.frame_contracts.cell) then
      say
        "frame families: %d families, %d selections, %d split reads; %d gadgets export, %d copies; static \
         data quarters %d -> %d"
        r.report.families r.report.selections r.report.splits (List.length r.exports) (List.length r.copies)
        (data_quarters file) (data_quarters r.file);
    if r.exports <> [] || r.copies <> [] then
      say "frame families: exports %s; copies %s"
        (String.concat ", " (List.map (fun (g, n) -> Printf.sprintf "%s (%d quarters)" g n) r.exports))
        (if r.copies = [] then "none"
         else String.concat ", " (List.map (fun (c, g) -> c ^ " of " ^ g) r.copies));
    { contract; file = r.file }
  in
  { selected = Clifford_frames.enabled; run }

(* Quarters under a record become a Clifford frame that the program tracks at run time. *)
let record_frames =
  let run { contract; file } =
    let r = Record_frames.apply ~source:contract file in
    say
      "record-frames: %d quarters joined a frame, %d operations conjugated (%d with record-selected factors, \
       %d as two guarded measurements), %d frames executed at a boundary"
      r.absorbed r.conjugated r.selected r.branched r.flushed;
    say_left "record-frames" r.refused;
    { contract; file = r.file }
  in
  { selected = Record_frames.enabled; run }

let interleave_carry =
  on_file Interleave_carry.enabled (fun file ->
      let file, trees = Interleave_carry.apply file in
      say "interleave-carry: %d carry trees interleaved (%s)" (List.length trees) (String.concat ", " trees);
      file)

(* The trailing carry CNOTs of a ripple chain run one cell late. *)
let carry_ahead =
  let run p =
    if Spacelike_pass.enabled () then
      failwith "--opt carry-ahead and --opt pipeline-carry rewrite the same loops; select one";
    let file, log = Carry_ahead.apply ~source:p.contract p.file in
    say_each "carry-ahead" log;
    { p with file }
  in
  { selected = Carry_ahead.enabled; run }

let defer_fixups point =
  on_file Defer_fixups.enabled (fun file ->
      let file, r = Defer_fixups.apply ~point file in
      say "defer-fixups: %d fix-ups joined a later phaseup, %d kept in place" r.deferred (List.length r.kept);
      say_kept "defer-fixups" (List.sort_uniq compare r.kept);
      file)

(* The gadgets that release the wandering wire state a precondition, which `reset-read` reads. *)
let half_lookup_specs =
  {
    selected = Half_lookup.enabled;
    run = (fun p -> { p with contract = p.contract ^ Half_lookup.spec_text p.file });
  }

let rank_copies options =
  logged Rank_copies.enabled
    (fun file ->
      Rank_copies.point := Prepare_options.needed_point options "rank-copies";
      Rank_copies.apply file)
    "rank-copies"

let shape_copies options =
  logged Shape_copies.enabled
    (fun file ->
      Shape_copies.point := Prepare_options.needed_point options "shape-copies";
      Shape_copies.apply file)
    "shape-copies"

(* A grid of trips that are diagonal on the data register runs as layers of parallel trips: the same pairs in another
   order. *)
let grid_layers =
  on_file Grid_layers.enabled (fun file ->
      let file, r = Grid_layers.apply file in
      say "Grid layers: %d grids laid out as parallel layers" r.grids;
      List.iter (fun (g, why) -> say "Grid layers: %s keeps a nest: %s" g why) (List.rev r.skipped);
      file)

(* [scalars]: the values of `--specialize`, which belong to the point of every rewrite that reads one *)
let in_order (options : Prepare_options.t) (scalars : (string * int) list) : rewrite list =
  let needed pass = scalars @ Prepare_options.needed_point options pass in
  let point = scalars @ Prepare_options.point_numbers options in
  [
    root_inline;
    (* before rotation synthesis, which counts the requests that this changes *)
    semiclassical_readout;
    zone_to_use needed;
    compact_layout needed;
    counted Gradient_readout.enabled Gradient_readout.apply
      "gradient-readout: %d readouts add onto a phase gradient";
    case_rotations;
    counted Ancilla_rotations.enabled Ancilla_rotations.apply
      "ancilla-rotations: %d rotations run on ancillas";
    rotation_synthesis;
    counted Pauli_autoccz.enabled Pauli_autoccz.apply
      "pauli-autoccz: %d windows of seven rotations became one AutoCCZ consumption";
    carry_fold;
    clifford_frames;
    record_frames;
    interleave_carry;
    carry_ahead;
    counted Read_frames.enabled Read_frames.apply
      "read-frames: %d X readouts with no reset took the frame pair";
    counted Merge_grids.enabled Merge_grids.apply "merge-grids: %d pairs of phase grids merged";
    counted
      (fun () -> Pending_release.enabled () && Half_lookup.enabled ())
      (Half_lookup.apply_pending ~point)
      "half-lookup with pending-release: %d lookups left every correction to the next phaseup";
    counted Pending_release.enabled (Pending_release.apply ~point)
      "pending-release: %d releases left their corrections to the next phaseup";
    counted Half_lookup.enabled Half_lookup.apply "half-lookup: %d lookups run over half products";
    defer_fixups point;
    half_lookup_specs;
    counted Parallel_copies.enabled Parallel_copies.apply
      "parallel-copies: %d nests start their separate trips together";
    counted Toggle_fold.enabled Toggle_fold.apply "toggle-fold: %d readouts took a frame instead of a CNOT";
    rank_copies options;
    shape_copies options;
    grid_layers;
  ]

(* After the copies of gadgets ([Gadget_copies]). *)
let last : rewrite list =
  [
    on_file Written_out.enabled (fun file ->
        match Written_out.apply file with
        | Some written ->
            say "written-out: %d gadgets" (List.length written.gadgets);
            written
        | None ->
            say "written-out: the program keeps its loops";
            file);
    counted Loops_from_zero.enabled Loops_from_zero.apply "loops-from-zero: %d loops written so";
    counted Wires_in_range.enabled Wires_in_range.apply
      "wires-in-range: %d indices rewritten or blocks dropped";
  ]
