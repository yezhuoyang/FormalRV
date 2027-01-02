(* The optional passes of .qppm -> .qec, selected by name (docs/design/QPPM_TO_QEC_PASSES.md §8.5).

   Every optional pass is off by default and selected on the command line: `prepare_qec --opt NAME`
   (repeatable), `r1_corpus_oracle --opt NAME`.  Each has one cell here; R1 and the pass modules read
   the cell, never the environment.

   Where a pass has an environment variable, the variable still selects it, so scripts that
   set it keep working while they move to `--opt`.  It is a deprecated alias: `aliases_in_use` names
   the ones set, and `prepare_qec` reports them.

   `autoccz` makes the CCZ and Toffoli fusions consume an AutoCCZ state when the code has positive
   uniform logical X and Z representatives at k = 1 (`Ccz_lowering.lower_autoccz`); otherwise they keep
   the plain CCZ state (§8.5). *)

type t = { name : string; alias : string; ir : string; rewrite : string; cell : bool ref }

let alias_set alias = Sys.getenv_opt alias = Some "1"
let make name alias ir rewrite = { name; alias; ir; rewrite; cell = ref (alias_set alias) }

let synth_rotations =
  make "synth-rotations" "FORMALRV_SYNTH_ROTATIONS" "QPPM"
    "item gadgets of the certified Clifford+T words; the staged compiler lowers every ppmrot to the word \
     walk for its depth"

let grid_layers =
  make "grid-layers" "FORMALRV_GRID_LAYERS" "QPPM"
    "a grid of trips diagonal on the data register, each data index naming one of its two binders, runs as \
     layers of parallel trips"

let split_residues =
  make "split-residues" "FORMALRV_SPLIT_RESIDUES" "QPPM"
    "a choice by `e mod k` on a gadget's formals becomes a literal: copies of the gadget under the residues \
     its calls establish, loops reaching such a formal unrolled by k in order"

let split_conditions =
  make "split-conditions" "FORMALRV_SPLIT_CONDITIONS" "QPPM"
    "a loop whose body reads `if k·v + c < y then a else b` of its binder v is split at the threshold into \
     the trips that read a and those that read b, in order (an adder's operand and its zero padding become \
     one wire a loop)"

let written_out =
  make "written-out" "FORMALRV_WRITTEN_OUT" "QPPM"
    "a program of at most 4,000 statements without its loops, its index conditions and its arguments: every \
     trip written, the arm that is taken, and a copy of a gadget for every list of arguments"

let loops_from_zero =
  make "loops-from-zero" "FORMALRV_LOOPS_FROM_ZERO" "QPPM"
    "a loop that starts at an expression of other indices, or that counts down, counts up from zero: the \
     same trips in the same order"

let wires_in_range =
  make "wires-in-range" "FORMALRV_WIRES_IN_RANGE" "QPPM"
    "in a program whose width is a number: a wire that would leave the register only on trips that do not \
     run (`q[i+1]` under `if i < 3` in a loop of four) is written modulo one more than its greatest value on \
     the trips that do, and so is an index that is a difference, without a part below zero"

let clone_by_value =
  make "clone-by-value" "FORMALRV_CLONE_BY_VALUE" "QPPM"
    "a gadget whose formal reaches a data-qubit address gets a copy per closed parameter expression its \
     calls pass; short literal loops reaching an address are unrolled (placement by regions)"

let literal_choices =
  make "literal-choices" "FORMALRV_LITERAL_CHOICES" "QPPM"
    "with a pass that copies gadgets: a choice whose condition is a number in a copy or in an unrolled trip \
     is the arm taken, so no copy is made for a call no trip makes"

let clone_fan_widths =
  make "clone-fan-widths" "FORMALRV_CLONE_FAN_WIDTHS" "QPPM"
    "a gadget whose formal bounds a fan-out (the loop `fuse-fanout` fuses) gets a copy per closed expression \
     its calls pass, so the family merge has a literal size"

let window_copies =
  make "window-copies" "FORMALRV_WINDOW_COPIES" "QPPM"
    "with --point FILE: a gadget whose formals reach the data address or the loop bounds of a Z product gets \
     a copy for the values its calls pass at that point, when the census finds whole-orbit windows there; \
     each copy pins those values as `requires`; short loops reaching such a formal are unrolled"

let stream_z =
  make "stream-z" "FORMALRV_STREAM_Z" "QPPM"
    "a run of leaves reading a cold logical only as Z, beside hot operands, runs on a hot scratch copy: \
     split_z, the run with Z_cold as Z_scratch, erase_z_branch"

let fuse_toffoli =
  make "fuse-toffoli" "FORMALRV_FUSE_TOFFOLI" "VQEC"
    "Q(X_t) Z_t CCZ Q(X_t) becomes a Toffoli through one CCZ state, the target coupled in X"

let fuse_ccz =
  make "fuse-ccz" "FORMALRV_FUSE_CCZ" "VQEC"
    "seven pi/8 injections become CCZ-state teleportation with guarded CZ fixups"

let ccz_twist =
  make "ccz-twist" "FORMALRV_CCZ_TWIST" "VQEC"
    "with fuse-ccz or fuse-toffoli: the CZ fixups are absorbed into record-selected readouts"

let autoccz =
  make "autoccz" "FORMALRV_AUTOCCZ" "VQEC"
    "with fuse-ccz or fuse-toffoli: consume an AutoCCZ state; its CZ fixups become readout bases chosen by a \
     runtime if/else"

let batch =
  make "batch" "FORMALRV_QEC_BATCH" "QEC"
    "with ccz-twist: the three commuting twisted readouts become one mergebatch"

let parallel_toffoli =
  make "parallel-toffoli" "FORMALRV_PARALLEL_TOFFOLI" "QEC"
    "independent fused Toffolis are wrapped in one-trip loops (a scheduling hint)"

let uniform_fixups =
  make "uniform-fixups" "FORMALRV_UNIFORM_FIXUPS" "QEC"
    "with fuse-ccz or fuse-toffoli: the data measurements of each CZ fixup run whether or not it is needed \
     (an X and a Z readout of its fresh block make an unneeded one the identity), so that they can be \
     measured in parallel"

let fuse_hcxh = make "fuse-hcxh" "FORMALRV_FUSE_HCXH" "VQEC" "H_t CX(c,t) H_t becomes one lattice-surgery CZ"

let reset_read =
  make "reset-read" "FORMALRV_RESET_READ" "VQEC"
    "H, a Z readout and a conditional flip become a transversal X read and a reset to |0>"

let reset_read_linear =
  make "reset-read-linear" "FORMALRV_RESET_READ_LINEAR" "VQEC"
    "with reset-read: records told apart by a nonzero constant difference of their indices (`m[6i]`, \
     `m[6i+1]`), as the CX fusions tell theirs apart"

let reset_read_transported =
  make "reset-read-transported" "FORMALRV_RESET_READ_TRANSPORTED" "VQEC"
    "with reset-read: also its Clifford-transported orientation (`measure X q`, a guarded Z flip, then the H \
     sequence) and a guard written as a conditional frame, as the PSSPC stages print them"

let block_frames =
  make "block-frames" "FORMALRV_BLOCK_FRAMES" "VQEC"
    "with a layout and cat-measure: a quarter rotation whose factors are all on one block (ppmc's |Y+> \
     gadget, its two measurements and its frames) is not executed but composed into the block's run-time \
     Clifford frame (`frame clifford`, the premise clifford_frame at the system stage), and every cat-state \
     measurement is made `via frame`, at its cats' declared weight (IonQ, \
     docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, \"Run-time block frames\")"

let fuse_cx_pair =
  make "fuse-cx-pair" "FORMALRV_FUSE_CX_PAIR" "VQEC"
    "CX(c,t) CX(c,u) with a merged Z_c frame becomes one CNOT with target X_t X_u"

let fuse_cx =
  make "fuse-cx" "FORMALRV_FUSE_CX" "VQEC"
    "the three-quarter-rotation CX pattern becomes a lattice-surgery CNOT"

let fuse_cz = make "fuse-cz" "FORMALRV_FUSE_CZ" "VQEC" "the CZ pattern becomes a lattice-surgery CZ"

let transversal_autoccz =
  make "transversal-autoccz" "FORMALRV_TRANSVERSAL_AUTOCCZ" "VQEC"
    "with transversal-gates: a written-out AutoCCZ consumption couples each state block by a transversal \
     gate and reads it in Z; its X readouts and their frames go"

let transversal_ghz =
  make "transversal-ghz" "FORMALRV_TRANSVERSAL_GHZ" "VQEC"
    "with transversal-gates and fuse-fanout: a table word is written through a measurement-prepared GHZ copy \
     of the control and one transversal CX per set bit"

let toggle_fold =
  make "toggle-fold" "FORMALRV_TOGGLE_FOLD" "QPPM"
    "a CNOT right before an X readout of its target folds into a Z frame on its control (a lookup node's \
     second toggle)"

let semiclassical_readout =
  make "semiclassical-readout" "FORMALRV_SEMICLASSICAL_READOUT" "QPPM"
    "a coherent inverse Fourier readout and the Z readout after it are read bit by bit, each controlled \
     phase a rotation guarded by the earlier outcome"

let recycle_exponent =
  make "recycle-exponent" "FORMALRV_RECYCLE_EXPONENT" "QPPM"
    "with semiclassical-readout: each exponent window is prepared, used by its multiplication and read \
     before the next, on the same wires"

let drop_read_copies =
  make "drop-read-copies" "FORMALRV_DROP_READ_COPIES" "QPPM"
    "with semiclassical-readout: a readout's coherent copy of its outcome onto wires nothing else names is \
     dropped; the record keeps the outcome"

let merge_grids =
  make "merge-grids" "FORMALRV_MERGE_GRIDS" "QPPM"
    "two phase grids in a row on the same wires become one, its guards the XOR of both tables"

let pending_release =
  make "pending-release" "FORMALRV_PENDING_RELEASE" "QPPM"
    "read at the --specialize values and --point FILE: a power-product release keeps its phase corrections \
     as a table the next phaseup on that address applies"

let defer_fixups =
  make "defer-fixups" "FORMALRV_DEFER_FIXUPS" "QPPM"
    "read at --point FILE: an in-place CZ fix-up of a measured uncomputation joins a later phaseup grid with \
     a cell on its two wires, when nothing in between has an X factor on them"

let parallel_copies =
  make "parallel-copies" "FORMALRV_PARALLEL_COPIES" "QPPM"
    "the CNOT trips of a nest that touch separate wires start together, so a decoder level costs one CNOT"

let half_lookup =
  make "half-lookup" "FORMALRV_HALF_LOOKUP" "QPPM"
    "a lookup over one full power product runs over two half products, a wandering AND per entry that needs \
     both"

let defer_frames =
  make "defer-frames" "FORMALRV_DEFER_FRAMES" "QEC"
    "the Pauli frame updates of a loop's trips move to a loop of their own right after it, when every later \
     operation on their blocks commutes with them and no later trip writes their records"

let factory_ancillas =
  make "factory-ancillas" "FORMALRV_FACTORY_ANCILLAS" "QEC"
    "a fix-up's fresh |+> logical ancilla is a block of the magic state its teleport has just read in the X \
     basis, with a frame Z on that readout's outcome"

let merge_batches =
  make "merge-batches" "FORMALRV_MERGE_BATCHES" "QEC"
    "a run of complete surgeries on commuting products, one right after the other, becomes one mergebatch: \
     one set of rounds, each parent extracted once"

let boundary_contacts =
  make "boundary-contacts" "FORMALRV_BOUNDARY_CONTACTS" "QEC"
    "with merge-batches: products that touch a shared block with different Paulis join a batch when they \
     commute overall, so their contacts on that block's different boundaries run in the same rounds, ordered \
     only on the qubits they share"

let transversal_s =
  make "transversal-s" "FORMALRV_TRANSVERSAL_S" "VQEC"
    "a |Y+> quarter rotation of a Z logical on a k = 1 code that declares S or Sdg as a gate without a move \
     is that gate and one round: no port, no merge, no record"

let cat_cells =
  make "cat-cells" "FORMALRV_CAT_CELLS" "QPPM"
    "a .qppm compiled with the standard form (each Toffoli through |AutoCCZ> or |CCZ>) has its templates \
     read back and selected again in the cat form (TofAndOpen, as `prepare_mapped_qppm --and-open` selects \
     them from the source): each Toffoli window the AND cell, which assumes a target in |0>, the X quarter \
     of a Hadamard coupled in X, two CNOTs from one control selected one by one, a Pauli between two equal \
     CNOTs conjugated; a body that is not the standard form's output is refused"

let root_inline =
  make "root-inline" "FORMALRV_ROOT_INLINE" "QPPM"
    "the program body's calls become their gadgets' bodies (FORMALRV_ROOT_INLINE_DEPTH levels, default 1), \
     so each phase is a statement of the program frame"

let zone_to_use =
  make "zone-to-use" "FORMALRV_ZONE_TO_USE" "QPPM"
    "with --point FILE: an address zone every window shares (`zoneBase` is its first parameter) takes one \
     window's zone, the bases above it move down, and its reservation `M*zoneStride(...)` is restated as \
     `zoneStride(...)` (CainXu2026 F22)"

let compact_layout =
  make "compact-layout" "FORMALRV_COMPACT_LAYOUT" "QPPM"
    "with --point FILE: the registers named by base parameters take only the wires they touch and share \
     wires where their top-level statements do not overlap; a reused wire is reset"

let rank_copies =
  make "rank-copies" "FORMALRV_RANK_COPIES" "QPPM"
    "with --point FILE: a recursion whose rank is a number at the point becomes one gadget per level, its \
     children ordinary calls"

let shape_copies =
  make "shape-copies" "FORMALRV_SHAPE_COPIES" "QPPM"
    "with --point FILE: a gadget whose formal reaches a loop bound gets a copy per value that formal has at \
     the point, so its items span numbers"

let clifford_frames =
  make "clifford-frames" "FORMALRV_CLIFFORD_FRAMES" "QPPM"
    "each gadget body keeps its unconditional quarter rotations as a compile-time Clifford frame: later \
     measurements are conjugated by it, the rest flushed at the body's boundaries (Pbc_frame)"

let frame_families =
  make "frame-families" "FORMALRV_FRAME_FAMILIES" "QPPM"
    "with or without clifford-frames: a loop whose trips leave commuting Cliffords on wires affine in its \
     index carries them as one frame family, a join whose arms leave different frames carries them selected \
     on its classical selector, and a loop over a literal range with piecewise-affine wires is split by \
     piece, so the frame crosses loops and joins (Pbc_frame ~families)"

let frame_contracts =
  make "frame-contracts" "FORMALRV_FRAME_CONTRACTS" "QPPM"
    "with clifford-frames or frame-families: each gadget exports the frame it leaves and its callers carry \
     it, read through the call's arguments, instead of the gadget materializing it at its exit \
     (Frame_contracts.across, shared with prepare_beverland_psspc)"

let frame_entries =
  make "frame-entries" "FORMALRV_FRAME_ENTRIES" "QPPM"
    "with frame-contracts: a gadget called under an incoming frame, families included, gets a copy \
     conjugated by it (at most 4 a gadget), so the frame crosses the call; a T or CCZ helper under the frame \
     is then measured on conjugated products"

let record_frames =
  make "record-frames" "FORMALRV_RECORD_FRAMES" "QPPM"
    "a record-guarded quarter rotation (a CZ fix-up) joins a run-time Clifford frame within its body: later \
     measurements are measured conjugated, with record-selected factors or record-chosen bases, the rest \
     executed at the body's boundaries"

let interleave_carry =
  make "interleave-carry" "FORMALRV_INTERLEAVE_CARRY" "QPPM"
    "Draper's carry tree runs its four level sweeps as two interleaved ones (G level s beside P level s + 1, \
     the uncomputed P level s + 1 beside C level s): about 4 log n Toffoli layers per addition, not 8 log n"

let pair_levels =
  make "pair-levels" "FORMALRV_PAIR_LEVELS" "QPPM"
    "with interleave-carry: the two levels of a trip of the interleaved carry tree are one gadget, the body \
     of the first level followed by the body of the second with its ancillas and scratch records after the \
     first's; the two loops are then statements of one unit, where joint-windows can measure their products \
     on a shared block in one window"

let carry_ahead =
  make "carry-ahead" "FORMALRV_CARRY_AHEAD" "QPPM"
    "a ripple chain whose trip ends in CNOTs runs each trip's CNOTs after the next trip's body, which reads \
     its products through them (the UMA half of a Cuccaro adder); not with pipeline-carry"

let carry_fold =
  make "carry-fold" "FORMALRV_CARRY_FOLD" "QPPM"
    "a measured Gidney adder runs no carry CNOT onto its next cell's operands: the CNOTs fold into that \
     cell's CCZ products, past the XOR cascade, and cancel in the reverse half"

let read_frames =
  make "read-frames" "FORMALRV_READ_FRAMES" "QPPM"
    "an X readout written with no reset (H, M(Z)) gains the frame pair that makes reset-read fire: the read \
     stays destructive and the wire returns to the read value"

let pauli_autoccz =
  make "pauli-autoccz" "FORMALRV_PAULI_AUTOCCZ" "QPPM"
    "seven pi/8 rotation helpers on the products of three commuting Pauli axes (PSSPC's external CCZ form) \
     become one AutoCCZ consumption on those axes"

let gradient_readout =
  make "gradient-readout" "FORMALRV_GRADIENT_READOUT" "QPPM"
    "a semiclassical readout's guarded rotations become one addition onto a phase gradient made once, its \
     angle set by the earlier outcomes"

let case_rotations =
  make "case-rotations" "FORMALRV_CASE_ROTATIONS" "QPPM"
    "a semiclassical readout's guarded rotations become one rotation per bit, an arm of a case over the last \
     m earlier outcomes; the deeper rotations are dropped (approximate transform)"

let ancilla_rotations =
  make "ancilla-rotations" "FORMALRV_ANCILLA_ROTATIONS" "QPPM"
    "a synthesised Z rotation runs its word on a fresh ancilla and is teleported onto its wire by one Z-Z \
     coupling, with a correction of twice the angle on the other outcome, down to a Pauli frame"

let record_fanout =
  make "record-fanout" "FORMALRV_RECORD_FANOUT" "VQEC"
    "a row of CZs or CNOTs from one control, each guarded by its own parity, becomes the parities and one \
     product whose members those records select (`mask=record`)"

let transversal_gates =
  make "transversal-gates" "FORMALRV_TRANSVERSAL_GATES" "VQEC"
    "with fuse-cx or fuse-cz: a fused CX or CZ between logical 0 of two data blocks of one k = 1 code whose \
     transversal gate is certified (Sysc_transversal) becomes `transversal CX`/`CZ` and one syndrome round \
     per physical layer of each block; with fuse-ccz or fuse-toffoli, each port of the CCZ state couples by \
     transversal CX (XCX for the Toffoli target) and is read out in Z, as does the port of a Z or X quarter \
     rotation or T injection; a fused CX pair is one transversal CX per target, and a nondestructive Z or X \
     measurement of a data block a |0> port, CX or XCX into it and its readout; the rotated surface code \
     gains its built-in H̄ (docs/design/TRANSVERSAL_GATES.md)"

let fuse_h = make "fuse-h" "FORMALRV_FUSE_H" "VQEC" "R(Z) R(X) R(Z) becomes H through one |+> block"

let fuse_fanout =
  make "fuse-fanout" "FORMALRV_FUSE_FANOUT" "VQEC"
    "a loop of guarded CX with one control becomes one fan-out CNOT over the family"

let cover_gates =
  make "cover-gates" "FORMALRV_COVER_GATES" "VQEC"
    "a logical X row that is a product of X alone is reached through a block laid over its support \
     (docs/design/COVER_ACCESS_PROPOSAL.md): a measurement of such a row, or of a product of rows named by \
     numbers, is a fresh chain in |+>, `transversal CX` from it onto the rows, the rounds of both blocks and \
     the chain's X readout; a fused CX or CX pair onto such rows is the same chain joined to the control by \
     one Z product; with reset-read, the X readout of a qubit of a block with several logical qubits is that \
     measurement, a Z measurement and a frame"

let transversal_cx =
  make "transversal-cx" "FORMALRV_TRANSVERSAL_CX" "VQEC"
    "the pass chain's part of transversal-gates (which the chain does not lower): a fused CX between logical \
     0 of two data blocks of one k = 1 code whose transversal CX is certified is `transversal CX` and one \
     syndrome round per physical layer of each block; under a layout, where the blocks' family has that code"

let cover_fanout =
  make "cover-fanout" "FORMALRV_COVER_FANOUT" "VQEC"
    "with cover-gates: a loop of guarded CX with one control onto logical X rows of one block, the rows \
     numbers in the loop, becomes one covering block laid over the union of the rows, its CNOT gates under \
     the guards (docs/design/COVER_ACCESS_PROPOSAL.md, D)"

let dead_port_read =
  make "dead-port-read" "FORMALRV_DEAD_PORT_READ" "VQEC"
    "an X or Z measurement of a port with no later use becomes a transversal readout of its block"

let port_read_any_k =
  make "port-read-any-k" "FORMALRV_PORT_READ_ANY_K" "VQEC"
    "the transversal port readouts also at k > 1 (a port uses logical 0 of its own fresh block)"

let gadget_read =
  make "gadget-read" "FORMALRV_GADGET_READ" "VQEC"
    "under a family layout too, the block a fused CX, CZ, H or fan-out CNOT prepares for itself is read out \
     transversally, as it is without a layout"

(* Whether a fused gadget reads its own block x out transversally (R1 `lower_fused` and
   `rv_readout`, the chain's `Alloc_blocks.readout_block`; Lean `LayoutRules.fusedBlock`, whose
   readout is `readoutBlock`): without a family layout always, and under a layout with
   `gadget-read`.  x is prepared by the gadget (|+>), measured last and never used again; under a
   layout it is a `LogicalAncilla` block of the ancilla code, as a port is (`dead-port-read`), so
   the readout band is the same representative's support.  Without the option the layout case
   keeps the one-body surgery it had (25 cat rounds and 25 rounds on a block released next). *)
let own_block_read ~(layout : 'a option) = layout = None || !(gadget_read.cell)

let pipeline_carry =
  make "pipeline-carry" "FORMALRV_PIPELINE_CARRY" "QEC"
    "a loop carrying one block between trips becomes teleported trips"

let surgery_windows =
  make "surgery-windows" "FORMALRV_SURGERY_WINDOWS" "QEC"
    "a loop of single-product measurements whose labels form complete whole orbits of the code's declared \
     symmetry is measured by one surgery window per block (cap FORMALRV_WINDOW_CAP products)"

let window_completion =
  make "window-completion" "FORMALRV_WINDOW_COMPLETION" "QEC"
    "with surgery-windows: a two-body product group is measured in every block by one window over the orbits \
     it touches, completed by dummy ports (each the identity up to a Pauli frame)"

let lp_windows =
  make "lp-windows" "FORMALRV_LP_WINDOWS" "QEC"
    "with surgery-windows, for a data code declared with a canonical logical basis: a window is a thickened \
     hypergraph-surgery gadget (Lp_surgery; FORMALRV_LP_LAYERS layers, FORMALRV_LP_COPIES parallel bridge \
     copies) and measures the products of the trips that fall in a block, whatever their labels: no whole \
     orbit and no completion"

let window_runs =
  make "window-runs" "FORMALRV_WINDOW_RUNS" "QEC"
    "with lp-windows: the windows of a run of data blocks that repeat block after block (the same labels, \
     the trips and ports shifted) are written as one loop over the run, their bands pitched in its variable \
     and their outcome bits side by side in trip order, so a loop that reads them is not cut inside the run"

let unroll_levels =
  make "unroll-levels" "FORMALRV_UNROLL_LEVELS" "QEC"
    "with surgery-windows: a loop of at most FORMALRV_UNROLL_LEVELS_MAX (64) literal trips whose index is in \
     an exponent of an operand, or in the bound of a loop inside it (the levels of a copy tree, of a power \
     product, the layers of a phase grid), is written out trip by trip, and a loop whose body runs only on \
     an interval of its trips is that interval's loop; the loops inside have operands affine in their own \
     index and can be windows"

let literal_families =
  make "literal-families" "FORMALRV_LITERAL_FAMILIES" "QEC"
    "in a program whose calls all pass rv_database through from the program's 0: the members of a family \
     merge and the block range of its extraction are written without rv_database, so a gadget copy with \
     literal formals names literal blocks and labels (the staged compiler's cat-labels reads them)"

let commuting_groups =
  make "commuting-groups" "FORMALRV_COMMUTING_GROUPS" "QEC"
    "with surgery-windows: a loop whose trips share an operand is cut into the loops of its groups wherever \
     every statement before the cut commutes with every statement after it at any other trip (no common \
     operand, or the same Pauli letter on it; bands and fresh blocks a trip's own, no store into a source \
     register); a group whose own trips are independent can then be windows, and the others keep their order"

let port_lanes =
  make "port-lanes" "FORMALRV_PORT_LANES" "QEC"
    "with surgery-windows: the fresh blocks a trip of a windowed loop allocates together and then names one \
     at a time (the two ancillas of a fix-up) are laid out lane by lane, the first blocks of all trips and \
     then the second, so that the windows and loops over one lane are on a band of blocks of their own; an \
     allocation named as a band of several blocks (a CCZ state) keeps its trips side by side"

let trip_bodies =
  make "trip-bodies" "FORMALRV_TRIP_BODIES" "QEC"
    "with surgery-windows: consecutive groups of a windowed loop that are not windows and name no data wire \
     (the readouts of a Toffoli's three ports, the measurements of a fix-up's two ancillas) stay the body of \
     one loop while its trips are independent, so that a trip's measurements on different blocks are \
     scheduled together; without it every group is a loop of its own"

let data_first =
  make "data-first" "FORMALRV_DATA_FIRST" "QEC"
    "with surgery-windows: the groups of a windowed loop whose trips are independent are put in the order: \
     the preparations of fresh blocks, the groups that act on a data wire, the groups on fresh blocks alone, \
     the frame updates; a group moves only past groups it commutes with in its own trip (they share no \
     record and no block, or act on a shared wire with the same Pauli letter), so the three fix-ups of a \
     Toffoli layer have their windows one after another and their measurements off the data in one loop, \
     where each fix-up waited for the frame updates of the one before"

let source_stores =
  make "source-stores" "FORMALRV_SOURCE_STORES" "QEC"
    "with commuting-groups: a loop that stores an outcome into a source register is cut as well, when the \
     cell is its trip's own (one affine form a register) and every read of that register in the loop is of \
     the trip's own cell; without the option such a loop is left serial (the release of a product of address \
     bits: a Hadamard, a measurement stored for the phase fix-up, and a fix-up that shares the level's \
     address bit)"

let cat_measure =
  make "cat-measure" "FORMALRV_CAT_MEASURE" "QEC"
    "every logical product measurement is a cat-state measurement on the representative a --codes-from \
     catalog's `cat` declaration gives: a product on one block or on two (stitched by FORMALRV_CAT_STITCH \
     Bell pairs, default 4), on three through a hole of a layout's block (a relay), a data wire's logical \
     qubit written out as one arm a residue (Cat_measure_pass; docs/design/CAT_STATE_BLOCKS_PROPOSAL.md)"

let literal_base =
  make "literal-base" "FORMALRV_LITERAL_BASE" "QEC"
    "where every call passes the data base address through from the program's 0, every statement of a gadget \
     names its data wires without it (frames, merges, splits and measurements, as literal-families writes a \
     family merge's members): a statement on a wire of literal or loop-indexed position then names its \
     blocks, and the staged compiler places a call by the blocks it touches, not by the whole register"

let magic_chunks =
  make "magic-chunks" "FORMALRV_MAGIC_CHUNKS" "QEC"
    "with surgery-windows: a loop of literal bounds whose trips each request magic states is cut into \
     consecutive loops of at most FORMALRV_MAGIC_CHUNK_SIZE requests (the machine's factories): the same \
     trips in the same order, each loop with its own windows, so that the ancilla blocks of the trips whose \
     states the factories have not yet made are not held"

let joint_windows =
  make "joint-windows" "FORMALRV_JOINT_WINDOWS" "QEC"
    "with surgery-windows and lp-windows: two consecutive windowed loops of a unit that share no wire, no \
     fresh block and no band are written group by group, side by side, and where both have a window on one \
     data block that is not part of a run of blocks, the two are one window that measures the products of \
     both (logically disjoint: the loops share no wire)"

let masked_fixups =
  make "masked-fixups" "FORMALRV_MASKED_FIXUPS" "QEC"
    "with surgery-windows and lp-windows, without uniform-fixups: a fix-up under the outcome that selects it \
     (`when c[..]:` a fresh block in |+>, its two products with the data, its readout, the frames) is \
     written with its two products under that outcome as a selector, the fresh block and its readout outside \
     the condition and the frames under it; the products of the trips on a data block are then one window \
     whose products are each measured or left out by a record bit"

let shared_ports =
  make "shared-ports" "FORMALRV_SHARED_PORTS" "QEC"
    "with surgery-windows and lp-windows: a fresh block that each trip of a windowed loop allocates alone, \
     prepares, measures in products with data wires and reads out (the ancilla of a fix-up) is a label of a \
     block that the trips of an interval share: the trips whose products are on the same data blocks are an \
     interval, its block is prepared once, a window of a data block has the blocks of its intervals as ports \
     with a product on each label, and the readouts of a block's labels are one window on it"

let trip_outcomes =
  make "trip-outcomes" "FORMALRV_TRIP_OUTCOMES" "QEC"
    "with surgery-windows and lp-windows: the outcome bits of the windows of one product group are one band \
     in trip order (where every trip of the group is in a window and no window lists other products), so \
     that a loop that reads them, or a selector under which another group's products are, has one affine bit \
     over the whole loop and is not cut at the windows' ends"

let merge_windows =
  make "merge-windows" "FORMALRV_MERGE_WINDOWS" "QEC"
    "a product group outside any loop, every factor a literal logical of a declared code without a symmetry, \
     is measured by one surgery window: the merged code's rounds replace the cat-state product measurements \
     and the merged block's extraction"

let site_bounds =
  make "site-bounds" "FORMALRV_SITE_BOUNDS" "QEC"
    "under a layout: the call-site facts of a gadget (Site_facts) are also proposed from the bounded \
     endpoints of its loop wires, the bounded part of an unknown footprint and the ranges its callers pass \
     for scaled or passed-on formals, are proved with the finite interval prover and at proved-empty sites, \
     and are iterated while they change; each is still proved at every reachable call site"

let family_extents =
  make "family-extents" "FORMALRV_FAMILY_EXTENTS" "QEC"
    "under a layout: a gadget placed in a code family carries the upper end of its data footprint as a \
     `requires` conjunct, quantified over the trips it was bounded over (the lower end is always carried)"

let merge_phase =
  make "merge-phase" "FORMALRV_MERGE_PHASE" "QEC"
    "under a layout: a merge with a block of a code that declares check phases extracts, of that block, only \
     its phase of period one (`extract ... phase=NAME`); the block's other phases stay on their own period"

let placed_requires =
  make "placed-requires" "FORMALRV_PLACED_REQUIRES" "QEC"
    "with --requires: a spec's placement variable (`∀ base < dim` in its header, no formal of the gadget) is \
     carried as the lowered gadget's data base `rv_database`, the shift its calls embed it at; without the \
     option the conjunct keeps the name `base`, which the lowered gadget does not have"

let specialize_requires =
  make "specialize-requires" "FORMALRV_SPECIALIZE_REQUIRES" "QEC"
    "with --requires and --specialize: a carried conjunct reads the program parameters --specialize fixed as \
     their values (the lowered program no longer declares them, so without the option they stay names the \
     scheduler's facts cannot use); a gadget's own formal of the same name is not replaced"

let prefetch_requests =
  make "prefetch-requests" "FORMALRV_PREFETCH_REQUESTS" "QEC"
    "with prefetch-magic: a gadget's first top-level magic request moves to its callers even when statements \
     come before it"

let prefetch_magic =
  make "prefetch-magic" "FORMALRV_PREFETCH_MAGIC" "QEC"
    "a gadget whose body opens with its magic request receives the state from its caller (`magic_in`)"

(* In R1's priority order (docs/design/QPPM_TO_QEC_PASSES.md §8.5), the QPPM pass first and the
   QEC pass last. *)
let all =
  [
    cat_cells;
    root_inline;
    semiclassical_readout;
    recycle_exponent;
    drop_read_copies;
    gradient_readout;
    case_rotations;
    ancilla_rotations;
    zone_to_use;
    compact_layout;
    rank_copies;
    shape_copies;
    synth_rotations;
    merge_grids;
    pending_release;
    half_lookup;
    defer_fixups;
    parallel_copies;
    pauli_autoccz;
    clifford_frames;
    frame_families;
    frame_contracts;
    frame_entries;
    record_frames;
    interleave_carry;
    pair_levels;
    carry_ahead;
    carry_fold;
    read_frames;
    grid_layers;
    split_residues;
    split_conditions;
    written_out;
    loops_from_zero;
    wires_in_range;
    clone_by_value;
    literal_choices;
    clone_fan_widths;
    window_copies;
    stream_z;
    fuse_toffoli;
    fuse_ccz;
    ccz_twist;
    autoccz;
    batch;
    parallel_toffoli;
    uniform_fixups;
    fuse_hcxh;
    reset_read;
    reset_read_linear;
    reset_read_transported;
    block_frames;
    fuse_cx_pair;
    fuse_cx;
    fuse_cz;
    transversal_gates;
    transversal_s;
    transversal_autoccz;
    transversal_ghz;
    record_fanout;
    toggle_fold;
    fuse_h;
    fuse_fanout;
    transversal_cx;
    cover_gates;
    cover_fanout;
    dead_port_read;
    port_read_any_k;
    gadget_read;
    pipeline_carry;
    prefetch_magic;
    prefetch_requests;
    merge_batches;
    boundary_contacts;
    defer_frames;
    factory_ancillas;
    surgery_windows;
    window_completion;
    lp_windows;
    window_runs;
    unroll_levels;
    literal_families;
    commuting_groups;
    port_lanes;
    trip_bodies;
    data_first;
    source_stores;
    magic_chunks;
    literal_base;
    cat_measure;
    joint_windows;
    masked_fixups;
    shared_ports;
    trip_outcomes;
    merge_windows;
    site_bounds;
    family_extents;
    merge_phase;
    placed_requires;
    specialize_requires;
  ]

let unselectable : (string * string) list = []
let find name = List.find_opt (fun o -> String.equal o.name name) all

(* Select a pass by name, or say why it cannot be. *)
let select name =
  match (find name, List.assoc_opt name unselectable) with
  | None, _ ->
      Error
        (Printf.sprintf "unknown optional pass %s; known: %s" name
           (String.concat ", "
              (List.filter_map
                 (fun o -> if List.mem_assoc o.name unselectable then None else Some o.name)
                 all)))
  | Some _, Some why -> Error (Printf.sprintf "optional pass %s cannot be selected: %s" name why)
  | Some o, None ->
      o.cell := true;
      Ok ()

let selected () = List.filter (fun o -> !(o.cell)) all

(* The deprecated environment aliases that are set. *)
let aliases_in_use () = List.filter (fun o -> alias_set o.alias) all

let describe () =
  String.concat "\n"
    (List.map
       (fun o ->
         Printf.sprintf "  %-17s %-5s %s%s" o.name o.ir o.rewrite
           (if List.mem_assoc o.name unselectable then " [cannot be selected]" else ""))
       all)
