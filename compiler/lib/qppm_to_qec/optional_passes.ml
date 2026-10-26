(* The optional passes of .qppm -> .qec, selected by name (docs/design/QPPM_TO_QEC_PASSES.md §8.5).

   Every optional pass is off by default and selected on the command line: `prepare_qec --opt NAME`
   (repeatable), `r1_corpus_oracle --opt NAME`.  Each has one cell here; R1 and the pass modules read
   the cell, never the environment.

   The environment variable that selected a pass before 2026-09-28 still selects it, so scripts that
   set it keep working while they move to `--opt`.  It is a deprecated alias: `aliases_in_use` names
   the ones set, and `prepare_qec` reports them.

   `autoccz` makes the CCZ and Toffoli fusions consume an AutoCCZ state when the code has positive
   uniform logical X and Z representatives at k = 1 (`Rules1.lower_autoccz`); otherwise they keep
   the plain CCZ state (§8.5). *)

type t = {
  name : string;
  alias : string;
  ir : string;
  rewrite : string;
  cell : bool ref;
}

let alias_set alias = Sys.getenv_opt alias = Some "1"

let make name alias ir rewrite = { name; alias; ir; rewrite; cell = ref (alias_set alias) }

let synth_rotations = make "synth-rotations" "FORMALRV_SYNTH_ROTATIONS" "QPPM"
  "item gadgets of the certified Clifford+T words; R2 lowers every ppmrot to the word walk for its depth"
let grid_layers = make "grid-layers" "FORMALRV_GRID_LAYERS" "QPPM"
  "a grid of trips diagonal on the data register, each data index naming one of its two binders, runs as layers of parallel trips"
let split_residues = make "split-residues" "FORMALRV_SPLIT_RESIDUES" "QPPM"
  "a choice by `e mod k` on a gadget's formals becomes a literal: copies of the gadget under the residues its calls establish, loops reaching such a formal unrolled by k in order"
let clone_by_value = make "clone-by-value" "FORMALRV_CLONE_BY_VALUE" "QPPM"
  "a gadget whose formal reaches a data-qubit address gets a copy per closed parameter expression its calls pass; short literal loops reaching an address are unrolled (placement by regions)"
let window_copies = make "window-copies" "FORMALRV_WINDOW_COPIES" "QPPM"
  "with --point FILE: a gadget whose formals reach the data address or the loop bounds of a Z product gets a copy for the values its calls pass at that point, when the census finds whole-orbit windows there; each copy pins those values as `requires`; short loops reaching such a formal are unrolled"
let stream_z = make "stream-z" "FORMALRV_STREAM_Z" "QPPM"
  "a run of leaves reading a cold logical only as Z, beside hot operands, runs on a hot scratch copy: split_z, the run with Z_cold as Z_scratch, erase_z_branch"
let fuse_toffoli = make "fuse-toffoli" "FORMALRV_FUSE_TOFFOLI" "VQEC"
  "Q(X_t) Z_t CCZ Q(X_t) becomes a Toffoli through one CCZ state, the target coupled in X"
let fuse_ccz = make "fuse-ccz" "FORMALRV_FUSE_CCZ" "VQEC"
  "seven pi/8 injections become CCZ-state teleportation with guarded CZ fixups"
let ccz_twist = make "ccz-twist" "FORMALRV_CCZ_TWIST" "VQEC"
  "with fuse-ccz or fuse-toffoli: the CZ fixups are absorbed into record-selected readouts"
let autoccz = make "autoccz" "FORMALRV_AUTOCCZ" "VQEC"
  "with fuse-ccz or fuse-toffoli: consume an AutoCCZ state; its CZ fixups become readout bases chosen by a runtime if/else"
let batch = make "batch" "FORMALRV_QEC_BATCH" "QEC"
  "with ccz-twist: the three commuting twisted readouts become one mergebatch"
let parallel_toffoli = make "parallel-toffoli" "FORMALRV_PARALLEL_TOFFOLI" "QEC"
  "independent fused Toffolis are wrapped in one-trip loops (a scheduling hint for R2)"
let uniform_fixups = make "uniform-fixups" "FORMALRV_UNIFORM_FIXUPS" "QEC"
  "with fuse-ccz or fuse-toffoli: the data measurements of each CZ fixup run whether or not it is needed (an X and a Z readout of its fresh block make an unneeded one the identity), so that they can be measured in parallel"
let fuse_hcxh = make "fuse-hcxh" "FORMALRV_FUSE_HCXH" "VQEC"
  "H_t CX(c,t) H_t becomes one lattice-surgery CZ"
let reset_read = make "reset-read" "FORMALRV_RESET_READ" "VQEC"
  "H, a Z readout and a conditional flip become a transversal X read and a reset to |0>"
let reset_read_linear = make "reset-read-linear" "FORMALRV_RESET_READ_LINEAR" "VQEC"
  "with reset-read: records told apart by a nonzero constant difference of their indices (`m[6i]`, `m[6i+1]`), as the CX fusions tell theirs apart"
let reset_read_source_store = make "reset-read-source-store" "FORMALRV_RESET_READ_SOURCE_STORE" "VQEC"
  "with reset-read (R1): the read's outcome is also stored in the source record register when that register is retained, as every other measurement's outcome is"
let reset_read_transported = make "reset-read-transported" "FORMALRV_RESET_READ_TRANSPORTED" "VQEC"
  "with reset-read: also its Clifford-transported orientation (`measure X q`, a guarded Z flip, then the H sequence) and a guard written as a conditional frame, as the PSSPC stages print them"
let fuse_cx_pair = make "fuse-cx-pair" "FORMALRV_FUSE_CX_PAIR" "VQEC"
  "CX(c,t) CX(c,u) with a merged Z_c frame becomes one CNOT with target X_t X_u"
let fuse_cx = make "fuse-cx" "FORMALRV_FUSE_CX" "VQEC"
  "the three-quarter-rotation CX pattern becomes a lattice-surgery CNOT"
let fuse_cz = make "fuse-cz" "FORMALRV_FUSE_CZ" "VQEC"
  "the CZ pattern becomes a lattice-surgery CZ"
let transversal_gates = make "transversal-gates" "FORMALRV_TRANSVERSAL_GATES" "VQEC"
  "with fuse-cx or fuse-cz: a fused CX or CZ between logical 0 of two data blocks of one k = 1 code whose transversal gate is certified (Sysc_transversal) becomes `transversal CX`/`CZ` and one syndrome round per physical layer of each block; with fuse-ccz or fuse-toffoli, each port of the CCZ state couples by transversal CX (XCX for the Toffoli target) and is read out in Z, as does the port of a Z or X quarter rotation or T injection; a fused CX pair is one transversal CX per target, and a nondestructive Z or X measurement of a data block a |0> port, CX or XCX into it and its readout; the rotated surface code gains its built-in H̄ (docs/design/TRANSVERSAL_GATES.md)"
let fuse_h = make "fuse-h" "FORMALRV_FUSE_H" "VQEC"
  "R(Z) R(X) R(Z) becomes H through one |+> block"
let fuse_fanout = make "fuse-fanout" "FORMALRV_FUSE_FANOUT" "VQEC"
  "a loop of guarded CX with one control becomes one fan-out CNOT over the family"
let dead_port_read = make "dead-port-read" "FORMALRV_DEAD_PORT_READ" "VQEC"
  "an X or Z measurement of a port with no later use becomes a transversal readout of its block"
let port_read_any_k = make "port-read-any-k" "FORMALRV_PORT_READ_ANY_K" "VQEC"
  "the transversal port readouts also at k > 1 (a port uses logical 0 of its own fresh block)"
let gadget_read = make "gadget-read" "FORMALRV_GADGET_READ" "VQEC"
  "under a family layout too, the block a fused CX, CZ, H or fan-out CNOT prepares for itself is read out transversally, as it is without a layout"
(* Whether a fused gadget reads its own block x out transversally (R1 `lower_fused` and
   `rv_readout`, the chain's `Lower_alloc.readout_block`; Lean `LayoutRules.fusedBlock`, whose
   readout is `readoutBlock`): without a family layout always, and under a layout with
   `gadget-read`.  x is prepared by the gadget (|+>), measured last and never used again; under a
   layout it is a `LogicalAncilla` block of the ancilla code, as a port is (`dead-port-read`), so
   the readout band is the same representative's support.  Without the option the layout case
   keeps the one-body surgery it had (25 cat rounds and 25 rounds on a block released next). *)
let own_block_read ~(layout : 'a option) = layout = None || !(gadget_read.cell)
let pipeline_carry = make "pipeline-carry" "FORMALRV_PIPELINE_CARRY" "QEC"
  "a loop carrying one block between trips becomes teleported trips"
let surgery_windows = make "surgery-windows" "FORMALRV_SURGERY_WINDOWS" "QEC"
  "a loop of single-product measurements whose labels form complete whole orbits of the code's declared symmetry is measured by one surgery window per block (cap FORMALRV_WINDOW_CAP products)"
let window_completion = make "window-completion" "FORMALRV_WINDOW_COMPLETION" "QEC"
  "with surgery-windows: a two-body product group is measured in every block by one window over the orbits it touches, completed by dummy ports (each the identity up to a Pauli frame)"
let merge_windows = make "merge-windows" "FORMALRV_MERGE_WINDOWS" "QEC"
  "a product group outside any loop, every factor a literal logical of a declared code without a symmetry, is measured by one surgery window: the merged code's rounds replace the cat-state product measurements and the merged block's extraction"
let site_bounds = make "site-bounds" "FORMALRV_SITE_BOUNDS" "QEC"
  "under a layout: the call-site facts of a gadget (Site_facts) are also proposed from the bounded endpoints of its loop wires, the bounded part of an unknown footprint and the ranges its callers pass for scaled or passed-on formals, are proved with the finite interval prover and at proved-empty sites, and are iterated while they change; each is still proved at every reachable call site"
let family_extents = make "family-extents" "FORMALRV_FAMILY_EXTENTS" "QEC"
  "under a layout: a gadget placed in a code family carries the upper end of its data footprint as a `requires` conjunct, quantified over the trips it was bounded over (the lower end is always carried)"
let merge_phase = make "merge-phase" "FORMALRV_MERGE_PHASE" "QEC"
  "under a layout: a merge with a block of a code that declares check phases extracts, of that block, only its phase of period one (`extract ... phase=NAME`); the block's other phases stay on their own period"
let placed_requires = make "placed-requires" "FORMALRV_PLACED_REQUIRES" "QEC"
  "with --requires: a spec's placement variable (`∀ base < dim` in its header, no formal of the gadget) is carried as the lowered gadget's data base `rv_database`, the shift its calls embed it at; without the option the conjunct keeps the name `base`, which the lowered gadget does not have"
let specialize_requires = make "specialize-requires" "FORMALRV_SPECIALIZE_REQUIRES" "QEC"
  "with --requires and --specialize: a carried conjunct reads the program parameters --specialize fixed as their values (the lowered program no longer declares them, so without the option they stay names the scheduler's facts cannot use); a gadget's own formal of the same name is not replaced"
let prefetch_magic = make "prefetch-magic" "FORMALRV_PREFETCH_MAGIC" "QEC"
  "a gadget whose body opens with its magic request receives the state from its caller (`magic_in`)"

(* In R1's priority order (docs/design/QPPM_TO_QEC_PASSES.md §8.5), the QPPM pass first and the
   QEC pass last. *)
let all = [ synth_rotations; grid_layers; split_residues; clone_by_value; window_copies; stream_z; fuse_toffoli; fuse_ccz; ccz_twist; autoccz; batch; parallel_toffoli; uniform_fixups;
            fuse_hcxh; reset_read; reset_read_linear; reset_read_source_store; reset_read_transported; fuse_cx_pair; fuse_cx; fuse_cz; transversal_gates; fuse_h; fuse_fanout;
            dead_port_read; port_read_any_k; gadget_read; pipeline_carry; prefetch_magic; surgery_windows; window_completion;
            merge_windows; site_bounds; family_extents; merge_phase; placed_requires; specialize_requires ]

let unselectable : (string * string) list = []

let find name = List.find_opt (fun o -> String.equal o.name name) all

(* Select a pass by name, or say why it cannot be. *)
let select name =
  match find name, List.assoc_opt name unselectable with
  | None, _ ->
      Error (Printf.sprintf "unknown optional pass %s; known: %s" name
        (String.concat ", " (List.filter_map (fun o ->
           if List.mem_assoc o.name unselectable then None else Some o.name) all)))
  | Some _, Some why -> Error (Printf.sprintf "optional pass %s cannot be selected: %s" name why)
  | Some o, None -> o.cell := true; Ok ()

let selected () = List.filter (fun o -> !(o.cell)) all

(* The deprecated environment aliases that are set. *)
let aliases_in_use () = List.filter (fun o -> alias_set o.alias) all

let describe () =
  String.concat "\n" (List.map (fun o ->
    Printf.sprintf "  %-17s %-5s %s%s" o.name o.ir o.rewrite
      (if List.mem_assoc o.name unselectable then " [cannot be selected]" else "")) all)
