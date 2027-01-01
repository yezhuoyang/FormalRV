import FormalRV.Compile.Passes.Layout.LayoutSoundFanM.FanTemplate
import FormalRV.Compile.Passes.Layout.LayoutSoundFanM.FusedFanBlock
import FormalRV.Compile.Passes.Layout.LayoutSoundFanM.PrintedFanBlock

/-!
# L5 over a family table: the fan-out (`fuse-fanout`)

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.5. OCaml: `Lower_fuse.match_fan`,
`Alloc_blocks.fan_block`.

The pass replaces the loop `for v in [lo, hi): if g: <ppmc's CX(c, t(v))>` (`fanV`) by one
lattice-surgery CNOT from `c` onto the product of the selected targets. Its second surgery merges
`X_x` with the selected targets but extracts the checks of every block of the family range
(the printed block sizes its syndrome band for `1 + (hi - lo)` parents). `fusedBlockFanM` is
`fusedBlockM` with that extraction (`surgeryBlockOver`, parents `all`); `stmt`'s extraction admits
it because the parents' blocks contain the merge's (`stmt_extract_over`).

* §1 the definitions; §2 the template over `all` (`block_implements_over`, `blockKernelOver_mix`:
  the extra blocks are in the codespace and their checks commute with the merged logical, so the
  extraction only clears its syndrome bits);
* the printed form: `fanSurgery` (the merge carrying the family, the extraction its range, the
  split the fixed factor) is the template over `all` on idle branches (`fanSurgery_implements`),
  and the printed frame loop is one product frame (`QecSemantics.runBody_fanFrames`) when the
  members' logicals commute and the selected product is represented by their product;
* §3 `simK_fan_all`: the block simulates the loop, for a mask that selects at least one trip, by the
  core of the fused gate with the second surgery over `all`
  (`LayoutSoundFusedM.simK_fusedCore_all`). The locality law (`Model.Local.check_comm_logical`)
  gives the commutation of the extra checks (`comm_of_local`), and `Encoding.logical` on one-factor
  targets their codespace (`fix_of_members`).

Parts: `FanTemplate` (the frame fold, §1 and §2, the printed fan surgery and block),
`FusedFanBlock` (§3) and `PrintedFanBlock` (§4 and §5).
-/
