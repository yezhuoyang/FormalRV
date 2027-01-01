import FormalRV.Compile.Passes.StreamZ.PairAlgebra
import FormalRV.Compile.Passes.StreamZ.OnePair
import FormalRV.Compile.Passes.StreamZ.SeveralPairs
import FormalRV.Compile.Passes.StreamZ.WindowsAndLoops

/-!
# The streaming pass `stream-z`: soundness

OCaml: `compiler/lib/qppm_passes/stream/stream_z.ml` (`prepare_qec --opt stream-z`), and
`Ppm_transfer.split_z_at` and `erase_z_branch_at`.  Design:
`docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §3 P4 and §5.

A cold logical `c` that is read only as a Z-type factor by a run `U` of leaves is read through a
scratch wire `h` instead:

    splitZ c h ;; U[Z_c ↦ Z_h] ;; eraseZ c h

* `splitZ`: measure `X_h`, correct by `Z_h`, measure `Z_c Z_h`, correct by `X_h`.  The state is then
  supported on `Z_c Z_h = +1`, where `Z_c` and `Z_h` are the same operator.
* every leaf of `U` commutes with `Z_c Z_h` (it reads `c` only through `Z_c`, and it does not touch
  `h`), so it acts the same through either wire;
* `eraseZ`: measure `X_h`, correct by `Z_c Z_h`.  `h` is left in `|+⟩`.

`stream_sound`: with the three fresh records forgotten, the composite is `U` followed by the reset
of `h` to `|+⟩`.  The statement is about the branch semantics `Instrument.evalBody` on density
matrices; the three records are `x`, `x+1`, `x+2` of the source register.

The semantics of the leaves enters as a Kraus map `K` (`Context → QParamPPMAST → Recs → …`): every
atomic statement is a list of Kraus operators, each with the records it leaves.  The Pauli-product
measurements and frames are given from the Pauli-product interpretation `axis`; every other leaf,
and every gadget call, is taken as given with its contract: the Kraus operators of the rewritten
statement agree with the original's on the `Z_c Z_h = +1` subspace (`KRel`).  For a call that
contract is the callee's spec being Z-only on the cold wires (`stream_sound_call`).

Contents.

* §1 the algebra of one pair (`Wires`, `core`): `splitZ`, the middle and `eraseZ` against `U` and
  the reset, with no use of states;
* §2 the Kraus form of `Instrument.evalBody` for windows, with loops (`evalBody_kraus`,
  `evalBody_krausL`);
* §3–§4 the contract `KRel`, forgetting the fresh records (`Oblivious`, `obs`), and
  `stream_sound_core` for one pair;
* §5 the Pauli-product leaves and the rewrite of the pass (`rewrite`, `LeafWin`):
  `stream_sound` (a window of leaves) and `stream_sound_call` (a call through its contract);
* §7–§9 `n` independent pairs (`coreN`, `Family`), and the loops the call-level pass emits:
  `stream_sound_loop` and `stream_sound_call_loop`;
* §6 the hypotheses are satisfiable (`exampleWires`).

What is not proved: that a callee body satisfying the Z-only criterion of the OCaml analysis
(`base_only`, one cold pattern, a strictly increasing wire map) satisfies the call contract `hspec`
(the contract is a hypothesis of `stream_sound_call` and `stream_sound_call_loop`); that the Pauli
interpretation `axisMat` satisfies `PauliModel`; `sel` factors and the other leaves (`ppmRot`,
`prepMagic`) are only through their contract `OtherOK`.

Parts: `PairAlgebra` (§1–§2), `OnePair` (§3–§5), `SeveralPairs` (§7) and `WindowsAndLoops`
(§8, §9 and §6). Each part ends with the `#verify_clean` checks of its own results.
-/
