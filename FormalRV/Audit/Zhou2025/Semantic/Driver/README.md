# Zhou et al. 2025: the recycled-window driver, proved

[Semantic guide](../README.md) · [Compilation](../Compilation/README.md) · [Audit guide](../../README.md)

`zhRecycled` runs iterative phase estimation in groups of `w_exp` exponent bits (the paper's
Fig. 5(a)): each window sets its `w_exp` window wires with Hadamards, multiplies the runway
registers by the window's power of `g` (GE2021's two-pass runway multiplication), and reads the
window's bits one by one with a semiclassical inverse QFT: rotations conditioned on the earlier
records of the same exponent register, a Hadamard, a measurement into a fresh record, and a reset
of the wire for the next window. These modules prove that this program meets its row `zhou2025`,
outcome clause included:

    Pr[ ehRecoverable(ehM, ehL, ehD, ehA, ehR0, c[readBase, readBase + nA),
                      c[readBase + nA, readBase + nA + ehL)) ]  ≥  1 − ehTail − 2^{−ehB}

(`zh_top_semantic`), and so discharge the compilation's premise `SourceContract`
(`source_contract`).

```mermaid
flowchart LR
  L[Lower: parse = statements, lowered] --> W[Window: one window on the branch family]
  K[Shared semiclassical readout] --> W
  M[GE2021 multiplication row, records forgotten] --> W
  W --> P[Loop: prefix and the window loop]
  P --> F[Final: records read GE2021's inverse-QFT distribution]
  F --> T[Top: requires decoded, bound, SemanticAt, source contract]
```

## The argument

After `m` windows, with the multiplications' records forgotten, the state is a sum over the
readout's record words `r` of pure branches (`zhPhi`): each branch superposes the prepared coset
indices and the exponent's first `p_m` bits, the registers GE2021's `physT` after `m` windows, with
the amplitude `zhAmp`, a product over the read bits of the window Hadamard's `√2/2` and the
semiclassical stage's factor. One window maps this family to the family of the longer exponent
(`window_step`): the Hadamards and the multiplication act word by word (`step_HM`; the
multiplication only through its row's marginal action, `rm_rowAction`), and the readout splits each
branch into one branch per outcome word of the window (`window_read`, from the shared
`windowCells_superOf`).

With all `nE = nA + ehL` bits read, the amplitude is GE2021's inverse-QFT coefficient on the actual
runway family (`zhAmp_iqft`): per exponent register the stages multiply to the coherent ladder's
entry (`Semiclassical.ladderAmp_eq`). The probability that the records read `v` is therefore the
probability that GE2021's exponent band reads `v` after the inverse QFT, on a layout of its own
(`records_read_ge`); both are the same fibre sum over the register pairs. GE2021's runway theorem
for a coset-index floor `J0` (`rw_pure_selected_ge_recoverableJ`, with `J0 = zhJ0`) bounds that
distribution.

## Modules

| Module | Statement |
|---|---|
| [Lower](Lower.lean) | The driver's body is the parsed statements (`driver_body`); a stage lowers to the shared stage cell (`stage_lower`), a window to its Hadamards, multiplication and readout (`win_lower`), the program to the two preparations, the control flip and the window loop, each callee through its parsed row (`prog_lower`). |
| [State](State.lean) | The branch words `zhWord` and their algebra: admission by the multiplication's row, the Hadamards, the multiplication's output, the readout's label; the registers `zhRegs` (GE2021's `physT`) window by window; the amplitude `zhAmp` and a stage's factor (`stage_zhBit`). |
| [Step](Step.lean) | `step_HM`: Hadamards and a measuring multiplication on a family of record branches, the multiplication's records forgotten. |
| [MulFrame](MulFrame.lean) | The multiplication's admitted words and output frame (`mulCells_pre`, `mulOut_off`, `mulOut_clrN`, `mulOut_band`). |
| [Window](Window.lean) | The readout's labels on a driver word (`read_fresh`, `read_guard`, `read_data`); the amplitude after one more window (`amp_step`); the readout on one branch (`window_read`); one window (`window_step`). |
| [Loop](Loop.lean) | The lowered loop, evaluated (`loopCom_eq`); the prefix (`prefix_state`, GE2021's `rw_prefix` with an empty exponent band); the window loop on the branch family (`loop_family`). |
| [Final](Final.lean) | The kernel identity `zhAmp_iqft`; the two band reads as fibre sums (`zh_band_read`, `ge_band_read`); the virtual reference (`virtual_iqft`); `records_read_ge`. |
| [Top](Top.lean) | The `ensures` as cells; the final family (`zh_chain`); the bound and the trace (`zh_bound`); the row (`zh_top_semantic`); `source_contract`. |

The readout's stage and window semantics and the kernel identity are shared, paper-independent
lemmas: [Audit/Semantic/Shared/Readout/Semiclassical](../../../Semantic/Shared/Readout/Semiclassical).
The `requires` is decoded in [Compilation/Requires](../Compilation/Requires.lean)
(`zh_src_req_of_requires`) and the outcome event in
[Compilation/PrintedSpec](../Compilation/PrintedSpec.lean) (`eventProb_eq_band`).

## Not shown here

A parameter point at which the parsed `requires` holds: with Zhou's layout, the RSA-2048 witness
and its tables, as GE2021's `PaperPointRequires.requires_holds` does for GE2021. Until then the
row is proved for every point meeting the `requires` without exhibiting one.

## Recheck

```text
lake build FormalRV.Targets.Zhou2025
```
