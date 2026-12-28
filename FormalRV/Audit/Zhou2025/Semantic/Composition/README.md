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
  L[Lower: parse = statements, lowered] --> P[Recycled/Chain: the shared loop, the prefix]
  K[Shared recycled-window phase estimation] --> P
  M[GE2021 multiplication row on the driver's words: Recycled/Word, MulFrame] --> P
  P --> T[Top: requires decoded, qpe_bound, SemanticAt, source contract]
```

## The argument

The argument is the shared recycled-window phase estimation
([Shared/Readout/Semiclassical/Recycled](../../../Semantic/Shared/Readout/Semiclassical/Recycled)),
of which Zhou's driver is an instance: the words are `qpeWord` with the control as the constant,
the multiplication is GE2021's row, the prefix GE2021's runway preparations.

After `m` windows, with the multiplications' records forgotten, the state is a sum over the
readout's record words `r` of pure branches (`qpePhi`): each branch superposes the prepared coset
indices and the exponent's first `p_m` bits, the registers GE2021's `physT` after `m` windows
(`qpeRegs`), with the amplitude `semiAmp`, a product over the read bits of the window Hadamard's
`√2/2` and the semiclassical stage's factor. One window maps this family to the family of the
longer exponent (`qpe_window_step`): the Hadamards and the multiplication act word by word
(`step_HM`; the multiplication only through its row's marginal action, `rm_rowAction`), and the
readout splits each branch into one branch per outcome word of the window (`qpe_window_read`,
from `windowCells_superOf`); the loop iterates it (`qpe_loop`).

With all `nE = nA + ehL` bits read, the amplitude is GE2021's inverse-QFT coefficient on the actual
runway family (`semiAmp_iqft`): per exponent register the stages multiply to the coherent ladder's
entry (`Semiclassical.ladderAmp_eq`). The probability that the records read `v` is therefore the
probability that GE2021's exponent band reads `v` after the inverse QFT, on a layout of its own
(`qpe_records_read_ge`); both are the same fibre sum over the register pairs. GE2021's runway
theorem for a coset-index floor `J0` (`rw_pure_selected_ge_recoverableJ`, with `J0 = zhJ0`) bounds
that distribution (`qpe_bound`).

## Modules

| Module | Statement |
|---|---|
| [Lower](Lower.lean) | The driver's body is the parsed statements (`driver_body`), its readout the shared readout text (`Semiclassical.rdRead`); a window lowers to its Hadamards, multiplication and readout (`win_lower`, the readout through the shared `rdRead_lower`), the program to the two preparations, the control flip and the window loop, each callee through its parsed row (`prog_lower`). |
| [Recycled/MulFrame](../../../SharedGadgets/Semantic/FullState/Top/Recycled/MulFrame.lean) | GE2021's multiplication row: its admitted words and output frame (`mulCells_pre`, `mulOut_off`, `mulOut_clrN`, `mulOut_band`). |
| [Recycled/Word](../../../SharedGadgets/Semantic/FullState/Top/Recycled/Word.lean) | The driver's words, `zhWord = qpeWord (2^ctrl) …` and their layout (`zh_layout`); the multiplication row on them (`zhWord_pre`, `zhWord_cells`, `zhWord_mult`). |
| [Recycled/Chain](../../../SharedGadgets/Semantic/FullState/Top/Recycled/Chain.lean) | The lowered loop is the shared loop (`loopCom_eq`, onto `qpeLoop`; each readout through the shared `rdRead_qpe`); the prefix (`prefix_state`, GE2021's `rw_prefix` with an empty exponent band); the final family (`zh_chain`, from `qpe_loop` with no earlier records, for any preparations, Hadamards and multiplications with the rows' actions; Beverland2022's driver uses it at one piece). |
| [Top](Top.lean) | The `ensures` as cells; the bound and the trace (`zh_bound`, from `qpe_bound`); the outcome through the shared readout event (`ReadBaseEvent.eventProb_eq_band`); the row (`zh_top_semantic`); `source_contract`. |

## At the paper point

The parsed `requires` holds at Table II with the RSA-2048 witness, its tables and the tightest
disjoint layout ([Validation/PaperPointRequires](../Validation/PaperPointRequires.lean),
`requires_holds`), and the row is instantiated there (`source_row_at_point`).

## Recheck

```text
lake build FormalRV.Targets.Zhou2025
```
