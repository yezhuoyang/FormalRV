# IonQ 2026: the source row and the mean over the masks

[Semantic guide](../README.md) · [Compilation](../Compilation/README.md) · [Audit guide](../../README.md)

`ionq` reads `w0 + nWin·wWin` exponent bits in `nWin + 1` windows: the first lookup
`iqQrom2(w0, …)`, then the point additions `iqAffineAdd(m, …)`, each followed by the semiclassical
readout of its bits. These modules pin the program to its parse, lower it to the shared window loop,
prove the parsed row for the lowered program, and bound the mean over the masks of its probability
of a good pair. The declarations are in the namespace `FormalRV.Audit.IonQ.Driver`. They take the
two callees' lowerings as hypotheses ([Contracts](Contracts.lean)). What the readout argument uses
of them on every input (`WinOK`: they exist, preserve trace, avoid the readout's records and read the
exponent wires as controls) is proved in [Compilation/Callees](../Compilation/Callees.lean), and the
windows' exactness is derived in [Compilation/Exact](../Compilation/README.md#exactness) from the
named premise `Exact/Contracts.IqContracts`, a statement about words: what the model reads of the
first lookup's words and of the point additions' runs by the reference interpreter of the source.
That premise is not discharged.

## The argument

With the callees lowered as the contracts state, the program lowers to the flip of the flag, the
window loop and the flip again (`prog_lower`, `c_eval_iqProgCom`); the loop is the shared
[Blocks](../../../Semantic/Shared/Readout/Semiclassical/Blocks) loop, whose windows may have
different widths and need not be exact.

For the row: the loop's windows avoid the readout's records and read the exponent wires as
controls, so every exponent wire ends in `|0⟩` (`Blocks/WellFormed.blkLoop_satCells`), which is the
`ensures`; the `outcomes` clause is the good-pair event on the readout's records (`Event`), and the
row holds for the bound the program's probability meets (`iq_row`).

For the mean: where a window is exact, each of its Kraus operators sends a word to a multiple of a
word, with a coefficient that does not depend on the input. The work states of the exact pairs of
scalars are then orthonormal by group element (`Success/ExactReading`), a linear map that does not
increase norms reads them as the ideal values, and the paper's argument for an approximate oracle
under random masks applies (`iq_windows_success`).

## Modules

| Module | Statement |
|---|---|
| [Contracts](Contracts.lean) | The layout the program text writes as expressions (`iqXw`, `iqCtl`, `iqQ`, `iqR0`, `iqNE`, `iqWid`). The windows' properties: `WinWF` (a lowered window preserves trace and avoids the readout's records), `WinCtl` (it reads the exponent wires as controls), `WinOK` (both), `IqModel` (an integer model of the windows under one choice of masks), `IqWin` (exact on the admitted inputs, `Blocks/Exact.ExactWindow`). `IqWindows`: both callees eventually lower ([GroundSource](../../../../Descent/Passes/Ground/GroundSource.lean) `GAt`), in the program's environment, to windows with a given property; `IqWindows.and`: two properties of the same windows, a call lowering to one command. `winCtl_iff_chan`: `WinCtl` is a property of the window's channel ([Blocks/ControlChannel](../../../Semantic/Shared/Readout/Semiclassical/Blocks/ControlChannel.lean)). `IqExact`, what the proof uses of the arithmetic: the windows meet `IqWin`; the word after the flag's flip is clean; a word is determined by its data and its rest. It follows from the named premise on words, [Compilation/Exact/Contracts](../Compilation/Exact/Contracts.lean) `IqContracts` (`Exact/Addition.iqContracts_exact`). |
| [Lower](Lower.lean) | The program body is the parsed statements (`program_body`). The readouts are the shared readout text with the program's index expressions (`read0_lower`, `readM_lower`, from `Blocks/Lower.blkReadT_qpe`). `prog_lower_at`: at a fuel where both callees lower, the program lowers to `iqProgCom`; `prog_lower`: it eventually does, given `IqWindows`; `c_eval_iqProgCom`: that command is the flip, `blkLoop` on `nWin + 1` windows and the flip. |
| [Top](Top.lean) | `iq_windows_success`: for windows meeting `WinOK` and `IqWin` under each choice of masks, the lowered programs read a good pair with mean probability at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`, when the data after exact windows determines the group element and every pair has an inexact window with probability at most `p`. `iq_top_success`: the same for the parsed program, from `IqWindows … WinOK` and `IqExact`. |
| [Event](Event.lean) | The outcome clause as parsed (`source_outcomes`). `event_holds_iff`: the event is `Shor.DiscreteLog.Good` on the two decoded record words (`Shor/DiscreteLog/GoodEvent.holds_goodTest_iff`). `eventProb_eq_band`: its probability is the records' reading probability summed over the good words. |
| [Requires](Requires.lean) | `IqReq`, `iq_req_of_requires`: the clauses of the top `requires` the proof reads (`wWin ≤ w0`, the fit in the dimension, the two registers' widths, `ordR` and `pGoodDen` positive). |
| [Row](Row.lean) | `assumes_eq_zero`, `ensures_iff_cells`, `record_base`: the parsed clauses. `good_sum`: the good words are the good pairs. `trace_iqProgCom`: the lowered program preserves trace when its windows do. `iq_row`: the lowered program meets the row `ionq`. `iq_top_semantic`: the parsed program does, at every context meeting the `requires`, for the bound the probability of a good pair of its lowered command meets (`iqGoodProb`). `iq_top_success_prob`: the mean of `iqGoodProb` over the masks. |

Check: `LEAN_NUM_THREADS=2 lake build FormalRV.Targets.IonQ`
