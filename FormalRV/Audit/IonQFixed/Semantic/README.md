# IonQFixed: proofs

[Paper guide](../README.md) · [IonQ proofs](../../IonQ/Semantic/README.md)

The proofs of IonQFixed are those of the IonQ audit, which are stated for any parameter point on
secp256k1's field. They are instantiated here at the point where the binary GCD is exact on every
input. The general theorem about the record is in the IonQ audit, beside the counts it discharges:
[IonQ/Semantic/Failure/GcdWorst](../../IonQ/Semantic/Failure/GcdWorst.lean) `rb_worst`. When the record
compares whole registers, keeps them at least `min(n + 2, 2n + 2 − k)` bits wide at step `k`, runs `2n`
steps and swaps zero and `p` in the replays' first `n` steps, no input's record is inexact or not
generic.

| Module | Contents |
|---|---|
| [Failure/Point](Failure/Point.lean) | `IqFixed`: the point's values on secp256k1's field (`gPad = 181`, `gTr = 258`, `gG = 171`, `gM = 504`, `gFix = 256`); `gcdD_fixed_fl`, `gcdD_fixed_wd`, `gcdD_fixed_worst`: its widths, decided; `iqPoint_fixed`; `worstPar_fixed`, `rb_fixed`: `RB = 0`; `pf_fixed`: the failure bound over the paper's masks is at most `1.08·10⁻⁴`. |
| [Compilation/MeanSuccess](Compilation/MeanSuccess.lean) | `fixed_value`: `0.65665` before faults; `ionq_fixed_mean_success_at_point`: the mean success of the artifact over the paper's masks is at least any `val` with `val·e ≤ 0.65665`, `exp Λ ≤ e`, for runs whose faults have budget `Λ`, with no premise on the GCD; `fixed_at_paper_budget`: `0.4829` at the paper's budget, a comparison only. |

The premises left are those of the paper's point without the GCD's: the fault budget `Λ`, the curve's
facts, the masks' arrays, and the point's `requires` and fuel in the row context.

Build with `lake build FormalRV.Targets.IonQFixed`.
