# Jacinto, Gouzien and Sangouard 2026: semantic bindings

[Guide](../README.md) · [Resource findings](../Resource/README.md)

The logical program is Gouzien and Sangouard's windowed modular exponentiation (arXiv:2103.06159,
Apps. A–D), which the paper costs in App. K. These modules bind the parsed file and its top row,
and prove the row's success bound for the source (`Composition/Top.jc_top_semantic_full`). The proof
runs through two contracts of the new gadgets (`Composition/Top.jc_top_semantic`), and both are proved:
the windowed multiplication's (`Composition/MulContract.jc_mult_contract`) and the coset initialiser's
(`Composition/CosetContract.jc_coset_contracts`). The `.prog` → `.qppm` step is proved, and the row
reaches the stored `.qppm` ([Compilation](Compilation/README.md): `EndToEnd.artifact_meets_spec_e2e`).

| Module | Statement |
|---|---|
| [Bindings/Source.lean](Bindings/Source.lean) | `jcGadgets` and `jcProgram` are the parse of [Jacinto2026.prog](../Jacinto2026.prog/sources), accepted by the Lean reader's checks (including the record discipline). Every reused and new gadget resolves (`jacinto_gadgets_present`). The measured Gidney adder's ten members agree with `FormalRV/Examples/MeasAdder`'s parse recursively (`jacinto_measured_adder_environment`), so any body calling only them elaborates identically in both environments (`jacinto_measured_adder_elab`). `hadamards` is GE2021's (`jacinto_hadamards_reused`). The lookup, unlookup, adder wrapper and coset initialiser are new: none is in GE2021's or MeasAdder's table (`jacinto_new_gadgets`). The top row `jacinto2026` is `jcTop`, read in GE2021's definition table (`jacinto_definitions`: `jcDefs = geDefs`). |
| [Composition/](Composition/README.md) | The source row `jacinto2026` (`Top.jc_top_semantic_full`): for every context meeting the top `requires`, with the context's and the program's arrays agreeing on `T`, `KC` and `KCbar`, the parsed program lowers to a command meeting its `assumes`/`ensures` and `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`, through the shared recycled-window argument, from the contracts of the coset initialiser (`CosetContract.jc_coset_contracts`) and of the windowed multiplication (`MulContract.jc_mult_contract`), both discharged; the lowering of the new gadgets (lookup, measured adder, measured unlookup, coset initialiser) to the shared commands. |
| [Validation/PaperPointCompl.lean](Validation/PaperPointCompl.lean) | At the same point, the same parsed program reads a recoverable outcome with probability at least `0.9841` (`source_recoverable_at_point`), against the row's `0.87`. The paper's linear count does not follow from the deviation bound (`linear_count_not_implied_at_point`, an authors' gap): a reference failing with probability `0.0039` and a state at squared distance `0.0030 ≤ 2K/2^28` can fail with probability `0.0137`, more than the reference's failure plus `K·2^{−28}`. |
| [Validation/PaperPointRequires.lean](Validation/PaperPointRequires.lean) | At the monolithic point (`c_pad = 28`, `jL = 2076`, the stored point's register layout, GE2021's certified RSA-2048-shaped witness, `ehB = 3`) the parsed `requires` holds (`requires_holds`, through the converse decoder `Composition/Requires.jc_requires_of_req`), so the row is not vacuous there; the row at the point (`source_row_at_point`, conditional on the contracts; `source_row_at_point_of_cosets`, on the coset initialiser's contract alone; `source_row_at_point_full`, unconditional); the bound there is at least 0.87 (`bound_at_point`), and `ehB = 3` is the largest the runway guard admits (`guard_at_point`). |
| [Compilation/](Compilation/README.md) | The row on the artifact: the mapped normaliser's inlining mirrored and proved sound (`Inlined.inlined_gAt`), the stored `.qppm` the verified pass chain's output on the inlined source (`ArtifactIsTheCompilation`), the inlined source admitted against per-gadget contracts (`Admission`), and `EndToEnd.artifact_meets_spec_e2e`: `Jacinto2026.qppm` meets `jacinto2026` at every point meeting its `requires`, within `2·10⁻⁹` per synthesis request, with no source-contract, admission or synthesis hypothesis; `PrintedSpec.artifact_meets_printed_spec`: its own printed row with `E + 2·L`; `StochasticSuccess.success_at_point`: at the monolithic point and the paper's rates a run recovers with probability at least 0.4966. |

## Reuse and its boundary

The existing theorems about the measured Gidney adder (`FormalRV/Examples/MeasAdder/Proof.lean`)
apply to the same members here through `jacinto_measured_adder_elab`. The paper's adder is that
adder placed on separate addend, target and carry registers (the placement map `jcTri`), with a
new carry tail for the `c_pad` padding bits (`jcCarryTail`). The placed adder lowers to the shared
separate-register adder command (`Composition/AdderLower.adder_lower`), whose action on pairs of
basis labels is `Shared/Arithmetic/MeasuredAdder/Pair.adder_pair`.

The new gadgets follow Gouzien–Sangouard's figures: the uncontrolled lookup split at the address's
top bit (Fig. 10, `jcLookup`/`jcQROM`), the measured unlookup with a unary register on the low half
of the address and a unary-iteration phase lookup over the high half (Figs. 11–12, `jcUnlookup`),
and the coset initialiser of `c_pad` measured, controlled semi-classical additions of `2^k N` with
a semi-classical comparison (Figs. 6–8, `jcCosetInit`). Their lowering and their contracts are
proved in [Composition](Composition/README.md); they are also checked numerically on small registers
(`compiler/analysis/system_sensitivity/jacinto_source_cases.ml`, every measurement branch of the
cases it runs).

The unary-iteration phase lookup is written as a flat loop over its leaves, with the same gates in
the same order as the recursive form. The recursive form needs each leaf to read the caller's
X-measurement records from inside a unit that also writes records, which the Lean reader's record
discipline refuses; in the flat form the measurements and the reads are in one unit. The small-
register check covers both one- and two-level iterations.

The coset round constants are table data. Round `r` adds `2^r·N mod 2^jL`; the controlled addition
and its uncomputation read that constant's bits from the table `KC[r]`, and the comparison reads
`KCbar[r] = 2^jL − KC[r]`, with the same gates under the same bits as when the constant was an
argument. Only bit 0, which decides whether the addition starts with a Toffoli and ends with a
measured uncomputation, stays an argument, `(2^r·N) % 2`. The tables are execution inputs: the
small-register check gives them by value (a wrong bit in `KC` fails it), and the system listing's
point declares them by bound only, as it declares the lookup table `T`, so the VM charges every
constant-controlled gate as present (an upper bound). The listing is compiled with the opt-in
`table-slots` option, which keeps each such gate's time slot and ancillas whatever the bit, so the
table is read only where the VM can bound it (`docs/design/QEC_TO_SYS_PASSES.md`). With the constant as an argument the VM
walked each round's bit loops once per run of equal bits, and the 56 rounds of the monolithic point
exceeded its work bound ([Validation.md](../Resource/Reports/Validation.md#system-listing-and-vm-verdict)).

The window loops run full windows only, over `numFullExp` and `numFullMul` trips (the window counts
less one, tied to them by `requires`). The last exponent window (4 of 5 bits) and the last
multiplicand window (1 bit) follow their loops as separate calls, in the paper's order and with the
same gates; the full multiplicand windows are in a helper, `jcMultiplyAddFull`, so that each unit
writes its record base first, and each window's Hadamards open `jcMultiplication`, which takes the
window's bit count. The system compiler's span check refused the earlier forms: it cannot bound a
trip whose width is `min(w, remaining bits)`, a loop whose bounds subtract, or the end of a trip's
first call when the step's remaining terms include truncated subtractions; the operation order is
the same in every form.

## The success bound the top row states

`jacinto2026`'s outcome clause is GE2021's and Zhou2025's: with the exponent read out
semi-classically into `c[readBase, readBase + nA + ehL)`, Ekerå–Håstad post-processing recovers
the order with probability at least `1 − ehTail(ehM, ehL, ehA, ehR0) − 1/2^ehB`. The first term is
the readout's approximation error, the second the coset representation's deviation. Its `requires`
adds GE2021's factor-field clauses, the coset tables `KC`/`KCbar` by value, `cm < bits` (the runway
bound's `L < 2G`) and the runway guard `4^(ehB+1)·(2·numMults·(numWinMul + 2)) ≤ 2^cm`, under which
GE2021's runway bound gives the deviation term at one runway piece (`P = 1`, `L = jL`, where the
wrap condition holds outright). At `c_pad = 28` the guard admits `ehB ≤ 3`, about 0.87 at the
noiseless limit; that is a limit of the bound's technique, not a statement about the paper's
arithmetic.

**Proved for the source.** `jc_top_semantic` is the shared recycled-window argument
(`Shared/Readout/Semiclassical/Recycled`), as for Zhou2025, with two premises about Jacinto's own
gadgets (`JcContracts`):

1. the coset initialiser `jcCosetInit`, on a register holding `x < N` with its scratch and record
   band clear, leaves the uniform superposition `2^(−cm/2) Σ_{j<2^cm} |x + j·N⟩` once its records
   are forgotten, on every pair of such words; the second call does not touch the first's records;
2. `jcMultiplication(k, w, cb)` lowers to the window's Hadamards followed by a measuring command
   that acts, its records forgotten, as GE2021's two-pass runway multiplication at one piece
   (`rmPN`/`rmWN`), its scratch (carries and lookup output) clear on input and output.

The multiplication's source and target alternate with `(m + pass) mod 2` exactly as GE2021's
`rmPN`/`rmWN` alternate with the parity of `m`, and its lookup addresses are the exponent window
low and the multiplicand window high, as `geTableValue` indexes them. Premise 2 is proved
(`Composition/MulContract.jc_mult_contract`): each lookup addition is the shared split lookup, the
measured adder and the measured unlookup composed on pairs of basis labels
(`Shared/Lookup/LookupAdd.la_mix`), the windows and passes compose because each is blind to the
earlier records (`Composition/Pass.jc_pass_mix`, `Composition/MulContract.jc_mul_mix`), the window sums are
GE2021's `mrAccN` at one piece (`jc_sum_mrAcc`), and the label-pair action becomes the contract's
`MargAction` with the records forgotten (`Shared/Composition/MixMargAction`). It needs the program's
table array to hold `T` (`tableOf aenv "T" = T`, true at the point). Premise 1 is proved
(`Composition/CosetContract.jc_coset_contracts`): `jcCosetInit` is Zalka's semiclassical coset
preparation. Step `k` puts a control in `|+⟩`, adds `2^k·N` under it with the constant-carry adder
(`Shared/Arithmetic/ConstCarry/CtrlAdd.ctrlAdd_mix`), measures the control in the `X` basis and, on
outcome 1, resets it and applies the comparator's sign `(−1)^[z ≥ 2^k N]`
(`ConstCarry/Compare.cmp_pair`), which undoes the sign that outcome put on the added branch. One
step, its records forgotten, is `½ Σ_{a,b} |x + a·2^k N⟩⟨x' + b·2^k N|`
(`Shared/Preparation/SemiCoset/Step.step_pair`). The steps compose because each is blind to the
earlier steps' records (`Loop.coset_pair`), and on words the result is the uniform coset
superposition (`Loop.coset_word`). It needs the program's coset arrays to hold the `requires`'
`KC`/`KCbar` (true at the point). The row is carried to the stored `.qppm` by
[Compilation](Compilation/README.md) ([finding J8](../Resource/README.md#findings), closed).

The artifact meets its own printed row with the located logical error (`E + 2·L`), and under
independent stochastic faults at the paper's rates a run at the monolithic point recovers with
probability at least 0.4966 ([Compilation](Compilation/README.md): `PrintedSpec`,
`StochasticSuccess.success_at_point`).
