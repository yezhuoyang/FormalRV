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
| [Driver/Requires.lean](Composition/Requires.lean) | The clauses of the top `requires` the source proof reads, decoded with GE2021's clause decoders (`jc_req_of_requires`); the table clause is GE2021's at the widths `bits` and `jL` (`table_of_clause_at`). |
| [Driver/Words.lean](Composition/Words.lean) | The multiplication by window `k` at one runway piece (`jcMulOut`: GE2021's `rmPN`/`rmWN` at `P = 1`), its admitted words and frame (`jcClearCells_pre`, `jcMulOut_off`, `jcMulOut_clrN`, `jcMulOut_band`), and its action on the recycled-window words (`jcMul_word`). |
| [Driver/Contracts.lean](Composition/Contracts.lean) | **The named premises** (`JcContracts`): the coset initialiser's contract (`JcCosetContracts`: `CosetAction`, the uniform coset superposition with its records forgotten) at its two calls, and the windowed multiplication's (its call lowers to the window's Hadamards and a measuring command with `MargAction` `jcMulOut`; proved, `MulContract.jc_mult_contract`). From the two initialisers, the branch family before any window (`jc_prefix`). |
| [Driver/Lower.lean](Composition/Lower.lean) | `jcRecycled`'s body is the parsed statements (`driver_body`); with the callees as their contracts state, the program lowers to the flip, the two initialisers and the shared window loop of `numMults` windows (`prog_lower`), each readout through the shared readout lemmas. |
| [Driver/CosetLower.lean](Composition/CosetLower.lean) | The coset initialiser's gadgets lower to the shared semiclassical preparation (`Shared/Preparation/SemiCoset`, `Shared/Arithmetic/ConstCarry`): `jcScUncompute` to the adder's reverse cells (`uncompute_lower`), `jcScCtrlAddConst(nL, odd, r, …)` to `ctrlAddCom` with the constant `KC[r]` (`ctrlAdd_lower`, `odd` its low bit), `jcScComparePhase` to `cmpCom` with `KCbar[r]` (`cmp_lower`), and `jcCosetInit(nL, nc, N, …)`, where the tables hold `2^k·N` and `2^nL − 2^k·N` below `nc`, to the preparation's `nc` steps `cosetCom` (`coset_lower`). |
| [Driver/CosetContract.lean](Composition/CosetContract.lean) | ★ **The coset initialisers' contracts, discharged** (`jc_coset_contracts`, fuel 40): at the point's values with `KC[r] = 2^r·N mod 2^jL` and `KCbar[r] = 2^jL − KC[r]`, each parsed call lowers to `cosetCom`, whose action on admitted words, the record band forgotten, is the coset superposition (`jc_coset_action`, from `SemiCoset.coset_word`); the second initialiser never touches the first one's records (`SemiCoset.cosetCom_avoids`). |
| [Driver/Top.lean](Composition/Top.lean) | ★ **`jc_top_semantic`**: for every context meeting the top `requires`, if `JcContracts` holds, the parsed program lowers to a command meeting `assumes`/`ensures`/`outcomes`: `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`. Through the shared recycled-window argument (`qpe_loop` with the initialisers' records forgotten, `qpe_bound` at `P = 1`). ★ **`jc_top_semantic_of_cosets`**: the same row from the coset initialiser's contract alone (`JcCosetContracts`) and the program's table array holding `T`, the multiplication's contract discharged (`jc_contracts_of_cosets`, fuel `f0 + 184`). ★★ **`jc_top_semantic_full`**: the row with both contracts discharged, from the top `requires` alone (its coset table clauses read by `Requires.jc_tables_of_requires`) and the context's and the program's arrays agreeing on `T`, `KC`, `KCbar`. |
| [Driver/AdderLower.lean](Composition/AdderLower.lean) | Toward the multiplication contract: the placed measured adder `jcAdder` (Examples/MeasAdder's members placed by `jcTri` on three separate registers, plus Jacinto's carry tail) lowers to the shared separate-register command `Shared/Arithmetic/MeasuredAdder/Command.adderCom` (`adder_lower`, member by member). Its action is proved at the shared level: `Shared/Arithmetic/MeasuredAdder/Pair.adder_pair`, on any pair of basis labels with clear carries and records, makes the target `(X + Y) mod 2^L`, keeps the addend, clears the carries and leaves the `L - 1` records a uniform mixture (every release's phase fix cancels: `Labels.tail_release`, `Labels.rev_release`). The lookup and the unlookup around it are next. |
| [Driver/LookupLower.lean](Composition/LookupLower.lean) | The lookup lowered: `jcQROM` is the shared unary-iteration lookup `Shared/Lookup/UnaryQROM.qromCom` with the address map `jcAw` (exponent window below `we`, source register above) and the ascending word leaf (`qrom_lower`, by induction on the depth); `jcLookup` is its MSB-split form `splitCom` (`lookup_lower`). Their action is proved at the shared level: `qrom_pair`, `split_pair` (each label takes the table entry at its address; the `2^wq - 2` records are a uniform mixture). |
| [Driver/UnlookupLower.lean](Composition/UnlookupLower.lean) | The measured unlookup lowered: `jcMeasureX` is GE2021's `relLoop0`, `jcUnaryInit`/`jcUnaryDeinit` the shared unary encoding and its measured release (`measX_lower`, `uinit_lower`, `udeinit_lower`); the whole `jcUnlookup(D + 1, sB, tOff, cb)`, its globals read from the environment, lowers to them with the AND ladder and the `2^(D+1)` steps of the flat sweep between (`unl_lower`): ladder controls `ctlQ` (`jcCtl_eval`), phase leaf over `T[tOff + j + 2^wExp b]` (`Shared/Lookup/PhaseLeaf.phaseLeaf_lower`), records level-grouped from `cb + bits` (`levelRec`). Its channel is the shared `unlookupCom`'s (`jcUnl_eval`), whose action is `Shared/Lookup/Unlookup.unlookup_mix`; lookup, adder and unlookup compose in `Shared/Lookup/LookupAdd.la_mix`. |
| [Driver/LookupAddLower.lean](Composition/LookupAddLower.lean) | The lookup addition lowered: `jcLookupAdd(D + 1, Du + 1, sB, yB, tOff, cb)` is the lookup into `[tBase, tBase + bits)`, the measured adder of it into `[yB, yB + jL)` and the measured unlookup (`la_lower`); its channel is the shared `Shared/Lookup/LookupAdd.laCom`'s (`jcLa_eval`), whose action `la_mix` adds the entry at the address, mod `2^bits`, into the target mod `2^jL`. |
| [Driver/Window.lean](Composition/Window.lean) | One lookup addition on Jacinto's layout (`JcWin`: exponent window, source window, target, scratch from `cBase`, records from `cb` inside the window's band): the three gadgets' wires meet the shared `LookupAdd.LAGeom` (`jcWin_geom`); the unlookup's address, the low bits one-hot and the source window, reads the lookup's entry (`jc_addr`, `jc_hent`); so the lowered `jcLookupAdd` adds the entry at the address into the target (`jc_window_mix`) and does not see wires between the scratch and its records (`jcWin_xcov`). |
| [Driver/PassLower.lean](Composition/PassLower.lean) | The multiplication lowered: with its globals read from the environment (`JcEnv`), `jcMultiplyAddFull(m, p, cbP)` is the `numFullMul` full lookup additions (`maf_lower`), `jcMultiplyAdd` that and the last window of `jL − numFullMul·wMul` bits (`madd_lower`, `jcPass`), and `jcMultiplication(m, cnt, cb)` GE2021's Hadamard band on the exponent window then the two passes (`mul_lower`; `hadamards` reached through `GenvAgree` and GE2021's `hadamards_lower`). Pass `p` reads the register `(m + p) mod 2` selects (`jcSrc`) and adds into the other (`jcTgt`). |
| [Driver/Pass.lean](Composition/Pass.lean) | A pass as a measuring relabelling: the multiplication admits labels whose scratch and record band are clear (`ScrClean`); each lookup addition admits and keeps them (`jcWin_clean`, `laOut_scr`) and its records lie in its stretch of the band (`jcWin_recs`); on a pass layout (`JcPassLay`, windows `JcPassLay.win`/`JcPassLay.last`) the pass applies its windows' additions in turn, its records a uniform mixture (`jc_pass_mix`). |
| [Driver/MulValue.lean](Composition/MulValue.lean) | What a pass adds: the lookup's address is the exponent window's word plus `2^E` times the source window's (`jc_addr_word`); a window on a label whose target holds a word leaves the target holding the sum (`jcWinOut_oneLab`), the full windows the running sum (`jc_loop_value`), and the pass the target's word plus each window's table entry modulo `2^W`, window `k`'s source bits being GE2021's `getRegN src (k·wM) wM`, the top window cut at the register's end (`jc_window_word`, `jc_pass_value`). |
| [Driver/MulContract.lean](Composition/MulContract.lean) | The multiplication's marginal action: pass 1's windows do not see pass 0's records (`jcPass_recs`, `jcPass_xcov`), so the passes compose (`jc_mul_mix`); a pass's window sum is GE2021's `mrAccN` at one piece (`jc_sum_mrAcc`, with GE2021's `RwVirtual.vwWordN_one`); on a word whose scratch and band are cleared the two passes leave the registers `rmPN`/`rmWN` (`jc_two_pass_word`, `jc_mul_word`), and the records forgotten the command is `Words.jcMulOut` (`jc_mul_marg`, through the shared `Composition/MixMargAction.MixAct.margAction`). |
| [Compilation/](Compilation/README.md) | ★★★ **The row on the artifact**: the mapped normaliser's inlining mirrored and proved sound (`Inlined.inlined_gAt`), the stored `.qppm` the verified pass chain's output on the inlined source (`ArtifactIsTheCompilation`), the inlined source admitted against per-gadget contracts (`Admission`), and `EndToEnd.artifact_meets_spec_e2e`: `Jacinto2026.qppm` meets `jacinto2026` at every point meeting its `requires`, within `2·10⁻⁹` per synthesis request, with no source-contract, admission or synthesis hypothesis; `PrintedSpec.artifact_meets_printed_spec`: its own printed row with `E + 2·L`; `StochasticSuccess.success_at_point`: at the monolithic point and the paper's rates a run recovers with probability at least 0.4966. |
| [Validation/PaperPointRequires.lean](Validation/PaperPointRequires.lean) | At the monolithic point (`c_pad = 28`, `jL = 2076`, the stored point's register layout, GE2021's certified RSA-2048-shaped witness, `ehB = 3`) the parsed `requires` holds (`requires_holds`, through the converse decoder `Composition/Requires.jc_requires_of_req`), so the row is not vacuous there; the row at the point (`source_row_at_point`, conditional on the contracts; `source_row_at_point_of_cosets`, on the coset initialiser's contract alone; `source_row_at_point_full`, unconditional); the bound there is at least 0.87 (`bound_at_point`), and `ehB = 3` is the largest the runway guard admits (`guard_at_point`). |
| [Bindings/Source.lean](Bindings/Source.lean) | `jcGadgets` and `jcProgram` are the parse of [Jacinto2026.prog](../Jacinto2026.prog/sources), accepted by the Lean reader's checks (including the record discipline). Every reused and new gadget resolves (`jacinto_gadgets_present`). The measured Gidney adder's ten members agree with `FormalRV/Examples/MeasAdder`'s parse recursively (`jacinto_measured_adder_environment`), so any body calling only them elaborates identically in both environments (`jacinto_measured_adder_elab`). `hadamards` is GE2021's (`jacinto_hadamards_reused`). The lookup, unlookup, adder wrapper and coset initialiser are new: none is in GE2021's or MeasAdder's table (`jacinto_new_gadgets`). The top row `jacinto2026` is `jcTop`, read in GE2021's definition table (`jacinto_definitions`: `jcDefs = geDefs`). |

## Reuse and its boundary

The existing theorems about the measured Gidney adder (`FormalRV/Examples/MeasAdder/Proof.lean`)
apply to the same members here through `jacinto_measured_adder_elab`. The paper's adder is that
adder placed on separate addend, target and carry registers (the placement map `jcTri`), with a
new carry tail for the `c_pad` padding bits (`jcCarryTail`). No theorem is proved about the placed
composition yet.

The new gadgets follow Gouzien–Sangouard's figures: the uncontrolled lookup split at the address's
top bit (Fig. 10, `jcLookup`/`jcQROM`), the measured unlookup with a unary register on the low half
of the address and a unary-iteration phase lookup over the high half (Figs. 11–12, `jcUnlookup`),
and the coset initialiser of `c_pad` measured, controlled semi-classical additions of `2^k N` with
a semi-classical comparison (Figs. 6–8, `jcCosetInit`). They are checked numerically on small
registers (`compiler/analysis/system_sensitivity/jacinto_source_cases.ml`, every measurement branch
of the cases it runs), not proved.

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

**Proved for the source** (user decision 2026-10-20: source first, gap explicit; the
multiplication's contract proved 2026-10-20, the coset initialiser's the same day).
`jc_top_semantic` is the shared recycled-window argument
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
