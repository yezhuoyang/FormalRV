# IonQ 2026: from the source row to the printed success probability

[Semantic guide](../README.md) · [Composition](../Composition/README.md) · [Audit guide](../../README.md) · [Pass design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)

The logical stage [IonQ.qppm](../../IonQ.qppm/sources) is written by the OCaml driver
`prepare_mapped_qppm --ccx-open`: progc's front end, then the normalisation of the calls placed by
non-affine maps (`Map_inline`), then the verified pass chain with each Toffoli through one plain
`|CCZ⟩` (S-CCX and S-CCX-OPEN), as the paper's factory supplies. These modules pin the artifact to
that chain, carry the source row ([Composition/Row](../Composition/Row.lean)) to it, then to its own
printed row with the synthesis error `E` and the located logical error `L` as separate terms, to a
success probability under independent stochastic faults, and to the mean over the masks.

The admission of the inlined program is proved ([Admission](#admission)): one contract a gadget,
and the program body from the row's `requires`. From the same contracts, and one control contract a
gadget ([Control](#control-reading)), the two callees lower, to commands that preserve trace, never
touch the readout's records and read the exponent window wires as controls
([Callees](Callees.lean)). The first window is exact: the first lookup computes on words what the
model is asked to read ([Exact](#exactness)). The theorems remain conditional on the rest of the
callees' contracts of the source proof, which the other audits prove: the point additions' windows
are exact on their admitted inputs (`hcon` of `MeanSuccess`). The row's bound is a parameter of each
run; `MeanSuccess` joins the runs ([semantic guide](../README.md#why-the-rows-bound-is-a-parameter)).

| Module | Statement |
|---|---|
| [Inlined](Inlined.lean) | The Lean mirror of `Map_inline` ([Descent/Passes/MapInline](../../../../Descent/Passes/MapInline/MapInline.lean)) inlines the parsed source, checked by the kernel (`mapInline_iq`); the program body is unchanged (`inlined_program`); the source is in the covered shapes (`side_conditions`: no reversed call, no `embed`, `#i` only in maps, no implicit read named like a formal); every command the inlined source eventually lowers to is one the source lowers to (`inlined_gAt`). |
| [Artifact](Artifact.lean) | `iqArtifact`, the parse of the stored stage, declared for the kernel and not compiled ([FromQppmKernel](../../../../QParamSpecPPM/Surface/FromQppmKernel.lean)); it and the inlined source have 80 gadgets. |
| [ArtifactPins/](ArtifactPins) | `pin_0` to `pin_79`: the stored gadget at each position is the printed compilation of the inlined source gadget there (`compiledAt false .plainOpen`), one kernel check each, ten a file. |
| [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean) | `gadgets_are_the_compilation`: the stored library is `compileGadgetsW false .plainOpen` of the inlined library, from the pins ([ProgramPointwise](../../../../Descent/Passes/CczLeaf/ProgramPointwise.lean)); `program_is_the_compilation`: the stored program body is the compilation of the inlined program. |
| [SpecText](SpecText.lean) | The artifact's `spec` blocks are the source's, transported by P8: ten source rows (the nine cells of the measured adder and the program), 81 artifact rows, the 71 gadgets of the paper's arithmetic printed `ensures unspecified within E_u + 2 * (L_u)`. |
| [EndToEnd](EndToEnd.lean) | `inlined_gadgets_ok`, `inlined_shift_free`: the inlined library is in the pass chain's shapes (kernel checks). `inlined_source_row`: the source row holds of the command the inlined source eventually lowers to, for the bound that command's probability of a good pair meets. `artifact_meets_spec_e2e`: `IonQ.qppm` meets `ionq` (its `ensures` and `Pr[ iqGood(…) ] ≥ pGoodNum/pGoodDen`) on every fitted realisation, within the certified synthesis budget; `artifact_meets_spec_ct`: at most `2·10⁻⁹` a request. `artifact_checked`: the artifact passes the located checker. These three take the admission as a hypothesis (`hadm`); the modules below take it from `Admission.main_admitCall_of_requires`. |
| [Callees](Callees.lean) | `calls_contracts`: the call of the first lookup and the call of each point addition meet their callees' admission contracts, with the quantum width `iqQ` and any data width from `iqR0` on, the readout's first record. `call_window`: a call site that meets its contract lowers in the inlined library, to a command that preserves trace and acts below the data width ([GroundLowers](../../../../Descent/Passes/Ground/GroundLowers.lean) `callLowers`, [GroundChannel](../../../../Descent/Passes/Ground/GroundChannel.lean) `callTracePres`, [GroundFresh](../../../../Descent/Passes/Ground/GroundFresh.lean) `callFreshAbove`). `calls_control`: for an exponent window wire `q`, the two calls meet their callees' control contracts; `call_ctl`: the command's channel then commutes with the basis projectors of `q` ([GroundControl](../../../../Descent/Passes/Ground/GroundControl.lean) `callChanPar`). `mapInline_lit`, `lit_gAt`: a call with literal arguments is unchanged by map inlining, so that command is the source library's. `lib_callsOK`, `lit_exec`: every call of the authored library is at its callee's arity and none is placed by a shift, so a run on words of such a call in the authored library that is not refused is its run in the inlined library ([MapInlineExec](../../../../Descent/Passes/MapInline/MapInlineExec.lean) `mapInline_exec`). `iq_windows_ok`: both callees lower to windows meeting `Contracts.WinOK`. |
| [PrintedSpec](PrintedSpec.lean) | `row_clauses`, `row_bounds`: the parsed printed row is the source row with its outcome bound relaxed by `E` then `L`, and its trace-norm bound is `E + 2·L`; `E` is the readout's budget with its first window apart ([HeadReadoutBudget](../../../../Descent/Passes/Budget/HeadReadoutBudget.lean) `headBound`). `program_budgetR`, `program_budget`: the artifact's synthesis requests are the readout's, in the program body. `noise_tables`, `noise_program`: the printed count functions are the gadgets' (kernel checks; they read the tables `Tx`, `Ty`, `T3` and the masks `Rp`, `Rn`). `artifact_meets_printed_spec`: the parsed printed row, `ensures … within ‖Tr_anc(.)‖₁ ≤ E + 2L` and `Pr[ iqGood(…) ] ≥ pGoodNum/pGoodDen − E − L`, for every located realisation. |
| [StochasticSuccess](StochasticSuccess.lean) | `fault_clauses`: the printed `faults`, `success` and `shots` lines are the row's. `success_probability_fault`: `Pr[ iqGood(…) ] ≥ exp(−Λ)·(pGoodNum/pGoodDen − E)` under independent stochastic faults of budget `Λ`. `expected_runs_printed`: the `shots` line. `mean_success`: the mean over the masks, as arithmetic. `printed_budget_at_point`: `E ≤ 2·10⁻⁵` at the paper's 466 bits. `mean_at_point`, `runs_at_point`: `0.4066` and at most `2.46` runs at the paper's figures. |
| [MeanSuccess](MeanSuccess.lean) | `ionq_mean_success`: one theorem from the callees' contracts, the masks' failure bound and the fault budget to the mean over the masks of the probability that the artifact's records hold a good pair, `exp(−Λ)·((max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))² − 1/pGoodDen − E)`. Each run's row context is the point with its own bound numerator (`withNum`). |

## Admission

The certified compilation covers a source that is admitted: every gate on wires below the data
width with its operands distinct, every measured wire apart from its record, every call within the
callee's own conditions. [Admission/](Admission) proves it for the inlined source, the other
audits' way ([Descent/Passes/Admit](../../../../Descent/Passes/Admit/AdmitContractIntro.lean)): one
contract for each gadget, a precondition on its formals and a rank bounding its call depth.

| Module | Statement |
|---|---|
| [Lit](Admission/Lit.lean) | The inlined library as a literal the proofs read (`inlined_lit`), and its 80 names in order. |
| [Contracts](Admission/Contracts.lean) | The contract table `K`. A precondition states the registers' layout, the sizes and the record band. Gadgets called with registers in several orders state disjointness (`Disj`, `Off`); the square-subtract's and the GCD's gadgets, called at one place each, state the program's order of registers. The tactics: `gadget_start`, `callk` (a call site by the callee's contract), `arith`. |
| [Leaves](Admission/Leaves.lean), [Adders](Admission/Adders.lean) | The gadgets that call no other (constant writers, swaps, the tape, the lookups ranked by their depth, the phase lookup's steps), and the measured adder placed on registers: local and wraparound additions and subtractions, complements, the modular addition, subtraction and negation. |
| [SquareParts](Admission/SquareParts.lean), [Square](Admission/Square.lean) | The square-subtract: the digits of the multiples added to the accumulator, the square and its inverse (`sq_step_records`, `sq_inv_records`: their records' offsets are quadratic in the step), the three parts and `iqSquareSub`. |
| [Gcd](Admission/Gcd.lean) | The binary GCD: a step and its inverse, the groups of three steps with their tape, the record and its inverse, and the replays on the dividend (halving, doubling, the exchange of zero with the prime). |
| [Affine](Admission/Affine.lean) | The masked addition and the point addition `iqAffineAdd`: 28 call sites, the ten `CZ` under parities of the lookups' cleared records, its records within `bAff`. |
| [TopReq](Admission/TopReq.lean) | `IqAdm`, the clauses of the row's `requires` the admission reads, and `iq_adm_of_requires`, which reads them off the parsed row; `sq_budget`, `aff_budget`: the budget clauses bound the records the gadgets write. |
| [Top](Admission/Top.lean) | `libK`: every gadget meets its contract (59 proved; the 21 no call reaches have the contract `False`). `main_admitted`, `main_admitCall`, `main_admitCall_of_requires`: the program body is admitted at every parameter point meeting the row's `requires`, with quantum width `3·nb + 10 + 2·gM + 2·w0`, a data width covering the records, and call depth `w0 + wWin + 21`. |

The arithmetic is `omega`'s, with each goal given the hypotheses it needs: `omega` does not end in
useful time on a records goal beside the layout's inequalities and the record budgets, so the layout
and the budgets are kept folded (`Lay`, `Rcd`, `Bud`) and a records goal is first reduced to one
without the data width. `Affine` takes about five minutes and under 5 GB.

## Control reading

The readout argument needs each window to read the exponent window wires as controls, on every
input. [Control/](Control) proves it for the two callees the admission's way: one control contract
a gadget, for a wire `q` below the quantum width, against the judgment of
[Descent/Passes/Ground/GroundControl](../../../../Descent/Passes/Ground/GroundControl.lean) (no gate
of a run targets `q` but a flip; no measurement records into `q`; every body that runs
conditionally or repeatedly is even on `q`) and its contract layer
([ControlContract](../../../../Descent/Passes/Admit/ControlContract.lean)).

| Module | Statement |
|---|---|
| [Contracts](Control/Contracts.lean) | The control contract `KC`. The admission contracts state a gadget's wires against the quantum width they are given and its records above it, so for every gadget but five the control contract is the admission contract twice, at the width `q` (the wires lie below `q`) and at the true width (the records lie above `q`); a call site then has nothing to prove, the caller's two admissions stating both. The two lookups, the two steps of the phase lookup and the point addition keep the true width, with a clause: `q` off the ancillas and the outputs, or `q` among the window wires. The tactics `ctl_start`, `ctl_special`, `upg`, `upgX`, `frz_all`. |
| [Leaves](Control/Leaves.lean), [Arithmetic](Control/Arithmetic.lean) | The 54 gadgets of the arithmetic never target `q` (`frz_*`): the bodies of `Admission/{Leaves,Adders,SquareParts,Square,Gcd,Affine}`. |
| [Lookups](Control/Lookups.lean) | The two lookups and the two steps of the phase lookup never target `q`: an address wire is the control of a Toffoli or under a `CZ`. |
| [Affine](Control/Affine.lean) | `down_*`: a callee's admission precondition at the width `q` from the one at the true width, its registers lying below the window. `ctl_affineAdd`: the point addition meets the judgment and is even on `q`; its own gates on the window are `CZ` under parities and two flips of the lowest window wire in each trip of the phase fix's loop. |
| [Top](Control/Top.lean) | `libKC`: every gadget meets its control contract, for every `q` below the quantum width. |

The proofs take seconds: the obligations are that a wire differs from `q`, from the layout
clauses alone. `omega` is never given a record offset: it splits on every truncated subtraction.

## Exactness

A window is exact when each of its Kraus operators sends an admitted word to a multiple of a word,
the coefficient and the rest of the word depending on the operator only
([Blocks/Exact](../../../Semantic/Shared/Readout/Semiclassical/Blocks/Exact.lean)). It is a
property of the Kraus operators, not of the channel, and a call lowers to its regrouped body up to
sequence association: the regrouping keeps the Kraus operators, in order
([GroundKraus](../../../../Descent/Passes/Ground/GroundKraus.lean) `SrcEquiv.kraus`,
`GAt.call_kraus`). A gadget is then proved on its body with the calculus of
[KrausWords](../../../../QParamSpec/Hoare/KrausWords.lean): `Computes C P O c F`, every Kraus
operator of `C` is zero on the words of `P` or sends each `f` of `P` to `c o f` times the word
`F o f`, for one outcome `o` of the operator; a Hadamard goes with the measurement that follows it
(`Computes.hmeas`, `Computes.mbu`).

The lookup is proved that way, its body composed rule by rule. The point addition is 58 gadgets;
for it the Kraus operators are read off the source once, for every program:
[GroundExec](../../../../Descent/Passes/Ground/GroundExec.lean) `exec` runs a source on a basis
word, given a tape of bits (the outcomes of its measurements and the values its classical
controls read, in order), and `exec_sound` proves that for every Kraus operator of the command
the source lowers to there is a list of bits on whose tapes the run, when not refused, is the
operator's action: zero, or the run's coefficient times the run's word (`exec_kraus`, from
position `0`). The induction is on the call depth and the source: the inversions of
[GroundSource](../../../../Descent/Passes/Ground/GroundSource.lean) give the lowered command of
each construct, a call lowers as its body (`GAt.call_iff`), and the matrices are four facts: a
gate on a word, a projector on a word, and the two branches of a Hadamard followed by the
measurement of its wire (`KrausWords.hmeas_true`, `hmeas_false`). What is left of a window's
exactness is then a statement about `exec` on the source, with no matrix in it.

The lowering's rules invert calls placed by `#i` only, so `exec_sound` is about the map-inlined
source, whose wire expressions are the placements substituted into the callees' bodies. The
interpreter also runs the authored source as written: a call placed by a map runs its callee's
body with the wires sent through the map. [MapInlineExec](../../../../Descent/Passes/MapInline/MapInlineExec.lean)
`walk_exec` proves that the two runs agree, by induction on the source's call depth along the
walk of map inlining, with the relation between the two contexts that
`MapInlineSound.walk_sound` uses for the lowering; `mapInline_exec` is the statement for a file.
A premise about a run is therefore stated on `IonQ.prog` as it is written.

| Module | Statement |
|---|---|
| [Lookup](Exact/Lookup.lean) | `call_body`: the Kraus operators of a lowered call of the inlined library are those of the callee's regrouped IR. `qromWord`: the lookup on words. `leaf_computes`: the leaf's loop writes the entries' bits under the control. `qrom_step_word`: one level of the lookup on words. `qrom2_computes`: by induction on the depth, a lowered call of `iqQrom2` computes `qromWord` with the coefficient `(√2/2)^(2^d − 1)`: the two halves of the table under the AND of the control and the top address wire, the AND uncomputed by measurement, its phase repaired at once. |
| [Contracts](Exact/Contracts.lean) | The named contracts, on words. `firstBits`, `IqFirst`: what the model reads of the first lookup's words. `addRun`: the run of the point addition of window `m + 1` by `exec`, in the authored library with its placed calls, on a word with the exponent value on the window wires. `IqAdd`: for every tape the run is zero on every admitted word, or ends on every admitted word in a clean word with the model's data and a coefficient that is a function of the tape alone; some tape is of the second kind. `IqContracts`: the two, the clean word after the flag's flip, and that a word is determined by its data and its rest. |
| [FirstWindow](Exact/FirstWindow.lean) | `first_exact`: the first window is exact for every model that reads the first lookup's words (`Contracts.IqFirst`). |
| [Addition](Exact/Addition.lean) | `add_exact`: the window of each point addition is exact for every model that reads the point additions' runs (`Contracts.IqAdd`): each Kraus operator of the lowered call is the run of the inlined source on its tape (`GroundExec.exec_kraus`), which is the run of the authored source (`Callees.lit_exec`), zero when the tape is refused by its own tags. `iqContracts_exact`: the named contracts give what the program's proof uses (`Composition/Contracts.IqExact`). |

The runs of the point addition are not proved (`IqAdd` is a premise): its gadgets are the
paper's arithmetic, now a classical computation with signs. They are described callees first in
[Run](#runs).

## Runs

The run of a gadget of `IonQ.prog` on basis words, by the reference interpreter, in the calculus
of [GroundRun](../../../../Descent/Passes/Ground/GroundRun.lean): `WRun.Is r s L c f n`, the run
`r` from the state `s` is zero unless `L`, and when `L` it ends with the coefficient multiplied
by `c` in the word `f`, `n` positions on along the tape. Descriptions compose (`Is.bind`), a loop
of releases by `runList_releases`, a loop of gates by `runList_word`. A description holds for
every wire function, so a caller that places the gadget by a map uses it as it is. The cell every
measured uncomputation is made of is `exec_releaseBy`: a Hadamard on a wire, its measurement
into a clear record, and under the record a correction and the wire's flip; the tag must be the
outcome `o`, the wire is left clear, and the coefficient is `(√2/2)·(−1)^(o ∧ wire)` times the
correction's phase.

| Module | Statement |
|---|---|
| [Leaves](Run/Leaves.lean) | `andRelease_run`: `iqAndRelease(cb)` releases the AND on its third wire: coefficient `(√2/2)·(−1)^(o ∧ (wire ⊕ a·b))`, `√2/2` when the wire holds the AND. `xClear_run`: `iqXClear(n, base, cb)` leaves the register clear and the outcomes in the records, with the coefficient `(√2/2)^n` and the sign of the outcomes' inner product with the register's value (`clearSign`), which the point addition's phase lookup repairs. |
| [Adder](Run/Adder.lean) | The measured adder `gidneyAddNoCarry(n, cb)`. `fwdProp_run`, `cascade_run`: the forward sweep and the cascade on the stage labels of [WireLabels](../../../Semantic/Shared/Arithmetic/MeasuredAdder/WireLabels.lean) (three registers on any wire maps). `revInt_cell`, `revFirst_cell`: a reverse cell, three or two `CNOT`s and the carry released by measurement with the correction `X(b); CZ(a, b); X(b)`. `addNoCarry_run`: from the addend `X` and the target `Y` on the rails, carries and records clear, the run is live when every tag is its outcome and leaves the addend, the sum `X + Y` on the target, the carries clear and the outcomes in the records, with the coefficient `(√2/2)^(n − 1)`. `forward_run`, `addCarry_run`: `gidneyForward(n)` with the carry out, and `iqAddCarry(n, cb)`: the sum's `n` low bits on the target and the carry out of the top bit on the carry wire `n − 1` (`topCarry`), the other carries released. `localAdd_run`: `iqLocalAdd`, the adder placed by the map `triPad` (the addend's first `w` wires from `sA`, a pad from `zB`): the call's map is composed into the adder's wire function (`triPad_a`, `triPad_b`, `triPad_c`) and the adder's description is used as it is. |
| [Compare](Run/Compare.lean) | The measured comparison. `cmpRelease`: the release of a comparator's carry, which holds the AND of its operand wires, so no sign is left. `cmpReverse_run`: `iqCmpReverse(d, cb)` undoes the forward sweep, every carry released into its record, coefficient `(√2/2)^d`. `mbuLT_run`: `iqMbuLT(d, cb)` releases a wire that holds `h` by measurement and repairs the sign by a comparison: the registers are left as they were, the carries clear, and the coefficient is `(√2/2)^(d + 1)·(−1)^(o ∧ (h ⊕ κ))`, `κ` the carry out of the first register plus the complement of the second: no sign when `h` is that carry. |
| [ModAdd](Run/ModAdd.lean) | The approximate modular addition. `xorConst_run`, `cxConst_run`: the constant writers. `wrapAdd_run`: `iqWrapAdd(w, kap, del, K, sA, tW, tL, cB, zB, cb)` on the caller's wires, for registers laid out as `WrapLay` (pairwise disjoint, but that the pad may lie among the carries the constant's addition does not use): the target becomes `wrapVal` (the window's sum on its top `w` bits; `K` added into its `kap` low bits when the window addition carried out, the carries out of them dropped), every other register is left as it was, the records hold the outcomes (`wrapRec`), and the coefficient is `(√2/2)^(w + kap + del − 1)·(−1)^(o ∧ (wrapCarry ⊕ wrapCmp))`: the sign is absent exactly when the comparison of the top `del` bits is the carry, the condition the OCaml model calls `ok`. The words between the gadget's five statements are nests of segments ([Segments](../../../Semantic/Shared/Arithmetic/MeasuredAdder/Segments.lean) `seg`), read at a wire by its place. `modAddAt_run`: `iqModAddAt`, the wrap addition on a whole register. |
| [ModSub](Run/ModSub.lean) | The complement and the subtraction. `complAt_run`: `iqModComplAt(n, kap, K, cb, bB, cB)`: the register becomes `complVal` (every bit complemented, `2^kap − K` added into the `kap` low bits, the carries out of them dropped), the carries and the pad are left clear, the coefficient is `(√2/2)^(kap − 1)`: no sign. `subAt_run`: `iqModSubAt`, a complement, the wrap addition and a complement: the second operand becomes `subVal`, the coefficient is `(√2/2)^(n + 3·kap + del − 3)` with the wrap addition's sign at the complemented operand; the three calls' words are put in order by `seg_comm` and `seg_idem`. |
| [ModNeg](Run/ModNeg.lean) | The negation. `topEqLow_run`: `iqTopEqLowAt`, each of the register's top `tau` bits becomes whether it equals the low bit. `andLadder_run`: `iqAndLadderAt`, the ANDs of those bits on the ladder wires (`ladd`). `andLadderRelease_run`: `iqAndLadderReleaseAt`, every ladder wire released by measurement from the AND of its operands, coefficient `(√2/2)^(tau − 1)`. `negAt_run`: `iqModNegAt(n, kap, tau, K, cb, aB, bB, cB)`: the register becomes `negVal` (the complement with `K − 1`, XORed with `2^n − K` when its top `tau` bits all equal its low bit), the carries are left clear, and the coefficient is `(√2/2)^(kap + tau − 2)` with no sign, when the top `tau` bits of `2^n − K` equal its low bit; `modulus_top_eq_low`: an odd `K ≤ 2^(n − tau)` meets that. |
| [Slices](Run/Slices.lean) | The squarer's slice arithmetic. `complC_run`: `iqComplC(n, kap, K, tB, cB, zB, cb)`: `K` added into the target's `kap` low bits, the carries out of them dropped, then every bit complemented (`complCVal`); the carries and the pad are left clear, coefficient `(√2/2)^(kap − 1)`, no sign. `localAddAt_run`: `iqLocalAdd` on the caller's wires, for the five registers of a slice gadget (`SliceLay`): the slice `X`, padded by `rr` clear wires, is added into a window of `w + rr` wires of the target, the carry out dropped. `localSub_run`: `iqLocalSub`, `iqComplC`, the slice addition into the window from `t`, `iqComplC`: the target becomes `localSubVal`, no sign. `wrapSub_run`: `iqWrapSub`, `iqComplC`, the wrap addition into the target's top `w` bits, `iqComplC`: the target becomes `wrapSubVal`, and the only sign is the wrap addition's at the complemented target. `addBDigit_run`: `iqAddBDigit`, a branch on the program constant `sg`: the slice is added into the window from the digit's position (`sg = 0`) or subtracted; the release count `digitR`, the tape positions and the records depend on `sg`. `addBDigits5_run`: five digits one after the other from a word whose target holds `T` over a word that keeps the slice register and the clear scratch (`SliceInv`): the target becomes `digitsVal … 5 T` over the digits' records, each in its slot (`digitsRec`). |
| [Release](Run/Release.lean) | Runs made of releases only: `Rel tape run s r f`, the run is live when each of its `r` tags is its outcome (`relLive`), multiplies the coefficient by `(√2/2)^r`, reads `2·r` tape positions and ends in the word `f`; `Rel.bind`: one after the other, the counts added; `Rel.after_word`, `Rel.then_word`: a step that only changes the word before or after; `Rel.loop`, `Rel.forRange`: a `for` loop of such runs through stage words, the counts summed (`relSum`). `SRel run s L r B f n`: a run of `r` releases with the sign `(−1)^B`; `SRel.bind`: the signs multiply. `relChain5`: five runs of releases through stage words. `RecT cb tot F`: `F` changes the records `[cb, cb + tot)` only; such changes compose and pass a register written off the records (`RecT.comm`). |
| [ProductB](Run/ProductB.lean) | The product added and subtracted. `addBPlus_run`: `iqAddBPlus(n, ns, kap, del, rr, K, sB, tB, cB, zB, cb)`, `n` even: the product's low half by the wrap addition into the target's top half, then its high part by the five digits `tcE0 … tcE4`, `tcD0 … tcD4`, constants of the program read from the environment: the target becomes `digitsVal sg t … 5 (wrapVal …)`, and the only sign is the wrap addition's. `addBMinus_run`: `iqAddBMinus`, the wrap subtraction then the digits with their signs flipped. |
| [ProductC](Run/ProductC.lean) | The product's high half, digit by digit with wrap. `addCDigit_run`: `iqAddCDigit(n, kap, del, K, sg, d, sB, tB, cB, zB, cb)`: the low `n − d` bits of the slice are added into the target's top `n − d` bits by the wrap addition (`sg = 0`) or subtracted by the wrap subtraction; a signed run of releases (`Release.SRel`) whose count, tape positions, live tapes, sign, target and records are functions of `sg` (`cdigCnt`, `cdigLen`, `cdigLive`, `cdigBad`, `cdigVal`, `cdigRec`). `addCDigits5_run`: five such digits one after the other: the target `cdigsVal … 5 T`, the sign the XOR of the digits' (`cdigs5Bad`). |
| [Accum](Run/Accum.lean) | Accumulating a slice into a window. `padSub_run`: the window complemented, the padded addition, the window complemented: the slice subtracted. `accIte_run`: the branch on a program constant between the padded addition and that; the window becomes `accVal sg w rr X Y`. `key_mod`, `acc_congr`, `acc_inv`: modulo `2^(w + rr)` a step reads the window's bits only and the step of the opposite sign undoes it. `chainVal`, `chainRec`: a chain of steps on one target, each with its records in its own slot (`chainRec_inv`, `chainRec_recT`). |
| [HsG](Run/HsG.lean) | The scratch registers of the high half. `hsDigit_run`: `iqHsDigit`, the top `d` bits of the slice added into `H` or subtracted, nothing at `d = 0`. `hsCompute_run`, `hsUncompute_run`: the five digits and the five in reverse with their signs flipped; `hs_roundtrip`: the uncompute restores `H` modulo `2^hw`. `gDigit_run`, `gCompute_run`, `gUncompute_run`, `g_roundtrip`: the same for `G`, into whose bits from the digit's position `H` is added or subtracted. |
| [ProductCMinus](Run/ProductCMinus.lean) | The product's high half subtracted. `addCMinus_run`: `iqAddCMinus(n, kap, del, rr, K, gw, hw, sB, tB, cB, zB, gB, hB, cb)`: the five wrap digits with their signs flipped, `H` then `G` computed from the slice, `G` subtracted from the target's low window, `G` then `H` uncomputed. The target becomes `cmVal`; `G` and `H` are clear again (`g_roundtrip`, `hs_roundtrip`) and every other register is as it was; the records hold the six phases' outcomes (`cmRec`); the sign is the wrap digits'. The eight registers are disjoint by the layout `CMLay`. |
| [Square](Run/Square.lean) | The squarer's triangle, on the five registers `SqLay` (argument, two pad wires, square, carries, records). `fan_run`: the fan of `CX` gates from bit `si` onto the higher bits and the pad (`fanW`; it undoes itself, `fanW_fanW`). `xSub_run`: complement by a loop of `X`, the padded addition of an addend on the slice wires and the pad (`Slices.padAddA_run`), complement. `squareStep_run`, `squareUnstep_run`: `iqSquareStep(n, si, xB, pB, vB, cB, cb)` subtracts the step's addend `sqAdd n si X` (the bits above `si`, each XORed by bit `si`, then bit `si` twice) from the window of `n + 1 − si` wires from bit `2·si + 1` of the square, `iqSquareUnstep` adds it; `n − si` releases. `square_run`: `iqSquare(n, xB, pB, vB, cB, cb)`: the argument subtracted from the low `n + 1` bits, then for each bit below the top a sign extension (`sqExt`) and its step, then the top bit of the square XORed by the argument's: the register becomes `sqVal n X V`, with `sqRel n` records in order. `squareInv_run`: `iqSquareInv`, `n ≥ 2`: the same in reverse with the addends added, the register `sqInvVal n X V`. `sqInv_sq`: the inverse undoes the squarer on every register. `sqRel_eq`: `sqRel n = n·(n + 3)/2 − 1`. |
| [SquareValue](Run/SquareValue.lean) | The squarer computes the square. `sqVal_zero`: `sqVal n X 0 = (X mod 2^n)²` for `n ≥ 1`; `sqInvVal_sq`: the inverse clears it. The register is read as a signed number: before the step of bit `i` it holds, on `n + 1 + i` bits in two's complement, `sqSigned x i = x² − 4^i·Y·(Y + 1)` with `Y = ⌊x / 2^i⌋` (`sqLoop_inv`); this fits the signed range (`sqSigned_bounds`), so the copy of the top bit is a sign extension, and a step's addend takes it to the next (`sqSigned_succ`). |

| [Frame](Run/Frame.lean) | Descriptions of runs apart from the data. `Desc`: the tapes on which a run is live, its count of releases, the tape positions it reads, the records it uses and the change it makes to them, a function of the tape position and of the first record wire. `Shaped run s D f`: the run has the description `D`, leaves no sign and ends in the word `f`. `Desc.then`, `Shaped.bind`: one after the other, the second from the position and the record wire where the first ends; `Desc.Fits`: the change of records stays in its slot. `Inv3`: a word between two calls of a gadget that writes up to three registers and consecutive record slots (it is the first word off them, holds three values, has the later records clear); `Inv3.wrA`, `Inv3.wrT`, `Inv3.wrV`: a call that writes one register; `Inv3.final`: the word after the gadget when the two other registers hold again what they held. |
| [SquareSub](Run/SquareSub.lean) | The square-subtract, for the inputs on which every wrap addition's truncated comparison is its carry (`wrapOk`, `cdigs5Ok`): on them a wrap addition leaves no sign, and a gadget is a shaped run. `addBPlus_shaped`, `wrapSub_shaped`, `addBMinus_shaped`, `addCMinus_shaped`: the callees. `SSLay`: the nine registers (the argument on `n + 1` wires, the pad, the square, the target, the carries, the adder pad, `G`, `H`, the records). `sqLow_run`: `iqSqLow`, the square of the low half, added shifted by half the width and subtracted (`sqLowVal`). `sqHigh_run`: `iqSqHigh`, the square of the high half, added shifted by half the width and subtracted shifted by the whole width (`sqHighVal`). `sqCross_run`: `iqSqCross`, the low half added into the high half and its carry wire, the square of the sum subtracted shifted by half the width (`sqCrossVal`), the sum undone. `squareSub_run`: `iqSquareSub`, the three parts: the target becomes `squareSubVal`, every other register is left as it was, the description is `squareSubDesc`. |

| [GcdLeaves](Run/GcdLeaves.lean) | The reversible leaves of the recorded GCD: they measure nothing and only change the word. `cswap_run`: `iqCswap(n, ctl, aB, bB)` swaps two registers when the control wire is set (`cswapW`, `cswapW_val`). `shrLoop_run`: the ascending chain of `CX` pairs on `m + 1` wires: wire `i < m` takes the XOR of the bottom wire and wire `i + 1`, the top wire takes the bottom wire (`shrW`), a shift down by one when the bottom wire is clear. `shlLoop_run`: the descending chain, its inverse (`shlS`). |

| [GcdFlags](Run/GcdFlags.lean) | The six flag wires that three GCD steps leave. `compress6_run`, `decompress6_run`: `iqCompress6(b)` and `iqDecompress6(b)`, gate by gate: the six wires take `c6bits`, `d6bits` of what they held; `d6_c6`, `c6_d6`: each undoes the other (64 cases). `pairLoop_run`: a loop of pairs `CX (P k) (Q k)`, `CX (Q k) (P k)`: wire `Q k` takes the XOR of the two, wire `P k` what `Q k` held (`pairS`). `gcdStore_run`, `gcdFetch_run`: `iqGcdStore` and `iqGcdFetch`, that loop between the five flag wires and the wires `flagWire M j uB wB k`, the top wires of `w` and `u` in turn. |

| [GcdCompare](Run/GcdCompare.lean) | The comparison of the binary GCD. `cmpAnd_run`: `iqCmpAnd(d, cb)` under any placement: the target register complemented, the forward sweep, a `CCX` from the flag wire `3·d` and the top carry onto the flag wire `3·d + 1`, the sweep undone by measurement and the target complemented back. A run of `d` releases with no sign: the registers and the carries are as they were, the second flag is XORed by the first flag and the carry out of `X + Yc`, the records hold the outcomes. |

| [GcdStep](Run/GcdStep.lean) | A step of the recorded binary GCD. `triAdd_run`: the measured adder placed on three registers. `gcdStep_run`: `iqGcdStep(D, tr, uB, wB, zA, zM, cB, cb)`, `zM = zA + 1`, on the five registers `GLay` (`u`, `w`, the two flags, the carries, the records), the flags, the carries and the records clear: the first flag becomes `gsA`, the XOR of the registers' bits 1; `w` becomes `gsW`, `w + u` or (between two complements under the flag) `w − u`, then the chain of `CX` pairs (`shrVal`, a halving when the low bit is clear); the second flag becomes `gsM`, under the first the comparison of the registers' top `tr` bits; and the registers are swapped when `gsM` is set. A run of `D − 1 + tr` releases with no sign, the records in order. `gcdUnstep_run`: `iqGcdUnstep`, the step in reverse from any two flags: the swap undone under the second flag, that flag XORed by the comparison under the first (`guM`), `w` shifted up by the descending chain (`shlVal`) and `u` added into it or, between two complements, subtracted (`guW`), the first flag XORed by the registers' bits 1 (`guA`). |
| [HalveMod](Run/HalveMod.lean) | The halving and the doubling modulo `2^n − K` of the binary GCD's division and multiplication, on a register of `n + 1` wires at `bB`, a scratch of `2·kap` wires at `cB` and `kap − 1` records. `halveMod_run`: `iqHalveMod(n, kap, K, bB, cB, cb)`: the top wire takes the low bit, `K` is subtracted from the `kap` low bits under it (the constant written on the scratch, the measured adder between two complements), the chain of `CX` pairs shifts the register down and the top wire is cleared by the bit below it: the register holds `halveVal`. `doubleMod_run`: `iqDoubleMod`, the reverse: the top wire and the bit below it exchanged by two `CX`, the register shifted up by the descending chain (`shlVal`), `K` added to the low bits under the top wire, and the top wire XORed by the low bit: the register holds `doubleVal`. Each is a run of `kap − 1` releases with no sign, the scratch clear again. The values are closed forms of the register's number (`hmSub`, `hmShr`, `hmEnd`; `dmStart`, `dmShl`, `dmAdd`); that they are the halving and the doubling of a residue is not proved here. |

The gadgets above these (the rest of the binary GCD, the lookups and the phase repair) are not
described yet.

## The numbers at the paper's point

| Term | Value | Source |
|---|---|---|
| mean before errors | `≥ 0.553` | `Success/PaperPoint.paper_oracle_success`, with `p_f ≤ 0.03346` a premise |
| `E` | `≤ 2·10⁻⁵` | 466 bits, each at most `29·10⁻⁹ + 2⁻²⁸` under the certified Clifford+T policy (`printed_budget_at_point`) |
| `Λ` | `≤ 0.30731` | the paper's own count at its own rates ([SuccessModel](../../Resource/Logical/SuccessModel.lean)); no listing of this program on the paper's architecture exists, so these are not the locations of a validated run |
| mean success | `≥ exp(−0.30731)·0.55297 ≥ 0.4066` | `iq_value`, `mean_at_point` |
| runs | `≤ 2.46` | `runs_at_point` |

## Form

Why this folder differs from the other audits' in form. The stage is 1.9 MB with 80 gadgets, four
times the largest other. The code generator does not walk its literal, so the artifact is bound
without compilation. The kernel check of the whole library at once exceeds a worker's 8 GB, and a
worker keeps what each check allocated, so the library is checked one gadget at a time in files of
ten. Build with `LEAN_NUM_THREADS=2 lake build FormalRV.Targets.IonQ`.
