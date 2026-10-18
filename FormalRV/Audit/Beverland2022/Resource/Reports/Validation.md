# Validation status — 2026-10-17

The target is the gate-based nanosecond, physical-error `10^-4` RSA-2048 point of
[2211.07629v1, Appendix F](https://arxiv.org/html/2211.07629v1). The audit is incomplete.

| Check | Result and scope |
|---|---|
| Existing OCaml `progc` | Generated 2,121 lines; the subsequent `--check` was line-identical, exit 0; source remains parametric |
| Existing OCaml `prepare_qec --code surface --distance 13 --requires` | Generated 1,610,481 bytes, exit 0; ordinary surface-code lowering, not the paper's PSSPC packing |
| Stage-folder conversion | Existing shared converter retained byte-identical joined text |
| Lean source bindings | `lake env lean Semantic/Bindings/Source.lean` passed, exit 0; three definitional-equality reuse theorems |
| Initial Lean dedicated build | Earlier source-binding checkpoint passed, exit 0, 3,718 jobs |
| Current joint Lean build | Pinnacle and Beverland targets passed together, exit 0, 4,251 jobs, including the complete cleanup sweep, chronological record ledger, readout-window channel and actual source-cycle proof; current receipt in `LeanBuild.log` |
| Production system lowering | Refused: `missing required machine input react`; exit 1 |
| Resource VM | Not run: no admitted system listing or complete concrete inputs |

The production refusal is evidence of an enforced input boundary, not a physical resource
verdict. The omitted classical and routing services are listed in
[PaperPoint.json](../Inputs/PaperPoint.json). The machine declaration uses the paper's rounded
8.72M-qubit capacity; it does not silently replace that value with a derived count.

Reproduce logical generation from the repository root using the built `main.exe`:

```text
main.exe progc FormalRV/Audit/Beverland2022/Beverland2022.prog --write --force
prepare_qec.exe FormalRV/Audit/Beverland2022/Beverland2022.qppm --code surface --distance 13 --requires -o FormalRV/Audit/Beverland2022/Beverland2022.qec
main.exe lower FormalRV/Audit/Beverland2022 --machine FormalRV/Audit/Beverland2022/Resource/Inputs/paper_ns_e4.machine --check
lake env lean FormalRV/Audit/Beverland2022/Semantic/Bindings/Source.lean
```

Generation uses the existing compiler, parser, program-stage readers, code family, and
machine syntax. No new syntax, surrogate physical code, guessed unpublished algorithm
parameters, or default-filled machine is used.

The 83 imported GE2021 members use `../GidneyEkera2021/GE2021.shared.prog/<member>`,
relative to the logical stage's parent directory. Both OCaml and Lean loaders accept
this form, as does the existing audit-layout check. Changing from repository-relative
include spelling left the generated QPPM byte-identical; QEC input and output are unchanged.
`LeanSourceCheck.log` records the fresh source recheck after that path correction:
exit 0, no Lean diagnostics, with all three source-definition equalities checked again.

Required next work: instantiate a justified full arithmetic input; complete the top-level
semantic composition; implement and validate PSSPC Clifford elimination and packing;
bind factory supply, physical scheduling, classical services, and error budgets; then
compile a system listing and run the resource VM. Successful component generation does
not close any of those gaps by itself.

## Logical proof checkpoint

The checked source requires `Ninv < 2^(bits + cm)` and
`2^(nA - ehL) <= (N - 1)//2` explicitly. Inverse congruence alone does not imply
the canonical inverse range. The second condition keeps the table decoder's
exponent offset nonnegative. The canonical QPPM regenerates exactly;
the QEC bytes are unchanged because its current format carries gadget requirements
but has no corresponding program-level requirement slot. This bound is not a new
QEC admission result.

The [semantic index](../../Semantic/README.md) identifies the new Lean evidence:
closed-environment transport for the 41 imported arithmetic gadgets, coherent coset
preparation and the two-preparation prefix, the loaded multiplier's table-driven
coherent marginal action, and the actual feedback/readout cell's exact record/reset channel.
The readout uses a shared theorem in `QParamSpec/Hoare/ExpMeasure.lean`; the arithmetic
reuses the existing GE2021 proof modules. No new axioms or assumed whole-program
correctness premise is introduced.

The loaded action is `rmQN T`. The expanded multiplication module now extracts the
actual parsed source requirements to identify `T` with the intended straddled modular
table, prove its word bounds, and establish the `Tbar` unlookup identity. Its offset
bound follows from the explicit source guard. Reusing the existing arithmetic proofs,
the two-pass word map advances the ideal residue set for indices satisfying `GoodIx`;
a separate theorem identifies the terminal reference residue. These scalar/set results
are not a composed coherent theorem for the recycled program. The per-cell feedback phase,
history-word update and register restart are proved. The exact feedback phase is
`exp(-2πi*(p mod 2^u)/2^(u+1))`. The shared adaptive kernel now equals the
inverse-Fourier coefficient exactly, with unchanged input and outcome order; the
proof reuses the existing phase algebra through a shared phase-character theorem.
Source-derived record spans and geometry connect the actual five-wire layout to
the reused arithmetic contract. The parsed outer-loop bounds and requirements
establish that full and partial windows visit every exponent bit exactly once
in chronological order. The complete inner readout loop has a finite-outcome
channel for arbitrary coherent spectator pairs and history mixtures. Its labels
retain earlier records and inactive controls, write each outcome, and reset every
active wire. Fresh records and the initial history remain explicit state premises.
The prepared state meets the first multiplication's admission condition; the
coherent multiplication marginal retains all readout records, and each readout/reset
outcome preserves the next multiplication's workspace admission. The mathematical
five-bit reference window has the required reversed bit order, including a window
that straddles the two exponent registers. Relating it to the live recycled wires
remains part of the loop induction. The actual reload call has the uniform
active-window channel with exact amplitudes, assuming the five recycled wires
start clear; it retains inactive controls, readout records and arithmetic admission.
The actual source cycle now composes reload, verified multiplication and the
complete readout into an exact coherent-pair outcome channel. Canonical source
elaboration and all 18 multiplication arguments are pinned. Only the current
arithmetic record band is forgotten; the readout history and every new outcome
are retained. Its proof obtains the multiplication action from the existing
verified contract, rather than assuming an implementation or channel identity.
The cycle's layout, table, clear-wire, admission, history and fresh-record premises
still need to be established at every iteration.
The whole-loop induction, bad-index approximation-bound transport,
equality of the actual outcome distribution to the inverse-Fourier distribution,
and factoring success remain open.

Validation for this checkpoint: both dedicated targets pass together, exit 0,
4,251 jobs. The expanded multiplication module accepts ten `#verify_clean` gates,
the source-bound readout module twenty-four, geometry twelve, preservation/reload
ten, the complete readout window fourteen, and the source cycle seven. Pinnacle's
compact lookup accepts thirty-six gates; its shared record-rank and fanout modules
accept two and five. The two shared adaptive-conjugation gates, the new shared
phase-character gate, and seven arithmetic-locality gates also pass. All use
standard axioms only. The current full joint receipt is [LeanBuild.log](LeanBuild.log).
The earlier 4,248-job window-interface checkpoint is retained in commit `c9288142`,
and the 4,243-job source/cache refresh in `e1f9badb`; the direct checks and older
3,726-job checkpoint are historical evidence, not substitutes for this build.
The isolated checkout used the same pinned package sources from the primary
checkout, with its own FormalRV exports; no other checkout's FormalRV export was
placed ahead of the audited sources.

## Physical transformation checkpoint

The physical transformation tests and generated-stage results below are retained
from the earlier checkpoint; they were not rerun for this Lean proof checkpoint.

The [PSSPC implementation](../Inputs/PSSPC/README.md) transforms the full authored
parametric source using the existing languages and signed Pauli algebra. It
delegates 28 static T-injection sites and the actual symbolic feedback rotation to
external-ancilla helpers. Both rotation signs and every outcome branch retain the
coherent data action; existing allocation rebases the synthesis service's local
workspace after its live target and parity records. The conservative
Clifford-frame traversal leaves 90 static data-quarter sites in 13 bodies at
unresolved interfaces; these are syntactic counts, not RSA execution counts.
Strict mode refuses this remainder. The retained stages use the explicitly named
boundary-materialization mode.

All 8,974 signed-frame, branch-amplitude, scope and negative-control checks pass,
including zero-based synthesis workspaces through both existing allocators.
Exact QPPM regeneration passes. Ordinary distance-13 QEC generation produces
1,597,550 bytes with 116 outstanding layout obligations and seven quantified
table preconditions not carried into QEC. The existing conditional/AutoCCZ
proof boundary also remains. The system compiler refuses the missing `react`
input; no system listing or VM verdict is produced.

The public Appendix D description uses selected measurement outcomes to expose
dynamic layers. Its sampled outcome trace is unavailable in the retained public
evidence. Completing global frame transport, external synthesis for the remaining
forms, two-tile packing, machine services and semantic composition is still required.
The transformation tests and generated stages do not certify the paper's resource point.

## Conditions for the final success theorem

Appendix F identifies the public RSA-2048 challenge integer and trial generator 7;
the integer is not an undisclosed implementation parameter. The original trace's
`cm`, `nA` and `ehL` remain unfixed by the retained evidence. Once those and the
arithmetic input are fixed, the checked table law determines the table entries.
The separate repository RSA-shaped witness uses a different integer and generator
5; it must not be substituted for the paper's input.

The existing theorem
[`GERunway.rw_pure_selected_ge_recoverable`](../../../GidneyEkera2021/Semantic/FullState/Top/TopRwRecover.lean)
provides the intended success interface. With `ell = ehL` and `m = nA - ehL`, it
additionally requires distinct primes `p,q` with `N=p*q`, the offset relation
`2*(d+2^m+1)=p+q`, `d<2^m`, and no positive exponent below
`2^nA+d*(2^ell-1)` sending `g` to 1 modulo `N`. The current source guard does not
establish these conditions. In particular, the inverse certificate already gives
coprimality, but does not prove this finite order condition for generator 7.
The theorem's full-register layout belongs to a mathematical reference. The
authored source retains five recycled exponent wires; transferring the result
requires a proved equality of outcome marginals with that reference.

Its sampling parameters require `nA>=5`, `A>0` and `0<r0<=2^m`. For the one-piece
arithmetic error estimate, the additional budget is
`4^(B+1) * (2*numMults*(numWinMul+2)) <= 2^cm`. The resulting bound is
`1 - ehTail(ell,m,A,r0) - 2^(-B)`; a claimed positive target probability needs a
separate numeric bound. These are explicit mathematical conditions, not evidence
that the paper's hidden parameters or the RSA challenge satisfy them.
The paper's one-third execution-error budget is a separate fault budget; it does
not by itself prove a two-thirds factoring-success probability. The mathematical
sampling, finite-arithmetic and physical-fault bounds must be composed explicitly.

The recycled source still needs coherent loop composition, arithmetic-error
transport, and identification with the two-register distribution before this
success theorem can be applied. Recoverability also does not implement classical
candidate enumeration, factor validation, or retry. Those program obligations
must be proved, rather than inserted as correctness assumptions.
