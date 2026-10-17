# Validation status — 2026-10-17

The target is the gate-based nanosecond, physical-error `10^-4` RSA-2048 point of
[2211.07629v1, Appendix F](https://arxiv.org/html/2211.07629v1). The audit is incomplete.

| Check | Result and scope |
|---|---|
| Existing OCaml `progc` | Generated 2,121 lines; the subsequent `--check` was line-identical, exit 0; source remains parametric |
| Existing OCaml `prepare_qec --code surface --distance 13 --requires` | Generated 1,610,481 bytes, exit 0; ordinary surface-code lowering, not the paper's PSSPC packing |
| Stage-folder conversion | Existing shared converter retained byte-identical joined text |
| Lean source bindings | `lake env lean Semantic/Bindings/Source.lean` passed, exit 0; three definitional-equality reuse theorems |
| Lean dedicated build target | `lake build FormalRV.Targets.Beverland2022` passed, exit 0, 3,718 jobs; receipt in `LeanBuild.log` |
| Final joint Lean build | Pinnacle and Beverland targets passed together, exit 0, 3,726 jobs, including presence facts preventing vacuous reuse equalities |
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
coherent marginal action, and the actual readout suffix's exact record/reset channel.
The readout uses a shared theorem in `QParamSpec/Hoare/ExpMeasure.lean`; the arithmetic
reuses the existing GE2021 proof modules. No new axioms or assumed whole-program
correctness premise is introduced.

The loaded action is `rmQN T`. The expanded multiplication module now extracts the
actual parsed source requirements to identify `T` with the intended straddled modular
table, prove its word bounds, and establish the `Tbar` unlookup identity. Its offset
bound follows from the explicit source guard. Reusing the existing arithmetic proofs,
the two-pass word map advances the ideal residue set for indices satisfying `GoodIx`;
a separate theorem identifies the terminal reference residue. These scalar/set results
are not a composed coherent theorem for the recycled program. The feedback invariant,
whole-loop composition, bad-index approximation-bound transport, adaptive Fourier
equivalence and factoring success remain open.

Validation for this checkpoint: all four new semantic modules export successfully
with direct Lean checks; their `#verify_clean` gates accept standard axioms only.
The direct `lake env lean FormalRV/Targets/Beverland2022.lean` check exits 0.
Both paper source-binding modules were freshly checked against the isolated source
checkout. The full Lake target rebuild was not completed for this checkpoint. A fresh direct
check of the expanded multiplication module passes all ten `#verify_clean` gates
(two existing and eight new), with standard axioms only.

## Physical transformation checkpoint

The [PSSPC implementation](../Inputs/PSSPC/README.md) transforms the full authored
parametric source using the existing languages and signed Pauli algebra. It
delegates 28 static T-injection sites to external-ancilla helpers. The conservative
Clifford-frame traversal leaves 90 static data-quarter sites in 13 bodies at
unresolved interfaces; these are syntactic counts, not RSA execution counts.
Strict mode refuses this remainder. The retained stages use the explicitly named
boundary-materialization mode.

All 8,604 signed-frame, branch-amplitude, scope and negative-control checks pass.
Exact QPPM regeneration passes. Ordinary distance-13 QEC generation produces
1,550,698 bytes with 116 outstanding layout obligations and seven quantified
table preconditions not carried into QEC. The existing conditional/AutoCCZ
proof boundary also remains. The system compiler refuses the missing `react`
input; no system listing or VM verdict is produced.

The public Appendix D description uses selected measurement outcomes to expose
dynamic layers. Its sampled outcome trace is unavailable in the retained public
evidence. Completing global frame transport, external synthesis for the remaining
forms, two-tile packing, machine services and semantic composition is still required.
The transformation tests and generated stages do not certify the paper's resource point.
