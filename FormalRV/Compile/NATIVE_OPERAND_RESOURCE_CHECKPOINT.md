# Native source-operand checkpoint — 2026-09-17

Resource deliverables: R2 (source coverage and operands) and R3 (prepared-port accounting).

`NativePlanOperands` extends the combined native-plan gate with the actual `Rules1.of_factor`
address calculation. Data addresses use quotient/remainder by the declared positive `code.k`;
ancilla addresses come from the newest usable prepared-port binding. The gate checks family,
Pauli axis, patch, logical index, factor count/order and loop binding depth. Measurement
operands are read from the actual emitted surgery; frame and opaque rotation operands are
checked directly. Existing protocol checks compare all redundant merge/extract/split fields.

It checks local port transitions for T/Y/CCZ preparation, embedded placement, calls, choices,
guards and loops. Guarded writes become uncertain exports. A possibly aliasing newer writer
blocks lookup. Call exports are substituted and rebased at the caller's logical cursor.
Recursive self summaries remain conservative barriers, with resource-report checks inherited
from `NativePlanCalls`. Loop entry barriers conservatively handle imported ports when the
body can publish new ports; zero-trip loops publish none. These are finite context checks,
not a derivation of global dynamic histories.

The generic Lean proofs establish:

- Symbolic lookup success implies the same ground patch and depth for every environment.
- Accepted factor comparison preserves every operand field and numeric address.
- A checked data quotient/remainder reconstructs its source wire and its logical index is
  below `code.k`.
- Every node of an accepted plan satisfies the operand, port and placement checks.

`export_plan` now emits `operands_checked` as the combined kernel decision and derives its
existing header/call/measurement/reservation/coverage interfaces by projection. It also emits
`normalized_source_checked` and `source_checked`, requiring the plan's normalized source AST
to equal the original exported source AST. This closes an unchecked AST substitution boundary
for these accepted files. Sources requiring binder renaming need an alpha-equivalence
certificate and currently fail that exact source-link obligation. The existing raw parser,
serializer and text/AST association trust boundaries remain explicit in the generated header.

## Evidence

- `compiler/_scratch/native-operands-build.log`: generic module and clean-axiom checks pass.
- `compiler/_scratch/native-operands-fresh.log`: 14 newly exported Examples pass the combined
  operand/resource gate, including HeaderRoundUp (`k=2`), ScopedLoopParents, guarded rotation,
  recursive preparations, calls, and the actual LoopMerge/GadgetLoop corpus programs.
- `compiler/_scratch/native-operands-source-link.log`: all 14 original/normalized source-AST
  equalities pass the kernel with no axioms. The two saved fixtures additionally check the
  generated `source_checked` theorem in the final build.
- `NativePlanOperandControls`: eight corruptions of actual native nodes retain the earlier
  coverage/reservation/measurement acceptance but fail the new gate: wrong patch, logical
  index, axis, family, operand depth, rotation patch, CCZ port order and context depth.
  Separate controls check uncertain aliases and provably disjoint writers.
- `compiler/_scratch/native-operands-native.log`: focused native lowering-plan regression passes.
- `compiler/_scratch/native-operands-controls.log`: all six native-plan control suites pass
  (4069 build jobs including cached dependencies).
- `compiler/_scratch/native-operands-final.log`: final regenerated saved certificates,
  source-linked theorems and all six control suites pass (4069 jobs; exit 0).
- The review script includes the new control module and regenerates the stronger certificates.

These are new validator counterexamples, not newly discovered incorrect OCaml lowering
outputs. No quantum lowering algorithm was changed in this checkpoint.

## Remaining boundary

The gate does not yet derive classical selector provenance, global prepared-port histories,
operand family-capacity bounds, scoped/addressed allocation coherence and freshness, or
recursive admission/local-probe adequacy. The original/normalized AST equality is deliberately
strict; extending acceptance to renamed binders requires a checked relation, not trusting the
exporter. Local code/protocol correctness and service assumptions remain the separate existing
R1 inputs. This checkpoint is not a whole-compiler correctness theorem.
