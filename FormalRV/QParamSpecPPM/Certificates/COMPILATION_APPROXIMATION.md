# Certificates for approximate compilation

The compiler from QParam to QParamPPM replaces gates by Pauli-product measurements and rotations. Some
rotations have no exact implementation, so the compiled program is only close to the source program. This page
describes the Lean proofs that bound the distance. A bound for a program is derived from bounds for single
gates and rotations. From it and the proved source specification follows the specification of the compiled
program, with an explicit error. The compiler of this page is the Lean function `Circ.toQParamPPMAST`.

## The approximation relation

Let $`C`$ be the channel of the compiled program and $`S`$ the channel of the source. `ApproxLowersUpToJunkOn`
([Approximation.lean](../Semantics/Approximation.lean)) says that for every input $`\rho`$ whose resource wires
$`W`$ are clean

```math
\lVert C(\rho) - J(S(\rho)) \rVert \le \varepsilon \, \lVert \rho \rVert .
```

The norm is the operator norm of matrices. The map $`J`$ describes what the gadget leaves on its own ancillas
and records. The factor $`\lVert\rho\rVert`$ is needed because specifications also use states that are not
normalized. With $`\varepsilon = 0`$ the relation is the exact one (`approxLowersUpToJunkOn_zero_iff`), so exact
gadget proofs can be used without change.

Two steps compose (`approxLowersUpToJunkOn_useq`). If the first compiled step enlarges the norm by at most
$`K_1`$, and the second ideal step with its $`J`$ has Lipschitz constant $`L_2`$, the error is

```math
L_2\,\varepsilon_1 + \varepsilon_2\,K_1 .
```

The rule also requires that the wires of the second step are still clean and that $`J_1`$ commutes with the
second source step. A loop repeats the rule (`approxLowersUpToJunkOn_foldl`). The errors simply add when
$`K = L = 1`$ (`approxLowersUpToJunkOn_foldl_additive`). This has to be proved for each channel, because a
channel with measurement or reset can enlarge the operator norm.

## Rotations that wait

The compiler does not emit a gate at once. It collects gates as a list of rotations, the pending run, merges
them, and emits the list at the next measurement, call, loop or branch. The proofs follow this. Consider a
program part that starts with the pending run $`p`$ and ends with $`p'`$. The invariant is

```math
\lVert \mathrm{ideal}_{p'}(C(\rho)) - J(S(\mathrm{ideal}_{p}(\rho))) \rVert
  \le \varepsilon \, \lVert \rho \rVert ,
```

where $`\mathrm{ideal}_p`$ is the exact effect of the waiting rotations. An error is counted once, when a
rotation is emitted.

| Module | Content |
|---|---|
| [RunDictionary](RunDictionary.lean) | Each source gate equals a list of rotations |
| [FlushCertificate](FlushCertificate.lean) | The error of an emitted run, from one implementation per rotation |
| [PendingApproximation](PendingApproximation.lean) | The invariant above and its sequence rule |
| [PendingCertificate](PendingCertificate.lean) | The certificate: a tree with one constructor per case of the compiler |
| [PendingCompiler](PendingCompiler.lean) | The link to the source interpreter and to the allocator |
| [PendingExact](PendingExact.lean), [ExactRunComposition](ExactRunComposition.lean), [ExactLoop](ExactLoop.lean) | Composition with zero error, where no bound on $`K`$ or $`L`$ is needed |
| [ExactChannelBounds](ExactChannelBounds.lean) | Bounds on $`K`$ and $`L`$ computed from the program |
| [StructuralApproximation](StructuralApproximation.lean), [StructuralCertificate](StructuralCertificate.lean) | The same composition for two programs of equal structure |

`PendingDerivation` ([QParamPPM](../../QParamPPM/PendingDerivation.lean)) records each step of the compiler
and holds exactly for its successful runs (`toQParamPPMAST_iff_derivation`). A certificate always follows such
a run (`Certificate.graph`) and implies the invariant (`Certificate.sound`). No constructor accepts an error
bound for a composed part as an assumption. A call contains the certificate of the body that it calls.

`PendingCertifiedSpec.compiler_correct` ([PendingCertifiedSpec.lean](PendingCertifiedSpec.lean)) gives the
bound for the whole program. It needs two more facts: the source model is what the source interpreter returns,
and the target model is what the allocator returns after calls are inlined. Each fact compares a program with
its own meaning, not the source with the target.

## From the source specification to the target specification

A `.qppm` row states an error after `ensures`. `spec_of_certificates` takes the proved source row and a
certificate, and proves the target row: the output is within the stated error of a state that satisfies the
source postcondition. The error expression is evaluated with explicit parameter and array values and has to be
a nonnegative real number.

`CheckedCompilation.Verified` ([CheckedCompilation.lean](../CompilationClauses/CheckedCompilation.lean))
collects what has to be proved. The list is fixed in `CompilationChecks.all`. An artifact cannot shorten it, and
a `verify` line in a specification block is refused.

| Obligation | Meaning |
|---|---|
| `sourceSpec` | The source row is proved |
| `parameterBindings` | Parameters and arrays have the same values in the specification and in the execution |
| `executionPins` | The compiler returns this target, and both programs have the stated models |
| `localCompilation` | There is a certificate for the pair |
| `cleanResources` | The ancillas are clean at the start |
| `localFrame` | $`J`$ changes nothing on the data wires, so a missing Pauli correction cannot be hidden in it |
| `errorBudget` | The certified error is at most the stated error |
| `preservedClauses` | Source and target rows have the same clauses |

`Verified.sound` derives the target row from the eight proofs. `OutcomeTransfer.semantic_spec_of_verified` also
transfers the `outcomes` clause.

## Rules for single gates

`GateDictionary.certified_run` ([GateDictionary.lean](../GateDictionary/GateDictionary.lean)) covers the gates
that become rotations: `skip`, `X`, `H`, `Rz`, `CX`, `CCX` and controlled `Rz`. Its only conditions are that the
wires exist and are different. The proofs of the emitted instructions are in [Capsules](../Capsules/):

| Emitted instruction | Module |
|---|---|
| Measurement | `MeasurementCapsule` |
| Pauli frame, any product, both signs | `GenericFrameCapsule` |
| Rotation by $`\pm\pi/4`$ | `GenericQuarterCapsule` (`quarter`, `quarter_allocated`) |
| Rotation by $`\pm\pi/8`$ with a magic state | `GenericTCapsule` (`positive`, `negative`, `t_allocated`) |
| Whole `H` and `CX` gates | `HCompilerCertificate`, `CXCompilerCertificate` |

The closure theorems (`QuarterFrameClosure`, `ConditionalFrameClosure`, `TFrameClosure`) prove for these gadgets
what the obligation `localFrame` asks.

## Examples

`MzCheckedCompilation.verified` ([Primer](../../Examples/Primer/MzCheckedCompilation.lean)) proves all eight
obligations for the gadget `mz`, which measures a qubit and resets it, with zero error and for every register
width. `checkedTarget_transport` relates this exact row to the row printed in the `.qppm` file.

[RzDropApproximation.lean](../../Examples/Primer/RzDropApproximation.lean) is an example with an error. The
gadget `rzLadder` repeats a rotation by $`-\pi/2^j`$ `n` times, and the implementation leaves the rotations out.
`dropRz_exponent_loop_bound_at` proves the error $`n \cdot 2\pi/2^j`$ for every register width, and
`dropRz_three_exponent_not_exact` shows that the error is not zero for $`j = 3`$.

## How it is checked

```sh
lake build FormalRV.QParamSpecPPM.Certificates.PendingCertifiedSpec
lake build FormalRV.Examples.Primer.MzCheckedCompilation FormalRV.Examples.Primer.RzDropApproximation
lake env lean --run scripts/lean_checks/CheckQppmCompilationChecks.lean
```

`#verify_clean` in the Lean files checks that the main theorems use no `sorry` and no additional axiom. The
third command checks the example `.qppm` files: their rows are read, and none has a `verify` line. A
`.qppm` file is not a Lean import, so a module that reads one has to be checked again after the file changes.

## Limits

- The theorems are about a program with a certificate. They do not say that every successful compilation has
  one.
- A synthesized rotation needs its own proof of its error and its resources. A policy
  ([Synthesis.lean](../../QParamPPM/Synthesis.lean)) only supplies its instructions.
- The bound is in the operator norm and includes the ancillas. The rows of the `.qppm` files state a bound in
  the trace norm after the ancillas are traced out ([TraceNormSurface.lean](../Surface/TraceNormSurface.lean)).
  Those rows are proved by the pass chain in [Descent/Passes](../../Descent/Passes/README.md).
- An error expression with a function call is refused (`ErrorInputs.function_rejected`).
- `Verified` speaks about the source, the target and the list of data wires that it is given. Separate theorems
  have to show that they are those of the file and that the list is complete.
- Successful allocation does not prove that the records of all loops and calls are disjoint.
- Resource counts are not part of these theorems.
