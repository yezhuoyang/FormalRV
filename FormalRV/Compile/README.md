# QParamPPM to QParamQEC

The executable compiler is in `compiler/lib/rules1.ml`; `rules2.ml` lowers its result to system
instructions. Both keep symbolic expressions, loops, and gadget calls. The code here proves
properties of the local surgery construction used by that compiler.

## Canonical product measurement

For the requested logical Pauli product `P`, collect each distinct `(family, block)` once.
Retain those blocks' stabilizers, add one physical data ancilla `a`, explicitly prepare `|+>`,
and measure the two additional checks `P X[a]` and `X[a]`. Each check uses a fresh syndrome
ancilla prepared in `|+>` and read in X. Their outcome XOR is the source measurement result.
The split measures `a` in Z and discards it. It applies no data correction.

The generated `canonical_product` code declaration specifies this construction instead of
asserting an unsupported `[[n,k,d]]` triple. In particular:

- `n` includes each distinct operand block once and the surgery data ancilla.
- For a genuine nontrivial logical product, two independent new stabilizers are added, so
  `k` decreases by one. For an identity or stabilizer product, it does not. The general formula
  subtracts the product's rank modulo the input stabilizers.
- The merged distance is unclaimed. A possibly high-weight connection check is an ideal
  measurement implementation; it does not establish a bounded-weight, fault-tolerant QLDPC
  surgery construction. Such constructions need additional ancilla/check certificates.
- Syndrome ancillas, storage bands, and the preparation of the surgery ancilla appear in the
  QEC listing. Geometry is not part of this interface.
- A mixed/Y target generally produces a non-CSS merged stabilizer code, even from CSS parents.
  The declaration lists measured observables; their signed eigenvalue constraints come from
  decoded outcomes. It must not be read as an all-positive CSS code in every outcome branch.

The descriptor's `check_prepare=|+>` and `check_read=X` specify the **two new checks**.
Parent CSS extraction uses `|+>`/X readout for X checks and `|0>`/Z readout for Z checks.
Its signed branch code uses the decoded outcomes, including their record bands in the merge
and extraction instructions.

Both `measure P` and the source `Meas` instruction use this nondestructive protocol, including
one-factor measurements. `Meas` also binds its source classical destination. The source `mz`
gadget implements reset by following a Z measurement with a conditional X; measurement alone
does not reset a qubit. A destructive transversal read must not silently replace these source
measurements, especially in a block with spectator logical qubits.

Logical representatives use the selected logical index, including bounded dispatch for a
symbolic index. Logical Y includes the sign of `i X̄ Z̄`; omitting that sign reverses the outcome
for representatives such as Steane's three-site overlap. Mixed-axis factors must commute at
every admissible parameter point. Concrete conflicting aliases are rejected; unresolved
symbolic cases carry an explicit `commuting_factors(P)` precondition and are reported as
undischarged obligations. They are not verified merely because compilation succeeds.

Classical exports retain the source register as well as its index, and select the latest
writer across local measurements and gadget calls. High-rate data headers allocate
`ceil(source logical width / k)` blocks. Symbolic lifetime analysis conservatively keeps
ancillas live when it cannot establish their last use; it must not release a range before an
indexed use inside a loop.

An outcome written only under a runtime guard cannot safely escape that guard without selecting
the old value when the guard is false. The compiler now refuses that unsupported read with a
named SSA phi/old-value diagnostic. It also refuses an outside use of a conditionally prepared
source ancilla. Uses inside the guard, ordinary conditional frames, and later unconditional
replacement writes/preparations remain supported.

Loop exports resolve increasing affine source indices only when the iteration range is proved.
Unsupported constant, descending, nested, or ambiguous loop exports block fallback to stale
older bindings. Parameter-dependent branches compile against isolated copies of entry bindings;
unsupported values or prepared ports escaping the join are refused until parameter-phi support
exists. Known empty loops add no write barrier, and a known literal branch lowers its selected
arm directly.

Encoded `|Y+>` preparation uses a CSS Clifford encoder built from the declared X stabilizers
and logical X representative. Starting with physical `|0>` qubits, it prepares the two logical
cosets with relative phase `i`, and fixes spectator logical Z values to `+1`. A physical S/H
seed followed only by syndrome projection is not a general encoded-state preparation.

## Lean results and their boundaries

| Module | What is checked |
|---|---|
| `Compile/CanonicalProduct.lean` | Actual canonical CSS builder: all merged widths, CSS commutation, the two-check readout identity, and structural acceptance for any input satisfying the stated conditions. |
| `Compile/CanonicalStabilizer.lean` | The general Pauli construction preserves check widths and commutation for every centralizing target. Examples include a non-CSS five-qubit code and a CSS input whose Y merge is non-CSS. Structural validity alone does not establish sign consistency or a nonempty codespace. |
| `Compile/MergedRank.lean` | A genuine logical target adds two independent generators and removes one encoded degree of freedom; a target in the input stabilizer span adds only one generator and preserves that count. |
| `QEC/LatticeSurgery/VerifiedMergedCode.lean` | Every accepted surgery has well-shaped commuting merged matrices; a formerly accepted anticommuting example is rejected. |
| `QEC/Semantics/CanonicalSurgery.lean` | Repeated connection/bare measurements on the same prepared surgery ancilla, followed by abstract parent-code extraction and Z split, implement exactly `Π_b ρ Π_b`. The final theorem `runRepeatedThenParentRounds_eq_source` follows the compiler's operation order, retains the last decoded pair, and preserves entangled spectators under explicit Hermitian/involution, codespace, and commutation assumptions. A negative control shows why preparing a check ancilla in `|0>` fails. |

The verifier's added CSS check exposed an invalid Steane example support. Its corrected support
is `{0,1,2}`. Earlier acceptance assertions for wrong-axis LP examples become rejection tests.

The existing T-injection branch proofs are in `Descent/EmitterGadgetSoundness.lean` and
`PauliRotation/Compiler/ToPPM/TBlock.lean`. They require the specified magic state. The QEC
factory syscall is a typed state-delivery contract; these results do not prove factory fidelity.
Symbolic `ppmrot` remains an explicit instruction and still requires a synthesis contract.

**This is not yet an end-to-end proof of the OCaml executable.** In particular, the current
Lean `QParamQEC/File.lean` reader and resource AST do not represent every emitted instruction,
preparation, record selector, or canonical code descriptor. Parsing historical QEC examples,
counting nodes, or proving a different Lean rule table cannot close that gap. The remaining
work is to align the reader and semantics with the emitted AST, certify expression/SSA and
call substitutions, and compose the local instrument theorems through those actual programs.
The general stabilizer rank theorem also needs a certified connection to the compiler's
concrete support representation; it must not be mistaken for a proof about its integer arrays.
The CSS preparation routine also still needs a proof connecting its elimination steps to the
logical coset state. The current OCaml base-code interface accepts CSS codes; the abstract
instrument theorem applies more generally, but does not implement a non-CSS frontend adapter.

## Regression checks

From the repository root, with the OCaml environment from `compiler/ocamlenv.sh`:

```sh
cd compiler
dune build
dune runtest
```

`compiler/test/surgery_semantics.ml` interprets the **actual emitted system circuit**, branches
on all outcomes, and compares its unnormalized output densities with independent Lüders
projectors on entangled inputs. It includes mixed axes, singleton measurements, a signed Steane
Y representative, multi-logical LP examples, actual T/T-dagger injection, ordinary measurement
followed by a conditional frame, encoded-Y preparation, descriptor checks, malformed-code
refusals, and incorrect-circuit mutations.
Numerical checks are regression evidence, not Lean proofs of the OCaml implementation.

`dune exec test/qec_corpus.exe -- ../FormalRV/Examples` audits every `.qppm` through R1 without
expanding physical schedules. It checks that gadget declarations survive and no destructive
loss is recorded. `--write` updates only successful derived `.qec` files outside the `Bad`
negative controls. Compilation of those controls is not evidence of algorithm correctness.
Resource capacities use simple upper bounds while active ancilla/extraction bands retain exact
distinct-block widths; unused address gaps are not allocated qubits.

Latest OCaml validation: `dune runtest --force` passes 33 Choi-channel cases, four encoded-Y
preparations, three descriptor checks, six LP2 width cases, CCZ's three-port extent, symbolic
alias contracts and concrete alias rejection, conditional-record/ancilla rejection, five
malformed codes at both public compiler entry points, four loop-escape and two branch-escape
controls, and two incorrect-circuit mutations. A full LP2 CLI smoke passes all six downstream
allocation, schedule, record, and bounds checks.
The corpus audit compiles all 24 positive examples and five algorithmic negative controls;
19 positive `.qec` artifacts were regenerated. A second audit confirms all 24 positive outputs
are byte-identical to current compilation. Source `.qppm`/`.prog`, `.sysprog` snapshots, and
hand-written `QECLanguage` examples were not regenerated in this review.

The new proof modules and the repaired DJ resource-text pin pass the targeted Lean build
(3666 jobs). The final exact-order surgery corollaries also pass their subsequent build
(2009 jobs). All new clean-proof gates use only the standard Lean axioms; no `sorry`, custom
axiom, or `native_decide` was introduced.

The broader Lean build exposes failures outside this lowering. The DJ and Grover
`ArtifactIsTheCompilation.lean` equations compare the Lean gate emitter's reused `m[0]`
inside a loop with the checked-in OCaml artifact's `m[i*6]`; their existing syntactic equations
are false. They need a justified record-renaming bridge or matching emission, not removal of
the comparison. `Arithmetic/Corpus/CorpusArithResourceSmall.lean` additionally fails to parse
a resource expression in `modmult.prog` (`if y` without `then`), also affecting
`CorpusArithModMult.lean`. DJ's `Proof.lean` refers to missing `BasisRail.foldl_setAt_false`,
and `CorpusArithResourceModExp.lean` has ambiguous terms. The broad build was stopped after
recording these failures; it is not a repository-wide pass. A stale `bound: exact` text pin in
DJ's `PPMResource.lean` was updated to the source file's existing `bound: upper` declaration and
passes its targeted build.

Targeted Lean build from the repository root:

```sh
LEAN_NUM_THREADS=2 lake build FormalRV.Compile.CanonicalProduct FormalRV.Compile.MergedRank \
  FormalRV.Compile.CanonicalStabilizer \
  FormalRV.QEC.LatticeSurgery.VerifiedMergedCode FormalRV.QEC.Semantics.CanonicalSurgery
```

## Retired code

Removed the unused `Compile/Rules1.lean` table and `QParamQEC/Lower.lean` alternative compiler,
plus their four dedicated probe scripts (`ProbeTransport`, `ProbeLowerOne`, `ProbeLowerAll`,
`ProbeGadgetBlockers`). Their only library entry points were aggregate imports. They modeled
obsolete geometry requests, erased state/axis information, and did not describe the current
OCaml compiler. Current resource models and hand-authored language examples remain separate.

For general fault-tolerant QLDPC surgery, the relevant distinction between an ideal product
measurement and a distance-preserving ancilla construction is discussed in
[Parallel Logical Measurements via Quantum Code Surgery](https://arxiv.org/abs/2503.05003) and
[Fault-Tolerant Logical Measurements via Homological Measurement](https://doi.org/10.1103/PhysRevX.15.021088).
