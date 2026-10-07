# Complete GE2021 masked preparation: compiler and admission target

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`cPrepMasked.qec` contains the **entire unchanged body** of `cPrepMasked` from
`FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec`, using Surface [[729,1,27]].
The harness specializes only the enclosing family extents. It checks exact equality
of the body, scalar formals and declared totals after printing and reparsing.
The witness has one active bit, two data blocks, and three logical ancilla blocks.
Both the outer loop and the bit-controlled loop remain in the source and output.

The fixed machine is copied from the distance-27 GE2021 machine input. In particular,
the audit uses 12 decoders, 12,000 ns decoder latency, 192 bits/us classical bandwidth,
12 qubits/us routing bandwidth, and 20 qubits/us ancilla preparation bandwidth.
The body includes three encoded Y+ preparations, six product measurements and their
extractions/decodes, frame updates, maintenance and explicit physical releases.

## Status and proof scope

`contracted.sysprog` is the current proof-binding candidate. The production compiler
prints the outlined helper's local indices before appending its formal bases, so
the complete parsed helper is **exactly** the saved `prepareYReturn` definition.
`PreparationInput.lean` passes its scoped source/interface/machine comparison;
`PreparationBoundary.lean` reuses the saved full contract through `PublicGadgetReuse`.
The complete dependency refresh and independent proof audit **pass with 76 clean
checks** in `.proof-ge2021`. `PREPARATION_PROOF_SNAPSHOT.json` links that audit to
the matching shared Lean/program sources. The independent audit took 91.6 seconds.
The private workspace prevents concurrent replacement of imported project artifacts;
it reuses the audited expensive extraction proofs and keeps the ordinary freshness
and independent-import gates.
An unchanged follow-up build using the new audit rebuilt zero modules and completed
in approximately seven seconds. This measures saved-proof reuse, not rebuilding
after a machine or implementation change.

`PreparationCaller.lean` applies the contract under arbitrary fresh enclosing call
stacks, including `cPrepMasked`. `PreparationArguments.lean` accepts symbolic quantum
and syndrome bases and entry times in arbitrary caller-local bindings, including loop
binders. These applications preserve one opaque memory action and one service envelope
per call. They do not execute the helper or sort its events again. Global-environment
extension and admission of the enclosing caller remain separate obligations.
This is a complete preparation-component boundary, not a complete masked-caller or
GE2021 resource theorem.

`contracted_compile.py` reproduces the 3,775,757-byte candidate. It has three calls,
one returning implementation, unchanged source loops and unchanged schedules.
`contracted_vm_audit.py` compares all instruction fields for eight controls before
executing the complete one-active-bit caller. Its compact report records service
lower bounds and dynamic call counts without copying every interface identity.
`CONTRACTED_CONTROLS.json` passes for both Steane and Surface3 at four machine settings.
The compiler also passes eight relative-printer controls, including zero-size bands,
workspace/record fields and refusal to move a base through natural subtraction.

`CONTRACTED_VM_AUDIT.json` passes for the current proof-aligned file:
4,452,382 instructions, 733 calls, 4,604 physical/reserved qubits, 268,467,960 ns
final completion and a 268,775,085 ns reservation horizon. The fresh audit took
668 seconds including the small controls. Its 257,434,500 ns routing-work floor
is independent VM evidence, not a whole-caller Lean lower theorem.

`outlined.sysprog` is a separate compiler-produced candidate using
`--outline-preparations`. It retains the same QEC input and machine, and replaces
the three complete inline preparations by calls to one generated `prepareYReturn`.
Its authored contract is visible in `outlined.sysspec` and the output itself.
`OUTLINE_COMPILATION.json` records three symbolic matches and a size reduction from
25,657,082 to 3,766,453 bytes (85.3%). The existing inline artifact remains available.

The returning boundary declares:

| Preparation obligation/effect | Authored value |
| --- | --- |
| Borrowed qubits or input records | None |
| Private SSA address range | `ancilla[prep_abase:prep_abase+20384]` |
| Maximum simultaneous private qubits | 1,358 total |
| Ready qubits returned to the caller | First 729 qubits of that range |
| Produced and decoded syndrome records | `syndrome[prep_sbase:prep_sbase+19655]` |
| Pending records and incoming routes | None; routing is local |
| Runtime lower / upper bounds | 9,743,500 ns / 11,396,320 ns |
| Gate / decoder / factory reservations | 96 / 12 / 0 total |
| Classical / routing / ancilla bandwidth | 192 bits/us / 12 qubits/us / 20 qubits/us |

The caller's eventual releases remain outside the preparation call. Its temporary
extraction ancillas are released inside the shared extraction helper. The large
SSA address range is not a simultaneous physical-qubit reservation.

The compiler builds this template from the selected code and machine, after its
extraction schedule is known. It outlines only complete symbolic matches, compares
all instruction fields and loop structure, and does not use witness values or
unroll loops. Allocation matching uses the nonempty-batch rebasing law in
`PreparationAllocationTranslation.lean`; this law is false for an arbitrary
zero-sized request, which the Lean counterexample documents. Missing templates
are refused, and callers still require independent resource admission.

The earlier prefix-spelling candidate's `OUTLINE_AUDIT.json` passes: 4,452,382
primitive instructions, 733 dynamic calls, 4,604 physical/reserved qubits,
268,467,960 ns final completion and 268,775,085 ns declared horizon. Its three
preparation interfaces and 729 extraction interfaces pass; only the enclosing
`cPrepMasked` interface is absent. `OUTLINE_BOUNDARY_CONTROLS.json` also rejects
wrong returned identities, insufficient private reservation, missing routing and
missing decoding. This evidence is bound to the earlier candidate's exact hash.

`outline_audit.py --full` audits this earlier prefix-spelling candidate. It compares both implementations for
two codes and four machine settings, checks the generated helper at all three real
GE2021 coordinates, and executes the complete one-active-bit caller. A PASS audit
does **not** establish a Lean certificate for the generated helper or whole caller.
The current compiler now emits the proof-aligned spelling in `contracted.sysprog`;
running `outline_preparations.py` again would replace the earlier spelling and require
fresh evidence. Six surgery protocols, caller-global environment transport and
whole-caller composition remain open. Overall GE2021 progress is approximately 60%,
a planning estimate rather than a mechanically measured fraction of a theorem.

`COMPILATION_AUDIT.json` **passes** for the complete one-active-bit witness:

| Observation | Value |
| --- | ---: |
| Primitive instructions | 4,452,382 |
| Dynamic calls, including the enclosing caller | 730 |
| Peak physical/reserved qubits | 4,604 |
| Final primitive completion | 268,467,960 ns |
| Declared call horizon | 268,775,085 ns |
| VM routing-work lower-bound evidence | 257,434,500 ns |

The call horizon is within 4.5% of that scheduling-independent VM lower-bound
evidence. This is not yet a Lean lower-bound theorem for this whole gadget.
The VM checks the actual machine capacities, ownership, readiness, releases,
record production/decoding, historical SSA and existing numerical contracts.
Both extraction helpers now carry the exact public interfaces used by the saved
distance-27 proofs. All 729 dynamic extraction calls pass their interface checks.
Only the enclosing `cPrepMasked` interface is still missing.

The audit reproduced the unchanged source body and the production output,
rejected a malformed source band without overwriting an existing output, and
independently imported six Lean arithmetic declarations with 12 clean checks.
The report freezes all compiler, proof and VM input hashes. The expanded VM run
is separate from the localized Lean proof strategy.

Production compilation now passes a previously blocking symbolic band-size check.
Nonrecursive call spans also include conservatively delayed release boundaries;
the VM found that the original final release fell outside its declared call span.
The output has approximately 20,000 source lines and retains shared extraction calls. Its resource
contracts are **admission candidates**, not established Lean upper bounds. The
compiler currently reports that it retained the input schedule because of symbolic
extents. No optimality claim is made.

The complete gadget's resource certificate, public interface assembly, and its
composition into the whole GE2021 program remain open. The existing complete
returning-preparation contract in `../GE2021PreparationShared/RelocatedCall.lean`
is the reusable prerequisite; it is not itself a proof of this whole gadget.
`HELPER_BINDINGS.json` confirms that both parsed extraction helpers and their
interfaces and machine are exactly identical to the saved preparation source. Their implementations
do not require a new proof simply because they appear in this caller.

<details>
<summary>Detailed derivations and recorded checks</summary>

## Public extraction boundaries

Each extraction call borrows all 729 physical qubits of its parent block for the
whole call interval. It allocates 728 distinct private SSA identities, releases
all of them before returning, and requires at most 629 simultaneous private slots.
It writes and returns exactly 728 pending syndrome records; the caller must decode
them. It requires no incoming records or routes and establishes its own routes.
`surfaceRound` borrows data qubits; `surfaceRoundLogicalAncilla` borrows ancilla qubits.
The actual helper span is 353,800 ns, within its authored 2,132,000 ns budget.

`INTERFACE_CONTROLS.json` audits the actual emitted helper bodies independently:
the data control uses 1,358 peak qubits and finishes at 365,800 ns including decode.
The ancilla control explicitly prepares and releases its borrowed block and finishes
at 657,400 ns with the same peak. Reducing the private reservation, omitting a borrowed
qubit, or omitting a pending output is rejected. Increasing decoder latency by
1,000 ns increases the data control's completion time by exactly 1,000 ns.
The controls also reject unavailable decoders, gates and each of the three bandwidths.
Three repeated extraction calls produce 2,184 bits, which fit one 12,000 ns atomic
decoder interval. Four calls produce 2,912 bits and are rejected in that same interval.
The parametric streamed request succeeds with 15,167 ns for input transfer plus
12,000 ns decoder latency, finishing at 1,442,367 ns and the same 1,358-qubit peak.

`GadgetSourceReuse.lean` provides a general source-import gate. It compares all fields
of each saved gadget with the parsed caller file, then reuses the existing definition.
It imports neither a proof of the enclosing caller nor an expanded execution.
Its kernel-checked controls reject 19 changed definitions, empty libraries, missing
names and shadowed definitions. `HelperInput.lean` uses this gate on this actual file;
the helper proof manifests track its build separately from the whole-gadget VM audit.
`GadgetContextReuse.lean` reads only selected top-level library definitions, retains
their text verbatim, and parses them once with the canonical reader. It validates
the public declarations and machine units in that same context. It explicitly
does not validate excluded caller code; `COMPILATION_AUDIT.json` covers the complete
source separately. Ten parser controls cover exact selected syntax, name ambiguity,
missing definitions, wrong units, unbound parameters and orphan interfaces.

The canonical resource readers now accept an already parsed file, with Lean
equalities connecting those entry points to their existing readers. Resource-line
collection is linear rather than repeatedly copying a growing list. The actual
scoped helper import and its four source/context equalities built in 134 seconds
on the shared host. Full certificate-context reuse is tracked by `helper_proofs.json`
and `helper_audit.py`; a successful scoped import alone is not that certificate.

`PublicGadgetArguments.lean` transports a complete public certificate between call
expressions with the same evaluated formal bindings and entry time. This preserves
the span, memory summary, record effects, routing and every service reservation.
`SymbolicHelperBoundary.lean` applies it to the actual extraction helper under
arbitrary caller locals, symbolic address expressions and source time expressions.
The caller supplies scope, freshness and borrowed/private separation; it does not
repeat the helper's execution checks. Both modules are included in the helper audit.
`HELPER_PROOF_AUDIT.json` now records PASS: 40 declarations were checked during
their builds and again by independent import, for 80 clean-declaration checks.
The audit verifies current proof/source hashes and the separate full VM evidence;
it explicitly does not certify the complete masked caller or full GE2021.

The refreshed protocol proof resolves the fixed timing and scalar environment once
before its segmented checker clears reduction caches. Its statement is unchanged;
the measured rebuild fell from 564 to 445 seconds on this shared host. The fixed
leaf's lifetime proof still required 1,577 seconds on the successful retry. These
are cold leaf-build costs, not per-call costs, and remain a performance limitation.

`PREPARATION_BINDING.json` compares all execution fields of the three actual
preparation regions with the existing `prepareYReturn` implementation. Each matches
166,867 instructions and an 11,396,320 ns duration after address/time relocation.
The regions start at 0, 70,201,300 and 159,590,065 ns. This is an independent
one-active-bit comparison, not the still-needed parametric Lean source-binding proof.
It identifies the existing certificate to reuse instead of proving three new encoders.
The helper audit also freezes this comparison's inputs, while explicitly retaining
its finite-witness scope separately from the universal extraction-helper theorem.

## Fixed compiler failure

The extraction request counted distinct data parents after adding `rv_database`
to their addresses. The source's workspace width counted them before translation.
These quantities are equal for every natural address, including aliased parents,
but the previous syntactic comparison rejected the complete source.

[index_equivalence.ml](../../../compiler/lib/expr/index_equivalence.ml) performs conservative arithmetic equality for
admission. It cancels common additive terms under truncated subtraction and compares
commutative sums. It never samples the witness or assumes different symbolic addresses
are distinct. Shared expression nodes and repeated sum coefficients stay compressed.
The printer and the source instructions are unchanged by this comparison.

[RelocatedParentCount.lean](../../Compile/Lowering/Resources/RelocatedParentCount.lean) proves six general arithmetic declarations,
including the exact source/compiler count shapes and the 19,656-entry per-parent width.
All six passed the kernel/clean-declaration checks. These laws justify the relevant
arithmetic rewrite; they are not a universal proof of the OCaml comparison implementation.
With only their required imports, the six declarations rebuild in about 14 seconds.

`compiler/test/index_equivalence.ml` checks the actual GE2021 expression, off-by-one
and invalid-cancellation refusals, 10,000 generated pairs at finite valuations, and a
30-level shared doubling expression. Nonzero/empty release-horizon controls also pass.
Existing extraction, allocation-extent, nested-loop/SSA, surgery-completion and
198 ancilla preparation parameter/machine controls pass.

`SPAN_REGRESSION.json` preserves the original independent failure. The repaired
release-horizon calculation processes only return boundaries, using shared expression
memoization; it takes 0.343 CPU seconds on this body. The saved recursive span branch
is unchanged and still needs separate reconciliation before certifying recursive families.

`EMPTY_CONTROLS.json` records zero-trip and inactive-bit executions of the same body.
They execute no instructions and retain only their resident data. Inactive bits can
still reserve a positive opaque call horizon under the conservative uniform loop bound;
this is remaining scheduling slack, distinct from primitive execution time.

## Reproduction

Build `test/ge2021_component.exe`, `test/index_equivalence.exe`,
`test/extraction_targets.exe`, and `bin/qec_sys.exe` in the compiler's
`_build_guard_schedule` build directory. Generate this source with:

```text
ge2021_component cPrepMasked <GE2021/program.qec> <GE2021Surface27/input.machine> <this-directory>
qec_sys cPrepMasked.qec --machine cPrepMasked.machine --system-spec cPrepMasked.sysspec -o cPrepMasked.sysprog
```

`audit.py` reproduces both source and output, independently imports the arithmetic
proofs, checks the complete witness in `ftq_vm`, and freezes the audited input hashes.
Its report distinguishes a VM-admitted schedule from a complete Lean certificate.
`--save-vm-report PATH` records a fresh execution together with the VM implementation
hashes. `--vm-report PATH` reuses that envelope only when both the source and the
complete VM input-file set match. Old raw-result JSON without provenance is refused.
`test_vm_evidence.py` checks changed sources, changed/added/removed VM inputs,
failed executions and legacy-cache refusal.

Whole-GE2021 completion is a planning estimate of approximately **59%**
(45–65% uncertainty), not a percentage of a formally enumerated proof.

</details>
