# Next composition boundary

Current proof-binding target: `contracted.sysprog` from `contracted_compile.py`.
The optional production relative printer preserves local expressions before appending
the helper bases. It does not use the saved proof file to compile a body. The resulting
helper matches all 2,506 lines of the saved declaration modulo whitespace, and the
canonical Lean scoped reader in `PreparationInput.lean` passed exact gadget, interface
and machine equality. `PreparationBoundary.lean` transports the complete public
certificate, upper bound, universal scheduling lower bound and non-vacuity witness.
Its dependency refresh and independent audit **pass with 76 clean checks** in
`.proof-ge2021`, following a shared-artifact replacement collision. The private
`PREPARATION_PROOF_AUDIT.json` took 91.6 seconds; the shared
`PREPARATION_PROOF_SNAPSHOT.json` passes its source/hash publication gate.
The build roots are `preparation_proofs.json`
with `preparation_inputs.json`; the previous helper audit supplies unchanged leaf caches.
The private dependency closure was copied with `scripts/system_resource_workspace.py`;
its `.lake/packages` junction points at the pinned packages, while project artifacts
are separate copies. The same ordinary build and independent audit scripts run there.
`publish_preparation_audit.py` checks all private audit hashes and their corresponding
shared Lean/program sources before publishing `PREPARATION_PROOF_SNAPSHOT.json`.
The subsequent unchanged build rebuilt zero modules in approximately seven seconds.
Continue builds inside the private workspace and use its current
`PREPARATION_PROOF_AUDIT.json` as the reuse audit. Do not copy older shared artifacts
over its refreshed proof closure or restart the expensive fixed extraction checks.

`PublicGadgetStack.lean` is a checked generic wrapper for extending a public certificate's
active call stack while preserving its execution, memory and service data.
`PreparationCaller.lean` covers arbitrary fresh enclosing caller stacks, including
`cPrepMasked`, without opening the helper. `PreparationArguments.lean` also passes:
symbolic base and time expressions in arbitrary caller-local bindings reuse the same
certificate through `PublicGadgetArguments`. Its upper bound, operation equality and
all-service theorem retain the saved proof. Global-environment transport remains
separate and must not be silently assumed. Overall GE2021 is approximately 60% complete
(planning estimate); the complete masked caller and whole paper theorem remain open.

The earlier `outlined.sysprog` full VM run passed in 786 seconds including controls:
4,452,382 operations, 733 dynamic calls (three preparations), 4,604 physical/reserved
qubits, 268,467,960 ns completion and 268,775,085 ns horizon. The proof-aligned
`contracted.sysprog` also passes a fresh full VM execution with the same results;
`CONTRACTED_VM_AUDIT.json` records 668 seconds including eight successful small controls.
`OUTLINE_BOUNDARY_CONTROLS.json` rejects four broken preparation boundaries.

Earlier candidate: `outlined.sysprog`, emitted by the production compiler's explicit
`--outline-preparations` option. `outline_preparations.py` reproduces it from the
unchanged QEC input and copies the authored preparation claim from `relocated.sysprog`.
All three preparations are now calls to one generated returning helper. The inline
file stays unchanged. Output size: 25,657,082 -> 3,766,453 bytes. The helper body has
2,500 source nodes and retains both preparation and maintenance loops.

`compiler/lib/preparation_outline.ml` matches complete regions symbolically after
release placement and scheduling. All operation fields and nested control structure
are compared; no witness drives a match. `Ancilla_prepare.allocation` recognizes the
complete batched-request constructor for the sole domain-dependent comparison:
translation across an inclusive endpoint's natural subtraction. The five new Lean
declarations in `PreparationAllocationTranslation.lean` passed with standard axioms;
they justify this allocation law, not the entire OCaml pass. Mutation controls reject
changed endpoints, allocation metadata, counts, clocks, record bands and loop periods.

The generated helper's source binding is now closed by the current `contracted.sysprog`
and `PreparationInput.lean`. They reuse `RelocatedCall.lean`, without replaying its
166,867 primitive instructions. The earlier prefix-spelling file remains historical
VM evidence; its finite coordinate comparison is not the source proof. The same six
surgery-protocol obligations remain. Check the current `CONTRACTED_VM_AUDIT.json`
and `PREPARATION_PROOF_SNAPSHOT.json` for their distinct execution/proof scopes.

Use the entire `cPrepMasked` body here as the next admission/proof target. Do not
construct another unrelated two-preparation control. The complete returning Y+
preparation contract already exists in `GE2021PreparationShared/RelocatedCall.lean`.

The active bit body comprises three Y+ preparations and six product-measurement
protocols, followed by the authored frame updates. The same pattern occurs in
`cxCascade` in the paper QEC input: control/target address expressions and the
enclosing mask differ. The useful reusable boundary is therefore the complete
controlled-X implementation with parameterized control, target and private-frame
bases. Prove those local protocols once, then transport addresses and compose the
mask/outer loop. Keep the loops and saved preparation/extraction contracts intact.

Two concrete compiler issues were found while reaching this body:

1. Distinct-parent widths before/after adding `rv_database` were equal but rejected.
   `Index_equivalence.equal` now admits this conservative arithmetic equivalence.
   `RelocatedParentCount.lean` supplies the corresponding general arithmetic laws.
2. The original call span omitted a delayed zero-duration release. Its last release
   occurred at 268,467,960 ns outside the declared 268,300,030 ns interval. The
   original independent diagnostic and source hash are retained in
   `SPAN_REGRESSION.json`. Nonrecursive gadget spans now include the generated
   release horizon. The calculation visits only release boundaries and uses shared
   expression memoization; it took 0.343 CPU seconds for the paper body.

The release-span repair leaves the existing recursive closed-form span branch
unchanged. Reconciliation of recursive return horizons remains an explicit review
obligation before certifying the paper's recursive arithmetic families.
`OperationListFold.completion_append` is the existing Lean maximum-composition rule;
do not create a second resource-completion semantics for this repair.

The current full-gadget specs are deliberately loose admission candidates. The
program's zero runtime lower candidate is not the intended final lower theorem.
Its meaningful lower bound must be composed from mandatory service work and the
source dependency structure. The two extraction interfaces are now emitted and
all 729 dynamic helper calls pass them in the independent VM. Only the full
`cPrepMasked` public interface and its complete Lean certificate remain at this
component boundary. In particular, do not confuse the saved extraction certificate
with a certificate for the six surgery protocols or the complete masked caller.

`HelperInput.lean` checks reuse of the exact saved helper definitions from the real
compiled file. `PublicGadgetReuse.lean` consolidates context transport of complete
public certificates; `HelperBoundary.lean` applies it to the ancilla helper under
the new named specifications. The helper manifests and audit must pass before
these new bindings are reported as freshly checked. The final
`HELPER_PROOF_AUDIT.json` passed with 80 clean-declaration checks over 40 declarations,
including the arbitrary-local-argument application. This avoids copying a local
execution proof when only its enclosing caller's library/specification table changes.

`SymbolicHelperBoundary.lean` removes the literal-argument restriction from that
boundary: arbitrary caller-local address and time expressions reuse the same
complete certificate through `PublicGadgetArguments.lean`. Its explicit obligations
are expression scope, call-stack freshness and separation of the borrowed 729-qubit
block from the helper's private ancillas. It still does not assemble the complete
masked caller or prove its three inline preparation source matches parametrically.

`INTERFACE_CONTROLS.json` supplies small independent checks using the actual emitted
helpers, explicit caller allocation/release, three false-interface refusals, and
a positive decoder-latency sensitivity check. The full caller VM report still
records 4,604 qubits and a 268,775,085 ns reservation horizon.
Repeated-call controls also distinguish 2,184-bit atomic decode admission from
2,912-bit refusal under the same 192 bits/us capacity and 12,000 ns latency.
The latter succeeds with a parametric 15,167 ns input-transfer reservation.

The scoped helper reader excludes the enclosing caller's large arithmetic
expressions. Its proof scope is only the selected library/context, and the full
compiler/VM source audit must remain a prerequisite. Do not promote a scoped
source-import result into a whole-caller source or resource theorem.

The default compiler path still expands each `PrepState PSYPlus`; the checked opt-in
`--outline-preparations` path now replaces exact symbolic matches with the returning
helper. Its public contract accounts for allocation ownership, ready outputs, record
ranges, routing, decoding and internal maintenance. Use the current contracted file
for the next composition step, rather than returning to inline preparation proofs.

`PREPARATION_BINDING.json` now checks all three real preparation regions against
`prepareYReturn`, comparing every execution field in original source order. At the
active witness the `(ancilla base, syndrome base, entry ns)` triples are:
`(0, 2696922, 0)`, `(177743, 2795204, 70201300)` and
`(375142, 2932798, 159590065)`. Each region has 2,500 source nodes, expands to
166,867 instructions, and lasts 11,396,320 ns. Those correspond exactly to the
three parameters of `GE2021PreparationShared/RelocatedCall.lean`'s existing contract.
That earlier comparison is finite-witness evidence only. The current emitted helper
has an exact scoped source binding and a universally parameterized contract, as
recorded above; no universal correctness theorem for the OCaml outlining pass is claimed.

`EMPTY_CONTROLS.json` checks zero trips and one/two inactive bits using the same
compiled parametric body. Zero trips reserve zero time. Inactive bits execute no
instructions, but the compiler's uniform gadget bound currently retains positive
call reservations. This is scheduling slack, not an executed-gate cost. Preserve
that distinction when tightening contracts.

`COMPILATION_AUDIT.json`, when present, reports the complete one-active-bit VM
result separately from Lean certification. A `BLOCKED` report identifies the next
actual resource failure; it must not be described as a completed gadget proof.

The latest complete VM execution was rerun with provenance capture, taking 883
seconds with unchanged resource results. Cache reuse now requires matching source
and VM-code hashes; legacy raw JSON is refused. The matching envelope is
`compiler/_scratch/resource-review/masked-interface-vm-verified.json`.

The cold dependency refresh is expensive: the lifetime phase first hit the old
1,800-second timeout, then passed in 1,577 seconds with a larger allowed limit.
The unchanged protocol theorem passed in 445 seconds after resolving its fixed
timing/environment before segmented checking (previous run: 564 seconds).
Preserve the successfully audited artifacts; do not repeat these local executions
when only caller arguments, entry expressions or loops change.
