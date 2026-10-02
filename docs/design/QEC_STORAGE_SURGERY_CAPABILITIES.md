# Cold storage and heterogeneous surgery in executable QEC

Reviewed 2026-09-20 against the current repository source. This is a language and
implementation capability audit, with executable regression controls. It is not
a new formal proof, a fault-tolerance result, or a full-paper resource result.

## Decision

**The current executable `.qec` language cannot express and lower the complete
paper-faithful cold-storage and heterogeneous-surgery protocols.** This is more
than a missing paper input: some required information has no executable source
representation, and some representable information is explicitly refused by
the backend. The existing typed families, logical addresses, code declarations,
loops, calls, records, and conditional frames provide a useful foundation for
targeted extensions. The missing capabilities do **not** establish that each
needs a new statement or a general protocol-description language. See the
PPM-first design below: some can be compiled from existing operations.

This conclusion concerns `qec_sys` -> `Qec_text_input` -> `Rules2` -> `.sysprog`.
The authoritative ASTs are
[`compiler/lib/qec_ast.ml`](../../compiler/lib/qec_ast.ml) and its Lean mirror
[`FormalRV/QParamQEC/Syntax.lean`](../../FormalRV/QParamQEC/Syntax.lean).
Older QEC resource readers and standalone Lean circuit constructors have
different capabilities; their acceptance is not acceptance by this pipeline.

The subsequent fixed-layout implementation now carries multiple code families
from PPM through QEC and SysProg. See [implemented scope](MULTICODE_LAYOUT.md)
and the [runnable example](../../compiler/examples/multicode/README.md).
The remaining paper-specific protocol gaps below are unchanged.

## What works, and where it stops

| Requirement | Source representation | Executable lowering |
|---|---|---|
| Explicit stabilizers and logical representatives for a finite block | Present, including signed and mixed-Pauli rows | Present per mapped family; actual LP24/BB18 extraction has separate resource evidence |
| Multiple code declarations and code-typed families | Present and preserved by the text reader | Supported for fixed global mappings generated from PPM |
| Several independently addressed data families | Present in the AST and text signatures | Supported with disjoint physical data bases, including identical code types |
| A logical Pauli product with several logicals inside one packed block | Present | Supported by canonical surgery; distinct-parent accounting does **not** forbid this case |
| Repeated ordinary storage extraction | Present, with an explicit round count | Supported; the operation extracts the declared block's checks |
| Inner-code and outer/yoke check phases on shared data | No check-set selector or overlapping encoded views | No direct implementation of independent maintenance phases |
| Heterogeneous memory–processor parity measurement | Existing factor addresses plus canonical `base=operand_codes` | Generic ideal parity supported; paper graph/bridge lowering remains missing |
| A selected graph/matrix surgery gadget and its connection checks | No custom protocol descriptor | Fixed canonical construction only |
| Surgery cycle count independent of code distance | An `extract rounds=` field exists | Homogeneous uses its declared distance; mapped canonical surgery uses the maximum operand distance, without a fault-tolerance claim |
| A split that produces new blocks or changes the encoded layout | `split` only names the active merge and returns its exact original operands | Only closes the canonical seam; no code deformation or streaming split |
| Recorded outcomes and conditional Pauli correction | Present | Present for supported protocols |
| Move an already encoded logical state and reset the source | Existing PPM measurements and conditional frames | Implemented as a composition; discards the old destination and preserves packed spectators in the ideal channel |
| Make and erase a Z-correlated logical branch on an already encoded destination | Existing PPM measurements and conditional frames | Implemented as compositions; fixed storage remains allocated, with no geometric split or yoke schedule |
| Arbitrary physical/encoded state preparation and detachment | Source exposes physical `|+>` and encoded `|Y+>`, plus magic requests | Internal circuits have more primitives, but no general source-level protocol body uses them |

Key implementation boundaries:

* [`code_layout.ml`](../../compiler/lib/code_layout.ml) resolves fixed PPM wire
  ranges. [`qec_families.ml`](../../compiler/lib/qec_families.ml) validates typed
  QEC bindings and computes disjoint physical bases. `qec_sys` now accepts
  multiple supplied codes; `Rules2` selects the code of each operand.
* [`qec_call_arguments.ml`](../../compiler/lib/qec_call_arguments.ml) validates
  each family's declared code. Calls currently preserve fixed global bindings;
  general family relocation and dynamic placement are not implemented.
* [`qec_text_input.ml`](../../compiler/lib/qec_text_input.ml) accepts only the
  exact `canonical_product` template: one surgery data ancilla, parent checks,
  `P*X[a]` and `X[a]`, and Z detachment. Its metadata are fixed syntax, not
  user-editable check definitions. A named base still requires matching operand types; `operand_codes`
  selects each operand family's actual code. Split operands must equal the original factors.
* [`qec_surgery_completion.ml`](../../compiler/lib/qec_surgery_completion.ml)
  enforces one complete canonical region with parent extraction, syndrome
  decoding, connection-outcome decoding, and split, at the selected canonical
  round policy. An open merge cannot span a loop, guard, or gadget call.
* [`rules2.ml`](../../compiler/lib/rules2.ml) implements that construction.
  `MeasLogical` also refuses destructive readout for `k != 1`; it cannot be used
  to simulate a transfer by destructively reading one logical in an LP/BB block.

## Consequences for the papers

### Gidney 2025 cold storage

The [local paper source](../../Library/2505.15917/source/main.tex), physical
layout discussion, uses hot distance-25 surface patches and cold surface codes
concatenated below a two-dimensional parity-check code. Yoke measurements share
workspace with Z-splitting operations that stream correlated copies of cold
logical qubits to hot lookup addresses. These are not arbitrary unknown-state
cloning operations. The paper explicitly leaves detailed cold-storage workload
analysis and simulations to future work.

A finite concatenated stabilizer code could be expanded into the existing flat
`CodeBlock` representation if its exact checks and logical basis were supplied.
Similarly, current canonical parity operations can describe some ideal yoke
measurements. Neither observation establishes the paper's physical protocol:

* The source cannot select inner and outer check sets on the same physical data
  or represent their separate maintenance phases and decoder context.
* Flattening hot and cold storage into one declared code loses the independent
  block layouts and phase information needed for the stated architecture.
* The current `split` cannot implement Z-splitting to a new destination. One
  can now synthesize the logical isometry and its erasure using existing PPM
  measurements and corrections on already encoded wires, via `Ppm_transfer`.
  This retains the original physical blocks and does not supply the geometric
  surgery, yoke scheduling or initialization required by the paper architecture.

The reported 430 physical qubits per cold logical qubit is a resource estimate,
not a code declaration or an executable extraction/streaming program.

### Cain–Xu 2026 heterogeneous surgery

The [local paper source](../../Library/2603.28627/source/main.tex), Appendix
`app:surgery` and `app:surgery_concrete`, requires memory/processor/factory
operators with different code types. Its low-rate construction supplies ancilla
checks and connection matrices, prepares the ancilla system, measures deformed
checks for `tau_s` cycles, and detaches with measurement-dependent corrections.
The cross-block construction can connect two ancilla systems through a bridge.
The concrete architecture uses target-dependent ancilla systems and two bridges.

Our fixed one-ancilla canonical product circuit is not that graph construction.
Its ideal logical parity behavior cannot justify the paper's ancilla counts,
cycle count, distance, or fault tolerance. Supplying LP24 and BB18 code matrices
therefore does not fill the missing surgery descriptor.

There is related reusable Lean infrastructure:
[`LDPCSurgery.lean`](../../FormalRV/QEC/LatticeSurgery/LDPCSurgery.lean) has a
single-data-code `SurgeryGadget` with ancilla matrices, connection matrices,
`tau_s`, and a target/span witness; the QEC circuit layer can construct merged
extraction circuits. Those objects have no binding in the executable `.qec`
parser/AST or the OCaml lowering path. Its comment refers to
`LDPCSurgeryBridge.lean`, but no such file exists in the current checkout; that
reference is not evidence of implemented bridge support.

The paper also defers further construction details and some simulations. Exact
graphs or an explicitly selected, source-justified construction algorithm still
need to be supplied and checked after the language can carry them. Hardware
footprints and estimated distances alone cannot generate the missing circuits.

## PPM-first design: keep the operations simple

The user's design direction is to compile everything from PPM (`.qppm` in this
repository), keep the language small, and use simpler implementations where
exact physical constructions are impractical. Paper QEC remains generated;
hand-authored QEC-only demonstrations do not complete this compilation path.

```text
PPM + code/layout/protocol compilation settings
                  |
                  v
        generated QEC + concrete protocol bindings
                  |
                  v
        SysProg + explicit machine inputs -> ftq_vm
```

Step 1 is implemented through the optional `--layout` compiler setting, with a
small canonical descriptor generalization for operand-specific codes. It adds
no PPM instruction or new QEC statement constructor. Steps 2-4 beyond the
existing generic canonical parity construction remain proposed work.

### 1. Make existing multiple-code declarations effective

The PPM AST already has `codes_decl : Code.block list`, but `code_decl` selects
one active code. `main.run_one`, `Rules1.compile_analyzed`, and
`Local_plan.measurement_protocol` currently take one selected `Code.block`.
The new optional layout now supplements that selection through both stages;
fixing only direct `qec_sys` would have left the PPM pipeline unsupported.

Add an explicit compilation setting that assigns PPM wire ranges/roles to
code-typed storage families. Start with fixed assignments; do not require a
general dynamic placement optimizer. Resolve a logical operand through that
map before choosing its code's representative. Propagate family bindings and
distinct storage bases through both R1 and R2, including calls and maintenance.
Emit the selected types and bindings into QEC so downstream stages do not need
to guess the compiler's layout. Conflicting source declarations and compilation
settings must be diagnosed rather than silently overridden.

This is primarily compiler implementation and configuration work: the current
`family[block][logical]` address form already contains the needed distinction.
Hardware coordinates and routing remain in the system layer.

### 2. Generalize the implementation behind existing merge/extract/split

A list of stabilizer codes says what each isolated block is. It does not specify
the joint checks and ancillas used to measure a particular product across them.
Multiple valid constructions can implement the same logical PPM with different
resource costs. The compiler needs a deterministic choice of construction.

Implement a small library of checked surgery builders, selected by the
compilation settings and operand code types. Reuse the existing sequence:
preparation, merge, extraction, decoding, split, and conditional frames. The
builder returns the actual merged checks, site mappings, ancilla requirements,
round count, and outcome interpretation; resource values follow from that body.
Extend the current canonical descriptor only enough to carry the selected
construction and its parameters. Do not start with a user-programmable graph DSL.

QEC must bind the resulting implementation reproducibly, either as generated
declarations or through exact versioned implementation data. A protocol name
whose meaning can silently change in R2 is insufficient. The existing canonical
construction remains available with its current, explicitly limited guarantees.
Arbitrary surgery cycles must come from the selected construction rather than
being forced to equal every participating code's distance.

### 3. Compose transfers; avoid a new split operation initially

The first composition is now implemented in `Ppm_transfer.move_and_reset` and
the authored multi-code transfer example. For already encoded data, logical Z
measurement plus conditional X resets the destination without extending the
preparation syntax. Joint XX measurement, source Z measurement and conditional
corrections move the source state and reset it. The old destination is discarded.
The existing split retains its meaning of closing a merge. See
[the contract and executable checks](MULTICODE_LAYOUT.md#transfer-using-existing-ppm).

This uses nondestructive logical measurements and preserves unrelated logicals
in packed blocks. Fixed-interface retained gadgets and repeated calls compile
and pass resource checks. Initialization of unencoded physical blocks, automatic
wire remapping, and insertion as a compiler rewrite remain separate work; the
current explicit PPM program selects where subsequent operations run.

This preserves logical behavior but does not automatically reproduce the
paper's geometric split, timing, or error properties.

The same library now includes `split_z` and `erase_z_branch`: they create a
Z-correlated pair and erase its destination branch using existing PPM. This is
the logical effect needed before a streaming address can be used coherently,
with an explicit correlated-subspace precondition for erasure. The authored
example demonstrates phase kickback and keeps both code blocks allocated.
It does not alter the meaning of the QEC `split` operation or add primitive
syntax. See [the streaming scope](MULTICODE_LAYOUT.md#correlated-logical-streaming).

### 4. Try compiled maintenance gadgets before adding check-set syntax

Represent inner patches explicitly and generate outer parity-check gadgets
using existing logical PPM operations. Fixed loops can interleave inner
extraction and outer checks; this can avoid a new `cold_storage` statement,
overlapping encoded-view syntax, and a general check-subset operation.

This is a candidate implementation strategy, not a completed yoked protocol.
It still needs the actual outer checks, logical encoding/placement, an
appropriate physical implementation of those PPMs, and decoder context. If
those cannot be represented faithfully and efficiently by generated gadgets,
add only the specific missing declaration field or check selector then.

### 5. Simplify implementations without hiding the changed claim

Prefer deterministic construction and serial/shared-workspace schedules before
parallel, target-optimized versions. A slower implementation is useful if it
implements the same logical operations and its maintenance/resource obligations
are checked. It is not automatically a resource upper bound for a different
protocol, and additional idle time may change its error analysis.

If yoked storage is impractical initially, ordinary encoded storage can support
an explicitly labelled alternative architecture. It can validate compilation
of the algorithm, but cannot validate the paper's cold-storage footprint. Keep
such alternatives in Examples or separately labelled comparison evidence, not
as silently replaced paper artifacts. Likewise, the current one-ancilla ideal
parity construction is not evidence of fault-tolerant heterogeneous surgery.

The family/layout foundation and logical transfer composition are implemented
end-to-end from PPM. Paper-specific heterogeneous PPM builders and cold-storage
maintenance remain open. Grow the language only when these implementations
demonstrate a necessary missing field, and obtain the user's approval before
adding any new QParamQEC primitive.
Magic production may remain the agreed VM system call. Resource admission,
logical semantics, and fault-tolerance assumptions remain separate checks.

## Reproducible evidence

[`qec_protocol_capabilities.ml`](../../compiler/test/qec_protocol_capabilities.ml)
contains 16 passing checks covering text roundtrips, positive storage and surgery
lowering, same-block packed logical parity, and explicit refusals for the missing
capabilities. All small code instances are compiler regression controls, not
paper substitutes. Run from `compiler` with the repository's OCaml environment:

```text
dune exec --build-dir _build_resource_continuation -j 2 test/qec_protocol_capabilities.exe
```

The positive surgery inputs are generated by `Rules1`, serialized, parsed back,
and lowered by `Rules2`. Refusal controls mutate those in-memory fixtures, never
paper artifacts. These tests document current boundaries; an implementation
that expands the language should replace the relevant refusal with positive
semantic and resource controls and update this report.

The original direct-QEC refusal report in
`compiler/_scratch/qec_protocol_capabilities/results.json` is historical: its
blanket multiple-family refusal has been superseded. The first two boundary
controls now reject inconsistent combined family bounds, while positive mapped
PPM tests cover the implemented path. Current executable test commands and
semantic/resource scope are recorded in [MULTICODE_LAYOUT.md](MULTICODE_LAYOUT.md).
No new Lean proof is claimed for mapped compilation.

Full-paper validation remains **0/3**, and stored-generation reconciliation
remains a separate issue. See the
[current resource status](../../FormalRV/Audit/Resource/PaperInputs/OCAML_RESOURCE_STATUS.md).
