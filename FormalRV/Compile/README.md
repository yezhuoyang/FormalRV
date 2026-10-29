# Compiler proofs: what each boundary guarantees

The proof development connects a source command, a lowered program and the
meaning of both. It also checks allocation and resource obligations that
semantic equivalence alone does not establish.

```mermaid
flowchart LR
  S[Source] --> P[Proved pass rules]
  P --> T[Target semantics]
  O[OCaml output] --> V[Translation validation]
  V --> P
  O --> R[Independent resource admission]
```

## One local proof, then composition

For a logical Pauli product $`P`$, the intended measurement branches are
$`M_b=(I+(-1)^bP)/2`$. The local surgery proof shows that the implemented branch,
after the appropriate decoding and helper-state view, realizes the same
instrument. Loop invariants and call contracts then compose those local facts.

An optimization such as $`H_t\,\mathrm{CX}_{c,t}\,H_t=\mathrm{CZ}_{c,t}`$ preserves
the intended channel. Its physical implementation still needs fresh storage,
record-dependent corrections, and an admitted schedule. These are separate
checks, not consequences of the matrix identity.

## Start here

| Question | Entry point |
|---|---|
| Which PPM→QEC transformations have proofs? | [Passes](Passes/README.md) |
| How is actual R1 output checked? | [NativePlan](NativePlan/) |
| How are staged QEC→system checks connected? | [SysPasses](SysPasses/), [system pass design](../../docs/design/QEC_TO_SYS_PASSES.md) |
| What are the local protocol assumptions? | [Protocol contracts](LOCAL_PROTOCOL_CONTRACTS.md) |
| Which resource contract is being checked? | [Resource contract](RESOURCE_CONTRACT.md), [VM guide](../../ftq_vm/README.md) |
| How do I run the compiler? | [Compiler walkthrough](../../compiler/README.md) |

## Read the proof boundary precisely

The pass-chain theorems establish refinement for their covered syntax and stated
code/operand/delivery conditions. Computational validators can discharge specific
conditions for a particular source and target. A theorem about a Lean function
is not automatically a theorem about every run of the OCaml executable.

The multi-family layout path is proved (`compile_soundM_multi`, `compile_sound_certifiedM`); the
single-family `compile_sound`, on which `compile_sound_certified` rests, is its instance at one family.
Several optional passes still use the R1 fallback. Ideal code/surgery semantics omit noise and do
not prove fault-tolerant distance. The system side has separate physical
resource/protocol certificates; native VM admission is independent executable
evidence. See [current pass coverage](Passes/README.md) before choosing an endpoint.

## Subject map

The implementation is organized by subject. Declaration namespaces keep their names when a file
moves, so a namespace need not match its folder. Use the
[code map](../../docs/codemap/README.md) for current paths and callers:

```powershell
python3 scripts/codemap/codemap.py area FormalRV/Compile
python3 scripts/codemap/codemap.py search "surgery measurement"
```

<details>
<summary>Detailed module families</summary>

| Folder | What it holds |
|---|---|
| [Lowering/](Lowering/README.md) | The Lean reference of the R1 lowering walk and its scoped mirror: walk, calls, loops, records, resources and record-compiler receipts (rows below). |
| [SysPasses/](SysPasses/) | Soundness of the staged `.qec` → `.sysprog` checkers ([design](../../docs/design/QEC_TO_SYS_PASSES.md), §7). |
| [Passes/](Passes/README.md) | `.qppm` → `.qec` as verified passes: hygiene, desugaring, selection, the optional fusion and readout passes, layout, and the end-to-end, validation and certification theorems. |
| `Validation/` | Translation validation of one emitted R1 measurement (lattice-surgery) block, plus the four-namespace call-frame algebra that validation is stated over. |
| `Index/` | Natural-number index normal forms, lexical scope invariance, sum bounds and scalar-environment agreement. |
| `Code/` | Signed and addressed Pauli matrices and the stabilizer code declaration: interpretation, GF(2) rank certificates, exact encoder isometry and completeness. |
| [Execution/](Execution/README.md) | Independent source and target execution views and their matching, transport of a matched execution to encoded states, and guarded, dynamic, parametric and preparation replay. |
| `Artifact/` | Total reader and renderer for emitted .qppm/.qec text and the commands that embed artifact text as Lean data. |
| `System/Protocol/` | R2 (.sysprog) protocol-block certificates and the primitives they use: surgery and extraction blocks, check and controlled primitives, key addressing, tensor embedding/permutation, magic delivery ports, the merged-surgery declaration. |
| `Preparation/` | Ideal Kraus models of T/Y/CCZ magic-state preparation and delivery: states, trace, positivity, delivery layout. |
| `CodeBlock/` | Certified code blocks: block tensor encoders, matrix encoders, logical encoder search and completeness from rank. |
| [Register/](Register/README.md) | Quantum register layouts and observation charts: block, inventory, cursor, partial and disjoint layouts, logical subsystems, signed resource delivery and encoded resets. |
| `Lowering/Resources/` | Resource windows and bounds: reservation traversal, loop pitch suprema, resource frames and relocation, the certified symbolic bound walk. |
| `Source/` | Source side (.qppm): scope, call fuel, index translation, renaming/normalization and compositional source derivations. |
| `Lowering/Records/` | Exported record ledger: newest-writer histories, record families, symbolic last-writer lookup, affine loop summaries, port history, call-argument substitution in exported indices. |
| `Target/` | Target side (.qec) compositional decoding: target fuel, composition, continuation, derivation producers, sparse replay with reservation gaps. |
| `FileCertificate/` | Whole-file quantum certificates: file structure, coverage, probability, fuel independence, decoded-artifact endpoints, cursor replay over a file. |
| [Injection/](Injection/README.md) | Consumption of magic states: exact channel equations for T/Y injection and quarter rotations with external records, and the selected-data instruments built on them. |
| [Lowering/Walk/](Lowering/Walk/README.md) | Lean reference of the R1 lowering walk with a threaded compiler context: factors, local sequences, guards, hierarchical bodies, parameter choices, source write effects, loop entry and binder contexts. |
| `Lowering/Calls/` | QEC calling convention above the walk: call return and binder substitution, local operands, framed operand normalization, public and declaration calls. |
| `Lowering/Loops/` | Loop body lowering: body slots and re-entry, compiled loop iterations and exits, loop record/port histories, port barriers, loop reservation and declaration ceilings. |
| [Lowering/Scoped/](Lowering/Scoped/README.md) | Scope-aware mirror of the lowering walk with origin-tagged records and ports: every Scoped*/Placed* file plus the recursive record histories and relocated surgery they depend on. |
| `SyntaxComparison/` | Finite structural comparison of a lowering result against emitted .qec body syntax: per-construct matchers, replay equivalence, target body production and shape inversion. |
| [Lowering/RecordCompiler/](Lowering/RecordCompiler/README.md) | Compositional record-compiler receipts on top of the scoped mirror: record contexts, receipt composition for loops, choices, counter and descending loops, call entry and callee-body construction. |
| `Admission/` | Lean twins of the per-concern OCaml admission checks named in emitted certificates: .qec scope, families and capacities, the recursion contract (ranked calls, resource envelope, reported multiplicity). |
| `Extraction/` | Syndrome extraction and maintenance: direct, scheduled, signed and contracted extraction, storage bands, measurement counts, decoder resources, explicit maintenance checks. |
| `System/Physical/` | R2 physical execution certificates: native-address frame execution, guard assembly, physical instruments and channels, preparation plans, encoder Clifford words, decode scope. |
| [NativePlan/](NativePlan/README.md) | Admission of the plan exported by the actual OCaml lowering walk against its source and emitted text, and the resource certificates built from that admission. |

</details>

The [pass architecture](PASS_ARCHITECTURE.md), [source coverage](SOURCE_COVERAGE.md)
and [artifact certificate guide](ARTIFACT_CERTIFICATES.md) explain individual
validation endpoints. Dated checkpoints describe their recorded source snapshots, not a fresh
full-repository build. Some older history files are local-only and are not
available in a clean clone.
