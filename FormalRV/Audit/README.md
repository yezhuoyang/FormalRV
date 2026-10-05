# Paper audit index

Open a paper folder to review its program files. Its root contains only `.prog`,
`.qppm`, `.qec` and `.sysprog` artifacts and the two proof directories below.

| Paper | Authored program | Resource review | Semantic review |
|---|---|---|---|
| Cain–Xu 2026 | [CainXu2026.prog](CainXu2026/CainXu2026.prog) | [Resource](CainXu2026/Resource/README.md) | [Semantic](CainXu2026/Semantic/README.md) |
| Gidney 2025 | [Gidney2025.prog](Gidney2025/Gidney2025.prog) | [Resource](Gidney2025/Resource/README.md) | [Semantic](Gidney2025/Semantic/README.md) |
| Gidney–Ekerå 2021 | [GE2021.prog](GidneyEkera2021/GE2021.prog) | [Resource](GidneyEkera2021/Resource/README.md) | [Semantic](GidneyEkera2021/Semantic/README.md) |

## Layout and generation

```text
<Paper>/
  <name>.prog                authored source
  <name>.qppm                OCaml output, when generated
  <name>.qec                 OCaml output, when generated with the paper's code
  <name>.sysprog             OCaml output, when generated with explicit machine/spec inputs
  Resource/
    README.md               resource index and current input links
    Logical/                source-level counts and contracts, grouped by subject
    System/                 physical-machine resource proofs, where available
    Tools/                  resource analysis tools, where available
  Semantic/
    README.md               semantic index
    Arithmetic/             adder, modular, multiplication and phase-product proofs
    Lookup/                 lookup and unlookup proofs
    Preparation/            state preparation
    Readout/                Fourier and measurement proofs
    Loops/                  per-loop contracts and composition, where applicable
    ModExp/                 modular-exponentiation composition, where applicable
    Bindings/               parsed-source bindings
    Contracts/              shared obligations within the paper
    Composition/            whole-program composition
    Validation/             regression and counterexample checks
    Reports/                earlier gap maps and handoffs
```

Only populated categories are present. The GE2021 `.shared.prog` at the root is
an authored source library used by the main program. A proof-specific readout
contract is under `Semantic/Inputs`; it is not a second full-paper implementation.

Generate downstream stages with the [OCaml compiler](../../compiler/README.md).
Do not hand-edit generated program stages or add `#` comments to any of the four
program formats. Put explanations in Markdown and explicit machine/contract
inputs in the resource branch or shared input catalog.

The existing three QPPM snapshots currently **differ from the current OCaml
emitter's output**, including specification/resource fields. They were retained
unchanged during this move because downstream audits bind to those bytes.
Do not treat them as reproduced current OCaml outputs. See the
[generation check](Resource/Reports/GENERATION_STATUS.json); reproduce it with
`python scripts/check_paper_generation.py`. Reconciliation and regeneration of
dependent inputs remain necessary; layout validation does not certify generation.
The current check also generates each authored paper twice into temporary review
paths using `prepare_qppm`. These fresh candidates reproduce byte-for-byte, as
does fresh distance-27 GE2021 QEC generated from its new QPPM candidate. This
separate positive result does not reconcile the stored proof snapshots.
The stored GE2021 QEC preparation also differs from fresh OCaml lowering of its
current QPPM input. The same check records that difference and its first location.

**Missing stages remain missing.** The three roots currently have authored source
and generated QPPM. The full distance-27 GE2021 QEC preparation is in the
[resource input catalog](Resource/PaperInputs/GE2021/README.md), with its
limitations. No paper-faithful, admitted full `.sysprog` is currently available
for these three papers. This reorganization does not establish new resource results.
See the [current OCaml audit status](Resource/PaperInputs/OCAML_RESOURCE_STATUS.md).
The [compilation continuation](Resource/Reports/THREE_PAPER_COMPILATION_CONTINUATION.md)
records a complete current GE2021 review compilation in compiler scratch. Its VM
run requires missing execution inputs; compilation is not full-paper admission.

## Shared audits and supporting material

- [Resource inputs and machine profiles](Resource/PaperInputs/README.md): actual-code components, compiler inputs and VM reports.
- [Resource reports](Resource/Reports): resource ledgers, cleanup records and the [old-to-new path map](Resource/Reports/LAYOUT_MIGRATION.json).
- [Shared semantic rules](Semantic/README.md): cross-paper Hoare contracts, outcomes and validation.
- [Vanilla reference](Vanilla/Semantic/README.md): textbook Shor, separate from paper implementations; [resource branch](Vanilla/Resource/README.md).
- The dated compiler-approximation review of 2026-09-05 is retired to `archive/CompilationApproximation_2026_09_05` (not built; kept for provenance).
- [Design review](DesignReview_2026_09_04) and [example pipeline review](ExamplePipelineReview_2026_09_04): supporting review records and tools.
- Other paper notes: [Babbush2026](Babbush2026/Semantic/README.md), [Peng2022](Peng2022/Semantic/README.md), [Pinnacle](Pinnacle/Semantic/README.md), [Xu2024](Xu2024/Semantic/README.md).

Earlier overviews are retained in `Semantic/Reports` as historical records. Use
the current input reports and the actual theorem statements to assess scope.

## Maintaining the layout

Run `python scripts/check_audit_layout.py` from the repository root. It checks the
paper-root layout, program includes, comment policy and Audit import targets.
Run `python scripts/build/build_hoare.py --list` to inspect source-bound build targets
before a selective Lean build. The relocation preserves declaration namespaces;
import modules by their new paths, without renaming existing theorem references.
