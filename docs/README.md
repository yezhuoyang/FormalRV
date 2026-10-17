# Documentation guide

[Project overview](../README.md) · [Paper audits](../FormalRV/Audit/README.md)

Start with a small example, then follow the stage that answers your question.
Design documents explain the rules; dated reports record what was actually run.

## Read by question

| Question | Read next |
|---|---|
| What does a program specification mean? | [Worked examples](../FormalRV/Examples/README.md), [source specifications](../FormalRV/QParamSpec/README.md) |
| How is the compiler structured? | [Compiler guide](../compiler/README.md) |
| What makes a resource estimate admissible? | [VM guide and syscall reference](../ftq_vm/README.md), [machine fields](../MachineSpectable.md) |
| Which paper claims have been reproduced? | [Audit index](../FormalRV/Audit/README.md), then the paper's `Resource` and `Semantic` pages |
| Which further Shor estimates could we audit, and why select them? | [Literature survey and audit selection](reference/SHOR_AUDIT_LITERATURE_2026-10-17.md) |
| Where should a new component go? | [Code map](codemap/README.md), [repository rules](../AGENTS.md) |

## Compiler and language design

| Stage or feature | Design document |
|---|---|
| Gates → Pauli-product measurements | [Source pass chain](design/PROG_TO_QPPM_PASSES.md) |
| Measurements → encoded blocks and surgery | [QEC pass chain](design/QPPM_TO_QEC_PASSES.md) |
| Encoded operations → timed machine calls | [System pass chain](design/QEC_TO_SYS_PASSES.md) |
| Preserve Toffoli/CCZ structure | [CCZ selection](design/CCZ_SELECTION_PASS.md) |
| Track Clifford corrections | [Clifford frames](design/CLIFFORD_FRAME_PBC.md) |
| Compile mixed code families | [Multiple-code layout](design/MULTICODE_LAYOUT.md) |
| Account for synthesis and logical noise | [Located noise](design/LOGICAL_NOISE_LOCATIONS.md) |
| Overlap syndrome production and decoding | [Streamed decode](design/STREAMED_DECODE.md) |
| Retain large loops symbolically | [Declared trip clocks](design/DECLARED_TRIP_CLOCKS.md) |
| Represent measurement-dependent branches | [Record parity guards](design/RECORD_PARITY_GUARD.md) |
| Package an inspectable generated artifact | [Program stage folders](design/PROGRAM_STAGE_FOLDERS.md) |
| Generate named system contracts | [System contracts](design/SYSPROG_GENERATED_CONTRACTS.md) |

For example, a logical measurement can become a surgery circuit, then a timed
sequence of preparation, gates, measurements and decoding. Semantic preservation
and machine capacity are separate obligations. The compiler and VM guides identify
which are formally proved, checked by trusted code, or still open.

A proposal or design proof does not establish that an enabled production pass and
every paper artifact are covered. Read the document's latest status together with
the current code and the paper's recorded run.

## Locate an implementation

Run from the repository root:

```sh
python scripts/codemap/codemap.py where "decoder readiness"
python scripts/codemap/codemap.py area FormalRV/Compile
python scripts/codemap/codemap.py search "CCZ"
```

[areas.json](codemap/areas.json) records component purposes and entry points;
[owners.json](codemap/owners.json) records active work. Follow the
[code-map rules](codemap/README.md) before editing or relocating components.

## Historical material

[Maintenance records](maintenance/) preserve dated handoffs, earlier build failures
and cleanup decisions. Older [reference documents](reference/) use names from prior
architectures; use the current code map for paths. Earlier figures in a paper's
reports are experiments at their recorded revision and machine, not assertions about
all later compiler outputs. Exact replay also needs the recorded inputs and tool build.
