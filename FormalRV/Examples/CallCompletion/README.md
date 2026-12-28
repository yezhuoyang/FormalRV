# CallCompletion: a program ends when its last call returns

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A call lasts for its declared span. The runtime budget of a program must therefore cover the return of every
call, even if the last physical instruction ends earlier or there is none. Each file isolates one case of this
rule:

| File | Last instruction ends (ns) | Last call returns (ns) | Reason |
|---|---:|---:|---|
| [`empty_call`](empty_call.sysprog) | 0 | 1500 | An empty 1000 ns call starts at 500 ns |
| [`nested_empty`](nested_empty.sysprog) | 0 | 3000 | The outer 2000 ns call starts at 1000 ns; its child returns at 2500 ns |
| [`loop_empty`](loop_empty.sysprog) | 0 | 4100 | Four calls start at 100, 1100, 2100 and 3100 ns |
| [`parameter_span`](parameter_span.sysprog) | 0 | 1700 | The argument sets a span of 1500 ns; the call starts at 200 ns |
| [`late_return`](late_return.sysprog) | 600 | 1500 | A 100 ns gate ends long before its call returns |

The machines and factory contracts are artificial test values. The times belong to the printed schedules; they
are not lower bounds.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases in [`call_completion.cases`](../../../ftq_vm/ocaml/test/cases/call_completion.cases) validate each
file at the time its last call returns. They refuse an empty child that returns after its parent (`CALL_SPAN`),
a program budget that ignores the return (`PROGRAM_BUDGET`) and a gadget budget below the span
(`GADGET_BUDGET`).

In Lean, `SourceCompletion.Event`
([SourceCompletion.lean](../../QParamSpecSys/SourceChecks/SourceCompletion.lean)) lists the completion events of
a listing: instructions, call returns, nested calls and every loop trip. `SourceCompletion.check_sound` proves
that an accepted listing meets the deadline at every event. The resource certificate commands of
[QParamSpecSys](../../QParamSpecSys/README.md) produce this result as `source_completion`; read the return bound
from its theorem `all_events_finish`, not from the physical `certificate`. No Lean module checks the files of
this folder, and runtime guards are refused by this check.
