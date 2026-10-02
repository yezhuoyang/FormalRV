# Retained calls participate in record reservation — 2026-09-18

## Actual compiler defect (R3)

R2's look-ahead scan reserved explicit reads and writes in statements, guards and loops,
but treated every retained `Call` like `Skip`. An earlier split could therefore allocate its
scratch result in a record read by a later gadget. The native regression failed before the
fix: the split wrote `c[2]`, and `futureRead` consumed that same incoming bit. Its own declared
record window was three bits. This is a public QEC-AST compilation defect; the standalone
text reader's additional header inference is not claimed to reproduce the same old output.

`Examples/CallRecords/Incoming.qec` saves the actual API input with the incoming bit included
in the program's three-bit declaration. Its internal R1 work total is two bits; that field
alone is insufficient to protect incoming classical data. `Incoming.sysprog` is the current
output: the split writes `c[3]`, and the retained gadget still reads `c[2]`.

## Shared interface and proof

`Qec_call_records.instantiate` is an opaque call-window constructor. It uses the same complete,
identity-family argument projection as R2 call lowering, instantiates the declared record width
simultaneously, and adds the actual `rv_recbase` when present. An absent base means absolute
record addresses. The look-ahead walk reserves this endpoint and closes it over enclosing
loops using the existing checked symbolic-bound algorithm. It never expands a gadget body.
Missing declarations and invalid argument lists are refused instead of returning an empty
footprint. The source declaration table is reset for each public compilation.
The shared classical declaration is a conservative window, not an exact live-record count.
Even an unused declared window is protected; the argument-projection regression now checks
private syndrome bases 3 and 6 after a three-bit window, instead of the old 0 and 3.

`QecCallRecords.lean` proves the endpoint formula for arbitrary parameter/table environments,
preservation of a callee's record bound under argument substitution, separation of the protected
window from later scratch, conservative cursor joining, and closure over any loop iteration.
`certified_gadget_window` obtains the declared bound from the existing checked native gadget
header/body plan; it does not ask the caller to invent a resource summary.

The declaration/body obligation remains explicit: an arbitrary handwritten undersized callee
header is not made correct by reserving it. Nor does this module prove the full OCaml walk or
close whole-program allocation composition. The current actual-file audit checks the QEC text,
the independently parsed system split destination and callee read, and the old/new interval
collision facts. The native regression additionally exercises parameterized and looped calls.

## Validation

The focused native suite passes 30 checks, including a nonzero record base and a loop with
varying call widths. The review script regenerates and compares all three saved artifacts
(`Incoming.qec`, `Incoming.sysprog`, `Generated.lean`) and rechecks the Lean audit. Detailed
logs are under `compiler/_scratch/record-call-*` and `compiler/_scratch/call-records-*`.

The final `lake build FormalRV.Examples.CallRecords.Audit` passes: six generic clean theorem
checks, seven actual-example clean theorem checks, and exact system-file round-trip validation.
The system inspection is through the independent parser, not the native regression's exported
list of scratch indices. Only standard Lean axioms are used.

The complete native `dune runtest -j 8 --build-dir _build_m5_return` gate passes after the
exact call-projection address expectation is updated. The broad run includes the actual Steane
surgery/injection fixtures, 128 emitted extraction pullbacks and 392 rejected circuit mutations,
all loop directions, recursive frames/returns, and magic delivery. The three saved artifacts
also regenerate byte-for-byte. `call-records-native-all.log` records the broad run and its one
obsolete address expectation; `call-records-native-final.log` records the successful final gate
with unchanged successful tests reused by Dune.

Whole-program composition, remaining protocol/profile connections and the full release gate
remain open. Completion stays at the 93% engineering estimate until an exit obligation closes.
