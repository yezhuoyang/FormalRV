# Fourth-loop arithmetic and initialized workspace

Status: validated by `Audit.Hoare`, 4,583 jobs, exit 0. The earlier
4,580-job window checkpoint describes its recorded inputs, not this continuation.

## Source repair

The fourth-step source writer omitted three inputs used by the circuit:

1. The accumulator read rail starts at zero before the XOR lookup writes its
   encoded subtraction word.
2. The interleaved carry cells and the separate modular-fixup flag start at zero.
3. Every fresh measurement slot in the step's declared record allocation starts
   at zero. Unexecuted conditional readout bands must also retain that zero state
   because later phase-correction loops inspect them.

Both `gLoop4Step` and `gLoop4` now declare these bands in `assumes`. Their `ensures`
retain the reusable zero read/carry/flag workspace needed by the next iteration.
Used records are omitted from the output; the loop must frame future iterations'
fresh records. The carry band has `f+2` cells: its last cell is the fixup flag,
`accBase+3*(f+1)+2`, outside the `f+1` arithmetic data cells.

Only these two source rows' state columns changed. Exact byte reversal confirms
that the gadget bodies, parameters, scalar guards, definitions, outcome columns,
and resource columns are unchanged. Evidence:
`loop4-arithmetic-source-preservation.json`. The current source SHA-256 is
`350DE115CE995570E0D2A6DCE29E0EDE5AC08D5B93FD7725A121C7FDDE3186B9`.

## Shared proof path

`HoareAdderReadoutChain.mod_sub_sequence` consumes the existing placed
`gidneyModAddSub` row and the `mxDescending` row. It requires no arithmetic
correctness hypothesis. The previous third-loop caller now uses this shared
interface with its original theorem statement, removing its repeated conversion
of the child writers into cells.

`HoareLoop4AdderReadout` pins the actual third and fourth statements of the parsed
`gLoop4Step`, evaluates their actual argument lists and shifted placement, and
derives their complete layout from `gL4StepReq.requires`. The existing sequential
Hoare rule composes the two contracts. The result is `(a+b) % 2^(f+1)` with the
operand and carry rails cleared. Here `a` is the lookup's encoded word; the
wrapper does not negate it. Table encoding remains a separate source obligation.

The module also develops the preservation of the next fixup flag and all record
slots after the arithmetic/readout pair. Its `nextBase` is proved equal to the
actual inlined add-back record base. These cells, together with the arithmetic
output, supply `HoareModAddBackPlacement.input` without an assumed state bridge.
The inlined add-back body still needs its own lowering/composition at this caller.

The source accumulator field is now selected by the existing structural match,
shared in `HoareSourceFields`. Admission no longer assumes a fixed number of
tensor fields, which broke when the source acquired its missing workspace.
The mandatory source-shape check still pins the exact lookup expression.
`HoarePrimeRecordPrefix` owns the existing record-width inequality used by both
third- and fourth-loop admission. Moving that unchanged proof removes the
fourth loop's unnecessary dependency on the full third-loop implementation;
the old public theorem remains a forwarding theorem.

`HoareLoop4Window` now interprets the complete strengthened input and retains its
read, carry, flag and record cells through both actual copy calls. Its nonzero
input witness survives. Besides the earlier padding check, the parsed assertion
rejects independent corruptions of the read cell 85, carry cell 87, flag 162 and
record 1000 at the existing layout. These are precondition rejection checks, not
claims that every corruption produces a failing full-paper execution.

## Lookup-definition discrepancy under investigation

A numerical comparison found that the current formal source truncates each
individual bit contribution before summing, whereas the cached author code in
`Library/2505.15917/software/gidney2025-code/src/facto/algorithm/prep/_precompute_table4.py`
truncates the whole window contribution and stores its modular negative.
For prime index 0, window width 2, window index 1 and address 3, the formal
definition computes 326302; the whole-window contribution is 326301 and the
author's negative table entry is 403994 modulo 730295. Evidence is recorded in
`loop4-arithmetic-table-review.json`.

This is numerical evidence, not yet a Lean-certified source-evaluator
counterexample. It identifies a discrepancy in our transcription; it does not
establish a bug in the paper. No lookup definition was changed in this
checkpoint. Certify and resolve the table value, its subtraction encoding and
the matching phase tables before claiming the full fourth-step contract.

## Remaining boundaries

- The preceding lookup must supply the arithmetic operand while preserving the
  accumulator, padded residue, flag, carries and future records. The general
  coherent lookup contract already exists and should be consumed here.
- The source needs the actual ANF table and phase-table equations. Resource
  correctness and a table offset do not prove the encoded arithmetic value.
- The inlined add-back, conditional comparison lookup, measured phase correction
  and both releases still need complete caller composition.
- The complete fourth-loop invariant, parent transfer of padded zeros, coherent
  prime/tail/outcome proof, and recursive contract coverage/use remain open.
- Basis-support state handoffs do not establish preservation of relative phases
  across the source's accumulator and residue binders.

No new semantic primitives, source rows or complete standalone gadget
implementations are counted in this continuation. The checked parser survey is
unchanged: Gidney 50 reachable / 5 missing rows, CainXu 50 / 22, GE2021 33 / 0.

## Validation

The shared module passes its direct Lean check in
`loop4-arithmetic-shared-direct-1.log`. The strengthened window body with a freshly
parsed step row passes its isolated check in `loop4-arithmetic-window-direct-4.log`
(18 clean-proof checks and six dependency gates). The exact current admission,
window, record-prefix and arithmetic/readout declarations pass together with
freshly parsed loop and step rows in `loop4-arithmetic-combined-direct-5.log`
(50 clean-proof checks and 14 dependency gates).

The source refresh in `loop4-arithmetic-source-refresh-1.log` finished with two
missing-import failures: the new shared modules were added after Lake had
already read the graph. The subsequent aggregate using the current graph passes
in `loop4-arithmetic-final-aggregate-1.log`: 4,583 jobs, exit 0. The four actual
modules contribute the same 50 clean-proof checks and 14 dependency gates.
`loop4-arithmetic-source-survey.json` is a successful fresh checked-parser
survey, equal to the maintained inventory. All 37 affected source readers have
new `.olean` and `.trace` files after the current source edit, recorded in
`loop4-arithmetic-reader-validation.json`. All 1,159 frozen files in
`loop4-arithmetic-validation-inputs.json` still match; the import closure also
matches. The compact checkpoint is `loop4-arithmetic-validation-status.json`.
