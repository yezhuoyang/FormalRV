# VM: a case on measured records

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/SYMBOLIC_OCAML.md) ·
[When a record may be read](VM_RECORD_READINESS.md) · [Code map](../codemap/README.md)

An ordinary `case` of a listing selects on a value that is fixed before the run, such as a loop index or a table
entry. Some programs select on measured outcomes: in a semiclassical readout the rotation of one bit depends on
the bits read before it. Written as guards, `when b:` and `when ¬b:`, every body is reserved as taken, so the
charge is the sum of the bodies although one of them runs. `case record` states that one arm runs, and the VM
charges the arms as alternatives.

## The rule

```text
case record b0, b1, ..., b(k-1):
  v:
    <arm>
  ...
```

- The selector is the number v = Σ parity(bᵢ) · 2ⁱ over k record bands, 1 ≤ k ≤ 16.
- Each arm has a label below 2ᵏ, and the labels are distinct. There are at least two arms.
- The arm labeled v runs. If no arm has that label, nothing runs.
- The arms start from one base and are joined: the case takes the longest arm's time and, at each instant, the
  largest use of any arm.
- A record that any arm writes counts as written after the case, at the latest completion of its write.
- The selector is read like the selector of a guard: from the start of the case to its first operation. Every
  bit is written and decoded by then. With `software_frames` in the machine block, every earlier update of the
  [frame table](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md#rule-1-the-frame-table) is complete as well.

| Refusal | Cause |
|---|---|
| `CASE` | no band or more than 16, a single arm (that is a guard), a label that the bands cannot take, two arms with one label |
| `RECORD_NOT_READY`, `RECORD_UNDECODED` | the selector is read before its bits are written or decoded |
| `CASE_RETURNS_STORAGE` | an arm returns or takes over storage |

## Example

The listing `rc` of `ftq_vm/ocaml/test/cases/record_case.cases`:

```text
  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @0 ns  measure  basis=Z  data[1]  -> c[1]
  @100 ns  c[0] -> decode_syndrome  rounds=1
  @100 ns  c[1] -> decode_syndrome  rounds=1
  case record c[0], c[1]:
    0:
      @200 ns  H  data[2]
    1:
      @200 ns  H  data[3]
      @300 ns  H  data[3]
    2:
      @200 ns  H  data[2]
    3:
      @200 ns  H  data[2]
      @300 ns  H  data[3]
```

It is validated with a runtime of 400 ns, the end of the longest arm. Three arms use `data[2]` at 200 ns,
which is no conflict because only one of them runs.

## Why it is sound

1. The bits have one value at the start of the case and the labels are distinct, so at most one arm runs.
2. The join is at least every arm: its time, storage and services are maxima over the arms, and its records are
   the union of theirs. This is the join that the VM uses for a `case` whose selector is known only by bounds.
3. A later reader waits for the writes of all arms, so for those of the arm that runs. If that arm does not
   write the bit, the reader sees a value that this run did not write. The VM does not report this, as for a
   guard.
4. The selector's bits stay live, for the count of classical memory, until the arms decide.

## The compiler

The option `record-cases` (`Sysc_record_cases`) turns a guard and the negated guard on the same band into one
case with the arms 1 and 0. The scheduler places both arms from one start, and the listing prints
`case record <band>:`. Each arm keeps its own guard. The test is `compiler/test/qec_to_sys/record_cases.ml`.

## How it is checked

`record_case.cases` has cases for the arms as alternatives, one band, a case inside a loop, a selector read
too early, the frame table, a record written in an arm and read later, and each `CASE` refusal except the number
of bands. `rv_record_case_liveness` in `review_r5.cases` compares the classical memory with that of the two
guards.

## Limits

- A read inside an arm of a record that nothing writes is counted in `protocol_findings`, not refused.
- The VM does not use the values of the bits outside the case: two cases on the same bits are joined one by one.
- `FORMALRV_VM_NO_RECORD_CASE=1` turns the rule off.
- The rule has no Lean proof.
