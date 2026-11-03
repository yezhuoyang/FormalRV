# Draft VM rule: the record case

[Documentation guide](../README.md) · [Frame table and factory supply](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md) · [Feature closure](../maintenance/FEATURE_CLOSURE_2026-11-01.md)

**Status: installed on the owner's approval ("Approve all", 2 November 2026), as one VM edit with rules 3b, 4 and 4b. Opt-in by its syntax (`case record`); no stored row uses it.** It is an edit of `ftq_vm/ocaml/resource_vm.ml`, which every stored verdict pins by hash.

## Why

A semiclassical readout's rotation per bit depends on earlier outcomes (Beverland2022 F09, Zhou2025 F08). `case-rotations` writes it as a case over the last m outcomes. The VM's `case` selects only on classical index values (constants, bounded tables, abstract arguments), never on a record. So the case is written as a tree of `when b:` and `when ¬b:` guards, and the VM charges a guard as taken: two complementary guards cost the sum of their bodies, though exactly one runs. On a four-rotation row at d = 13 the tree is priced at 839.5 ms against 105.2 ms for the guarded rotations it replaces.

## The rule

```
case record b0, b1, ..., b(k-1):
  v:
    <arm>
  ...
```

The selector is the run-time value v = Σᵢ parity(bᵢ)·2ⁱ of k record bands, 1 ≤ k ≤ 16. Its arms are labelled with distinct values below 2^k. The VM charges the case as it charges a bounded-table case: the arms are alternatives, walked as closed frames from one base and joined. The join has one window and, at each instant, the largest arm's footprint, services and tail. Every record that any arm writes counts as written after the case. The selector's bands are read as a guard's bands are: from the case's start to its first operation, decoded and complete there. With the frame table, the case also comes after every earlier table update. A case with one arm is a guard and is refused, as is a label of 2^k or more and a duplicate label.

## Soundness

1. **Exactly one arm runs per execution of the case, or none.** The bands' values at the case's start fix v, and the labels are distinct, so at most the arm labelled v runs. No arm runs when no label equals v; the join's `first_off` is then unknown, and the read is held to the case's end.
2. **The reservation covers any arm.** The join is the alternatives join of the bounded case. Its peak, services and windows are maxima over the arms, its record reads and writes the union of theirs, and its span the hull of theirs. Every run of any one arm is therefore inside what the join reserves. This is the argument that already makes the bounded-table case sound, where the selector's value is unknown statically; here it is unknown until run time.
3. **Record writes as for alternatives.** An arm's writes are counted as the case's writes, so a later reader waits for each of them. A later reader of a record written only by an arm that did not run reads a record the program never wrote. The protocol finding `read_unwritten` reports it, as under a guard.
4. **The selector is ready.** Its bands are read at the case's start under the guard's record rules: each band's write and decode must be complete by then (`RECORD_NOT_READY`, `RECORD_UNDECODED`). With the frame table, every earlier table update must also be complete.
5. **Nothing older changes.** A listing opts in only by writing `case record`, which no earlier VM parsed. Every other `case` takes the path it took before. `FORMALRV_VM_NO_RECORD_CASE=1` removes the rule.

## Tests

`ftq_vm/ocaml/test/cases/record_case.cases`, 13 cases:

- **Accepted:** the arms as alternatives (window 400 ns, three arms using `data[2]` at one instant); one band; a record written in an arm and read after the case; a case inside a loop; a selector read after a completed table update.
- **Refused:** a selector decoded too late (`RECORD_UNDECODED`); a duplicate label and a label beyond the bands (`CASE`); a single arm (`CASE`); an arm's write read before it completes (`RECORD_UNDECODED`); a selector before a table update completes (`RECORD_NOT_READY`); trips whose arms overlap (`LOOP_BORROW_OVERLAP`).
- **Reported, not refused:** an arm reading a record nothing writes (`read_unwritten` = 1), as under a guard.

The whole VM suite passes with the rule: 3,559 rows and cases, 0 failures.

## The compiler side

The System option `record-cases` (`Sysc_record_cases`, off by default) makes a guard and the negated guard on one band, each after the read of its band as the expansion writes it, one case with the two guards as its arms 1 and 0. Each arm keeps its guard, so the band is read and ordered as before.

- **Scheduling:** the scheduler lays the arms from one start (`case_at`).
- **Printing:** the listing prints the case as `case record <band>:` (`Sys_ast.record_case`).
- **Checks:** the scope check takes the band for the selector, and the listing-demand census (L2) counts the arms as taken, as the source's census counts its guards.
- **Test:** `compiler/test/record_cases.ml`.

## Open

On the readout row the compiled cases are printed and laid as alternatives. The VM, with or without this rule, still refuses that listing: the outermost selector of `c[206:207]` is read "at 0 ns" against a decode completing at 306,160 ns, where the listing places it at 316,160 ns. The plain `when`/`when ¬` tree is refused the same way, so the refusal is older than the rule. Small hand-written nests of guards and of record cases validate. The cause is not found; it may be the VM's timing base after statements whose spans read tables (the synthesised words). So no runtime under the rule is measured yet.

## After the first independent review (2 November 2026)

The selector's bits stay live, for the classical-memory count, until the arms decide, as a guard's do (`review_r5.cases`, `rv_record_case_liveness`: a record case had counted fewer bits than the guard pair it replaces).
