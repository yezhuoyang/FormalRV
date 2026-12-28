# GuardEmpty: a guard on an empty range of records

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The predicate `(xor c[0,n)) AND c[1]` is false at `n=0`, because the parity of no record is 0. The compiler must keep
that empty group in the predicate, and must not emit a transfer of zero records for it. It puts the transfer in a loop
that runs zero times or once:

```
@5000 ns  c[1] -> pauli_frame_update
for 0 <= rv_guard_read_present < 1 - (1 - n) every 0 ns:
  @5000 ns  c[1 - n:n - 1] -> pauli_frame_update
when c[1 - n:n - 1], c[1]:
  @6500 ns  c[2] -> decode_syndrome  rounds=1
```

Subtraction stops at 0, so the loop has no trip at `n=0` and one trip at `n>0`, and `c[1 - n:n - 1]` is the range from
`c[0]` to `c[n-1]`.

[`compiler/test/guard_empty_scope.ml`](../../../compiler/test/guard_empty_scope.ml) writes the listings, given an output
folder. It lowers the guard `Guard [c[0,n), c[1,2)] (Decode c[2,3))` with the compiler and puts three measurements and a
decoder call, written by hand, in front of it.

| Listing | Selector read | Parameter |
|---|---:|---|
| `n.sysprog` | 1,500 ns | `n` |
| `rv_guard_read_present.sysprog` | 500 ns | `rv_guard_read_present`, the name of the loop variable; the compiler renames its variable |

`NAME_skipped.sysprog` and `NAME_taken.sysprog` are the two paths of the guard, written without it.

## Resources

The three measurements take 1,000 ns each and the first decoder 2,000 ns, so the selector reads start at 5,000 ns. A
taken body adds a decoder call of 2,000 ns after the read. The three data qubits stay allocated: the peak is 3.

| Parameter `n` | Bits read | 500 ns read | 1,500 ns read |
|---:|---:|---:|---:|
| 0 | 1 | 2 bits/us | 1 bit/us |
| 1 | 2 | 4 bits/us | 2 bits/us |
| 2 | 3 | 6 bits/us | 3 bits/us |

| | 500 ns read | 1,500 ns read |
|---|---:|---:|
| Finish, body skipped | 5,500 ns | 6,500 ns |
| Finish, body taken | 7,500 ns | 8,500 ns |

At `n=2` the record `c[1]` is in both groups and is transferred twice. Each transfer is rounded up to whole bits/us on
its own, so the 1,500 ns machine reserves 1 + 2 = 3 bits/us where the joint payload would need 2.

## Check this example

```sh
dune runtest --root ftq_vm/ocaml                            # from the repository root
(cd compiler && dune build @test/runtest-guard_empty_scope)   # the lowering at n = 0, 1, 2, both paths
```

The cases of `ftq_vm/ocaml/test/cases/guard_empty_scope.cases` give the guarded listings the times 7,500 and 8,500 ns
and the rates above at `n=0` and `n=1`, and refuse a machine one bit/us below them (`CAPACITY_NOT_ADMITTED`). At the
stored witness `n=2` the resource VM refuses both guarded listings: the two groups of the `when` overlap in `c[1]`
(`DUPLICATE_OPERAND`). It validates the four listings of the single paths. The compiler reads overlapping groups one by
one, see [`GuardOverlap`](../GuardOverlap/README.md).

No Lean module checks the files of this folder.
