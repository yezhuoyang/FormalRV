# SelectorTransport: an empty range of records stays empty

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A guard applies an X correction if two parities are both 1. From `actual.qec`:

```
params  n, base, count
witness n=0, base=3, count=2

program[LogicData: 1, c: n + base + count, ancilla: 0] (Surface[1] LogicData, Surface[0] LogicalAncilla):
  when c[0,n), c[base,base + count):
    frame X[LogicData[0][0]]
```

A range in `.qec` excludes its end, `[0,n)`; a range in `.sysprog` includes it. The translation `c[0:n - 1]` is wrong at
`n = 0`: subtraction stops at 0, so it reads `c[0:0]`, one record instead of none. The compiler moves the lower end as
well:

```
when c[1 - n:n - 1], c[base + (1 - count):base + count - 1]:
  @0 ns  pauli_frame_update  X data[0]
```

| `n` | `c[1 - n:n - 1]` | Records |
|---:|---|---|
| 0 | `c[1:0]` | none |
| 1 | `c[0:0]` | `c[0]` |
| 3 | `c[0:2]` | `c[0]`, `c[1]`, `c[2]` |

The parity of no records is 0, so at `n = 0` the correction never runs.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-selector_bands)
python3 -m unittest ftq_vm.test_selector_transport
lake build FormalRV.Examples.SelectorTransport.Source
```

- `compiler/test/selector_bands.ml` compares the printed range with the original on 2,048 combinations of start and
  length.
- The Python test runs the compiled guard on 1,500 choices of `n`, `base`, `count` and record values, on a data qubit
  entangled with a second qubit, and compares the state with the source's meaning. With `c[0:n - 1]` the wrong X is
  applied.
- [`Source.lean`](Source.lean) holds the body of `actual.qec` as Lean data, written by the same program as the text. No
  theorem uses it.

The resource VM validates `actual.sysprog` with 1 qubit and 100 ns and counts the records, which no instruction writes,
in `protocol_findings`. No VM case reads the listing. The Python VM has no guards (`UNSUPPORTED_CONTROL`); the test uses
an interpreter of its own.

To write the three files again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/selectors
(cd compiler && dune exec test/selector_bands.exe -- --export _scratch/selectors ../FormalRV/Examples/GuardedInstrument/branching.sysprog)
```
