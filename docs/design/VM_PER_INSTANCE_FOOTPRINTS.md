# The `qubits` contract of a gadget and `--exact-footprints`

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [How the VM repeats a
summary](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md)

The field `qubits` of a gadget contract bounds the footprint of one called instance: the qubits the body
allocates at its peak plus the qubits it borrows from its caller. The resource VM often walks a gadget once
for a whole range of arguments, and then it does not see one instance. This document states which figure it
compares with the contract, and what the option `--exact-footprints` changes. The check is `apply_contract`
in [`resource_vm.ml`](../../ftq_vm/ocaml/resource_vm.ml).

## The default check

The VM compares the contract with the peak of the summary plus the sum of the sizes of its borrowed sites.
Where a site depends on a symbol (a loop index, a gadget parameter), two sites that coincide at some
argument are counted twice. A gadget that borrows block `b` and block `b + w` counts two blocks, also for
`w = 0`.

The sum is at least the footprint of every instance, so an accepted contract is a correct bound. A contract
that is tight for each instance can be refused (`GADGET_BUDGET`).

## The check under `--exact-footprints`

For a summary whose borrowed sites depend on symbols, outside walks that a caller can answer with another
walk:

1. The VM lists the symbols of the borrowed sites and the range of each.
2. If the ranges have at most 4,096 points together (`FORMALRV_VM_FOOTPRINT_POINTS`), it visits every point,
   places the sites there, and counts the qubits of their union.
3. It compares the contract with the peak of the summary plus the largest count.

If a symbol has no finite range, a site cannot be placed, or there are more points, the VM keeps the sum. A
walk with parameters or over a whole loop range is refused when two borrowed sites may coincide
(`FOOTPRINT_REGION`); the caller then walks the called instances, and each is measured.

**Why it is sound.** The visited points contain every called instance, because each symbol runs over its
whole range independently of the others. The peak is the largest over the region, and the size of a site
does not depend on a symbol. So the figure is at least the footprint of every instance, and at most the sum.

The contract is only compared, never charged: a caller reserves the measured peak of the callee and its
borrowed sites, with or without the option.

## What the report says

With `--require-specs` or `--report-contracts` the verdict lists `contracts`, one object per checked gadget.
`qubits` is the largest figure compared at called instances, and `qubits_region_bound` the largest one of
the other checks (a walk with parameters or over a whole range, or a sum under the option), or `null`. Under
`--exact-footprints` two fields follow:

- `qubits_check` is `per_instance` when every check of the gadget used the footprint of an instance, and
  `region_sum` when at least one used the sum.
- `qubits_checks` counts the checks of each kind:

| Kind | Meaning | Figure |
|---|---|---|
| `concrete` | no borrowed site depends on a symbol | per instance |
| `enumerated` | every point of the region was visited | per instance |
| `disjoint_sites` | a walk with parameters whose sites are apart at every point | per instance |
| `above_point_limit` | more points than the limit | sum |
| `symbol_without_range` | a symbol has no finite range | sum |
| `site_not_placed` | a site could not be placed at a point | sum |

## Limits

- The enumerated figure can exceed every real instance when two symbols are correlated in the program, or
  when the peak and the union are largest at different instances. The check is then stricter than needed.
- The option costs time: it gives up walks with parameters whose sites may coincide.
- The test suite runs the option on a few listings (`expected.tsv`, `neutral_cache.ml`). No test there
  covers each kind of the table.
