# Source-linked selector transport

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The actual QEC body, its rendered text and its SysProg output are exported together by
`compiler/test/selector_bands.ml`. It invokes the production `Rules2.compile` with the complete
machine input from `GuardedInstrument/branching.sysprog` and an explicit program resource spec.
The resource specification remains a proposed bound; guarded resource admission is pending.
There are no gadget declarations in this fixture.

## Bug and correction

QEC bands use half-open endpoints; SysProg uses inclusive natural-number endpoints. The old
printer translated `(base, count)` into `[base : base+count-1]`. At `base=count=0`, natural
subtraction made this `[0:0]`: it invented one input bit. A false empty parity could consequently
apply an X correction instead of skipping it.

`Sys_ast.band_endpoints` now prints `[base+(1-count) : base+count-1]`, using natural subtraction.
For every nonempty band the lower endpoint is unchanged. Empty bands have no keys, including
when both base and count are zero. Literal singleton spelling remains unchanged. Unknown symbolic
lengths can have longer lower-endpoint expressions; this is needed to preserve their zero case.

Simplification performed by the OCaml expression printer is tested on 2,048 endpoint cases.

## Source-linked guarantees

The QEC fixture guards a physical X frame with the conjunction of two separate XOR bands:
`c[0,n)` and `c[base,base+count)`. `Source.lean` exports the exact QEC body passed to R2.
The source AST/text association remains an exporter trust boundary.

## Independent checks

`ftq_vm/test_selector_transport.py` compares actual target execution to the source's half-open
bands for 1,500 parameter/record configurations on an entangled two-qubit input. Restoring the old
printed lower endpoint makes the quantum audit execute the wrong X correction. The ordinary VM
still rejects empty operands; only the separate ideal guard interpreter opts into empty-selector
semantics. Production guarded resource admission remains `UNSUPPORTED_CONTROL` until selector
read charging is implemented.

From the configured OCaml toolchain in `compiler`, regenerate the three exported files with:

```text
dune exec test/selector_bands.exe -- --export ../FormalRV/Examples/SelectorTransport ../FormalRV/Examples/GuardedInstrument/branching.sysprog
```

From the repository root, run the selector audit with:

```text
python3 -m unittest ftq_vm.test_selector_transport
```

These results close this selector
transport defect, not universal QEC→SysProg quantum correctness or compiler SSA preservation.

Validation at this checkpoint: the complete OCaml test suite,
2,048 endpoint cases, 1,500 independent quantum/record configurations, and all 294 VM tests pass.

## Check this example

From the repository root:

```sh
python3 -m unittest ftq_vm.test_selector_transport
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
