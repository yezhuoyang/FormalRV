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

`SystemSelectors.encode_keys` proves that the emitted arithmetic denotes the original key list
for every natural base and count. The proof uses the existing SysProg `RecordBand.lenOf` and
protocol footprint. Simplification performed by the OCaml expression printer is additionally
tested on 2,048 endpoint cases; a universal theorem about that entire OCaml simplifier is not
claimed here.

## Source-linked guarantees

The QEC fixture guards a physical X frame with the conjunction of two separate XOR bands:
`c[0,n)` and `c[base,base+count)`. `Source.lean` exports the exact QEC body passed to R2;
`Artifact.lean` independently parses its emitted SysProg text. `Proofs.all_parameter_selectors`
proves that their grouped record footprints agree for every parameter environment, without
enumerating parameter values. The source AST/text association remains an exporter trust boundary.

The reusable `SystemSelectors` checker preserves group boundaries and register namespaces,
requires a supplied entry seam for `seam`, and connects accepted selectors to the actual
`SystemInstrument` guard predicate and entry snapshot. Body correctness, record initialization,
decode readiness, machine admission and compiler context/SSA induction remain separate obligations.
The small controls reject namespace changes, flattened grouping, missing seams and the old empty
band encoding. A wrong body cannot be certified from selector agreement alone.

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

From the repository root, regenerate the hash-linked audit with:

```text
python -X utf8 scripts/vm_audits/audit_selector_transport.py FormalRV/Examples/SelectorTransport/VM_AUDIT.json
```

The audit records failed resource admission explicitly. These results close this selector
transport defect, not universal QEC→SysProg quantum correctness or compiler SSA preservation.

Validation at this checkpoint: 14 clean-gated Lean results, the complete OCaml test suite,
2,048 endpoint cases, 1,500 independent quantum/record configurations, and all 294 VM tests pass.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.SelectorTransport.Proofs
python -m unittest ftq_vm.test_selector_transport
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
