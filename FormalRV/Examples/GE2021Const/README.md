# GE2021 constant preparation: complete component resource certificate

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This directory compiles and certifies the actual `cPrepConst` gadget from the GE2021 paper
input. The source body, scalar formals and declared totals are copied exactly by
`compiler/test/ge2021_component.ml`; only the enclosing family extents are specialized to a
standalone caller. The copied code is checked as the distance-27 surface code.

The witness is `addBase=0, cst=5, n=3, dataBlocks=3`. The machine is copied unchanged from
`Audit/SystemPaperInputs/components/GE2021Surface27/input.machine`. Its parameters have explicit
units. The `.sysprog` contains the machine, the gadget resource contract, and the program's
upper and lower bounds. The three original loop nodes remain in the source.

| Bound at this witness | Qubits | Time |
| --- | ---: | ---: |
| Concrete admitted schedule | 2,187 | 120 ns |
| Necessary for every admitted retiming/reordering of its instructions | 2,187 | 40 ns |

The manual calculation is small: three data blocks occupy `3 * 27 * 27 = 2,187` physical
qubits. Constant 5 has binary digits 101. Two frame instructions each touch 27 distinct data
sites, at 0 ns and 80 ns; the last finishes at 120 ns. The local call borrows 54 sites and
creates no private allocation. All existing service demands are zero for these frame updates;
their positive time is still charged. Each admitted execution must contain a 40-ns instruction.
The 120-ns schedule is not claimed optimal; unused time in its loop schedule is not a lower bound.

`Resource.lean` constructs the canonical full VM resource certificate for this finite witness:
source completion, exclusive call ownership, scoped resource interpretation, opaque caller
memory, physical lifetimes, protocol, SSA, returned allocations, all machine service capacities,
and the written upper bound. `every_schedule` proves the independent lower bounds; `realized`
shows the actual admitted schedule belongs to that candidate class, avoiding an empty-class
claim. This is a system resource result, not a quantum semantic theorem or a complete Shor proof.

The proof changes are reusable:

- `UniformCallSpecifications` checks that each reached call interprets its symbolic contract in
  its actual argument scope. A mismatched local parameter is rejected. Call-free leaf loops are
  checked structurally without enumerating their trip count.
- `ClosedCallMemoryOne` proves the exact caller-memory peak for a closed call and an arbitrary
  data-register width. Its large-width test reuses the same theorem at `10^18` with 11 proof nodes.
- `LifetimeSelectionReturn` recovers the exact ordered canonical ledger from local lifetime
  proofs. Here one 54-qubit local block retains 2,133 unrelated live qubits without rechecking
  them against each primitive instruction.

The finite certificate still materializes this witness's two physical frame instructions. It
does not establish a uniformly quantified resource theorem for arbitrary `n`, and it is not a
replacement for the existing symbolic call/loop composition needed by complete paper programs.

The resource VM does not validate this listing as printed. From the repository root,

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Const/cPrepConst.sysprog --json --validate-resources
```

refuses it with `GADGET_BUDGET`: the VM charges `cPrepConst` the address range of the data
qubits it touches, 2,161 qubits (`data[0]` to `data[2160]`), against the 81 (`n * 27`) that its
contract declares. The Lean certificate counts the 54 sites that the two frame instructions
touch, and the Python VM (`python -m ftq_vm run-sysprog`) admits the listing at 2,187 qubits
and 120 ns. The admitted schedule of the table is a Lean result, not a verdict of the
resource VM.
`CertificateRegression.lean` separately rechecks repeated calls, concurrent extraction and
primitive admission through the updated automatic command.

The next paper component, `readout`, now compiles its atomic 19,656-bit decode with a parametric
input-service interval. On the unchanged machine the transfer takes 102,375 ns, followed by
12,000 ns compute. Bounded routing and shared extraction now admit the full readout witness
in the resource VM. See `../GE2021Readout/README.md`, `../RoutingLadder` and `../SizedDecode`
for the integrated checks. The full readout Lean resource certificate is still open.

Complete paper resource certificates remain **0/3**.

## Check this example

The local [Resource.lean](Resource.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GE2021Const.Resource
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
