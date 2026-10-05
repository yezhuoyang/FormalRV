# Scheduled quantum operations and explicit release

This increment proves reusable channel-level scheduling rules and the actual optimized
seven-operation seam-check slice of `split1000.sysprog`. It does not establish universal
QEC-to-SysProg correctness or the complete surgery instrument.

## Canonical rules

* `QParamSpec/Hoare/KrausCommutation.lean` reuses `krausApply`. Pairwise matrix commutation
  gives commutation of arbitrary finite Kraus families, including nonunitary resets and
  individual retained measurement outcomes. No clean, separable, or normalized input is assumed.
* `Compile/SystemPrimitiveChannels.lean` connects the existing phase-correct controlled
  X/Y/Z dictionary to arbitrary local matrices on another wire. It uses the existing explicit
  conversion between physical coordinates and circuit padding. Both the complete existing
  reset channel and each placed physical reset Kraus term satisfy the rule.
* `QParamSpecSys/ChannelSchedule.lean` specializes the existing instruction-ID permutation
  theorem. Only inverted pairs need commute. Existing named-order admission reduces those
  obligations to disjoint actual qubit and record footprints. Quantifying the rule over an
  outcome assignment preserves each joint branch density, including its probability.
* `Compile/SystemReleaseChannels.lean` uses the existing rectangular Kraus representation and
  `discardRight`. Releasing a disjoint port is partial trace. A tensor-local gadget can cross
  that release, even if its own output dimension differs from its input dimension. The proof
  retains the exact permutation of discarded indices. Locality survives child composition;
  `release_composed` uses child contracts without expanding their Kraus lists.

These rules do not replace resource admission. Allocation, release time, route readiness,
record dependencies, all bandwidths, and service capacities remain checked by the existing
whole-program certificate. A caller must still connect each quantum operator or gadget
contract to its source and actual emitted instruction. Tensor separation cannot be inferred
merely from spare machine capacity.

## Actual compiled slice

`Channels.lean` selects occurrence IDs `[3,6,7,9,5,10,11]` from the imported actual artifact
and checks that they are exactly two complete seam-check bodies, including both measurement
destinations. Existing arena resolution verifies both controlled-gate operands and the
single-qubit coordinates. The scheduled IDs are `[3,5,6,7,9,10,11]`.

The second check's H moves before the first check's CZ, CNOT, and X measurement. Those are
the only three inversions. Their local proofs imply equality of every joint `(c[0],c[1])`
branch on an arbitrary seven-coordinate matrix, including an untouched reference. The
proof never expands a 128-by-128 matrix. Seven coordinates describe the static mathematical
arena, including nonconcurrent workspace and a reference; the physical resource peak is five.

`ChannelControls.lean` proves a useful counterexample: X commutes with an outcome-averaged
Z measurement, but fails to commute with its retained zero branch even on `|0><0|`.
Consequently an averaged-channel-only scheduling proof would be insufficient. It also
instantiates disjoint reset commutation for every controlled Pauli kind.

The independent `ftq_vm/test_channel_schedule.py` checks the actual slice on a dense complex
entangled input for all three machines. It compares all four retained syndrome branches and
their total probability, rejects an intentionally wrong shared-wire swap, checks resets
against CNOT/CZ/CY, and checks release across a local reset/readout gadget. The release test
actually removes the discarded coordinate. These floating-point tests are not Lean premises.

| Machine profile | VM peak | VM finish |
|---|---:|---:|
| split1000 | 5 qubits | 7,700 ns |
| split2000 | 5 qubits | 12,700 ns |
| split_serial_decoder | 5 qubits | 14,300 ns |

`CHANNEL_AUDIT.json` records artifact hashes, whole-machine admission, slice occurrence IDs,
and each retained branch comparison. The previously established lower bounds and full resource
certificates remain unchanged.

## Validation and remaining boundary

The targeted Lean integration passes 4,189 jobs. All 34 new proof gates accept only standard
Lean axioms; there are no proof escapes. All 279 independent VM tests pass. Reproduce with:

```text
lake build FormalRV.Compile.SystemReleaseChannels FormalRV.Examples.SplitBinding.Channels FormalRV.Examples.SplitBinding.ChannelControls FormalRV.Examples.SplitBinding.split2000 FormalRV.Examples.SplitBinding.split_serial_decoder
python -m unittest discover -s ftq_vm -p "test_*.py"
python scripts/vm_audits/audit_channel_schedule.py FormalRV/Examples/SplitBinding/CHANNEL_AUDIT.json
```

Still required: automatic whole-trace assembly of these local witnesses; integration of
dimension-changing release with complete scheduled protocol execution; source-linked quantum
proofs for the remaining R2 branches; and universal compiler context/SSA induction. In
particular, the seven-operation slice excludes allocation, routing, decoding, final split,
and release. Their resource proofs are imported, but their combined scheduled quantum
execution is not claimed by the slice theorem. These explicit boundaries must remain visible
when composing a full program or paper resource theorem.
