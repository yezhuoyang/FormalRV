# VM rule 5 (draft): one check basis

[Documentation guide](../README.md) · [Frame table and factory supply](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

Installed on the owner's approval (CainXu2026 F22, 2 November 2026), in the same VM edit as rules 3b, 4, 4b and the record case. Opt-in by `check_bases: 1 total`; no stored row uses it.

## The model

CainXu2026 counts one basis of check qubits: one ancilla set measures a CSS code's X checks in one round and its Z checks in the next, so a full syndrome takes two rounds (the guide's CX26 F22). The staged compiler states it when the machine file declares `check_bases: 1 total` in `spec inputs.maintenance`. A code without phases whose checks are all X-type, then all Z-type (LP24: 1,911 and 1,911), gets two check phases, `x` and `z`, each of period 1 (`Code.with_basis_phases`). Its maintenance contracts are then:

- `spec maintenance`: the X round, its `measure_qubits` the X checks, and `check_bases: 1 total`;
- `spec maintenance.z`: the Z round, its `period` the full syndrome (the X round plus its own).

## The rule

`check_bases: 1 total` on the base `spec maintenance` of a code with exactly one phase means that the base's rounds and the phase's alternate on one set of measure qubits. The VM then:

- holds, per block, the larger of the two `measure_qubits`, not their sum;
- charges, per block, the larger of the two rounds' loads for gates, decoders, classical data, ancilla and routing bandwidth, not their sum;
- requires the phase's `period` to be at least the base's round plus its own;
- refuses `check_bases` other than 1 or 2, `check_bases: 1` on a code with no phase or with more than one, and the field on a phase contract.

`check_bases: 2`, or no field, is today's rule.

## Soundness

At any instant a block runs at most one of its two rounds, because they alternate. Each round's body is checked against its own contract as today: its private peak is at most its `measure_qubits`, and its measured services at most its declared loads. So at any instant the block uses at most the larger pool and the larger load. The syndrome bits stay the sum of both rounds (`mc_bits`), so a full syndrome's history and decoding are charged in full. The base's decode cadence is still read over the base's own round, shorter than the full syndrome, which is conservative.

What the VM does not check: that the machine's maintenance controller does alternate the two rounds. That is the machine's model input. Like the other model inputs of a maintenance contract, it is restated in the machine file's `spec inputs.maintenance` and pinned there under `--require-specs`.

## Cases

`ftq_vm/ocaml/test/cases/one_basis.cases`, 9 cases:
- the shared pool (12 qubits against 16);
- the control without the field (16);
- `check_bases: 2` as without the field;
- a phase period shorter than the full syndrome;
- a code with no phase;
- a code with two phases;
- a value other than 1 or 2;
- the field on a phase contract.

With the draft, the VM suite gives 3,554 rows and cases and 0 failures.

## Measured (draft VM, not a figure)

CainXu2026's `cuccaroMAJ(0, 1, 2)` at the paper point, base recipe, with `zone-to-use`, on `Resource/System/Closure_one_basis/CainXu2026.machine`: `RESOURCE_VALIDATED`, 1,000.847 ms, 149,261 qubits. On the committed machine the same piece takes 1,000.847 ms and 185,570 qubits. The X round takes 791 µs and the Z round 781 µs, against 951 µs for both bases in one round, so a full syndrome takes 1,572 µs.

## After the second independent review (2 November 2026)

- **Decoders for both streams.** A block reserves the decoders of both contracts, their sum, not the larger: a base batch's decode runs on while the phase's round and its decode follow (`rv2_one_basis_decoders`: 4 blocks need 8 decoders, as with two bases).
- **One batch size, the combined stream.** Both contracts batch the same r rounds, and job_base(r) + job_phase(r) <= (k_base + k_phase) x r x P, P the phase's period, the full syndrome. (Each contract's own check, the base's against its own round, already implies it.)
- **Rounds counted per full syndrome.** With one set of measure qubits a block completes one base round per period P, so `block_rounds` (and `block_rounds@<Code>`) count the base's rounds at P, as `block_rounds.<phase>` counts the phase's: 10 X and 9 Z rounds in 10.1 µs would need 10.9 µs (`rv2_one_basis_rounds`).
