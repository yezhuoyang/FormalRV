# Source-bound split and decoder-sensitive schedules

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These three files are actual `Rules2.compile` outputs of the same complete canonical
ZZ-code measurement protocol. Each has explicit machine, gadget, and program contracts.
The program budget is the independently authored 5 qubits / 30,000 ns obligation.

## Source defect and admission rule

The old `Split _site` branch discarded the explicit merge name and returned operands.
A split naming `Other` consumed the carrier belonging to `Seam`. Its physical resource
trace alone could not reveal the wrong source object.

`qec_split_binding.ml` now checks the source name and exact operand list against the
active merge before closing it. Factor family, block, logical index, Pauli axis, list
multiplicity, and allocation origin all remain significant. This is the same exact
return contract already required by `TranslationValidation.Protocol.Valid`; it does
not attempt arithmetic-alias or Pauli-product equivalence at the ownership boundary.
The implicit split used by the standalone circuit API still requires a live carrier.

## Three machines and manual timing

| Case | Preparation latency | Decoder latency | Decoders | Scheduled finish | Peak qubits |
|---|---:|---:|---:|---:|---:|
| split1000 | 1,000 ns | 2,000 ns | 1 | 7,700 ns | 5 |
| split2000 | 2,000 ns | 5,000 ns | 2 | 12,700 ns | 5 |
| split_serial_decoder | 2,000 ns | 5,000 ns | 1 | 14,300 ns | 5 |

All other machine fields agree. The last two cases isolate decoder count.

At time zero the carrier and two check qubits are prepared together, alongside the two
data qubits: peak 5. With preparation latency R, the first H runs at R, the next at
R+100, and the first route at R+200. The next check's H overlaps that route. The first
controlled ladder ends at R+1,100; the second route occupies R+1,100 to R+1,600 and its
CNOT ends at R+1,800. The final two measurements run together until R+2,300, consuming
4 bits/us. Explicit releases follow at R+2,300.

The parent extraction call starts at R+2,300 and lasts R+1,400, ending at 2R+3,700.
The outcome decoder starts at R+2,300. The syndrome decoder is ready at 2R+3,700.
With two decoder slots it starts immediately. With one slot it starts at the maximum
of that readiness time and the outcome decoder's completion. Adding its decoder latency
gives 7,700 / 12,700 / 14,300 ns. The last case must wait 1,600 ns for the occupied slot.

The compiler has moved the destructive split before the parent extraction and decoders;
it does not wait unnecessarily for unrelated classical work. The independent quantum
audit tests that actual chronological order, including interleaved check preparation.
A complete kernel proof of this instruction reordering is still a separate obligation.

## Independent tests

`ftq_vm/test_split_binding.py` checks all resource/service observations and a quantum comparison
using `( |00>|0_ref> + |11>|1_ref> ) / sqrt(2)`. The ideal simulator executes the actual
scheduled gates, measurement branches and partial traces at explicit releases. The
retained XOR outcome implements logical Z measurement on that encoded entangled input.
This floating-point audit is independent evidence, never a Lean premise or a fault model.

Controls reject too few decoders, insufficient qubits, routing bandwidth, or classical
bandwidth. A CZ-to-CNOT mutation still passes resource admission but fails the quantum
audit by creating a nonzero code syndrome. Compiler tests reject wrong names, altered
factor fields, missing/duplicate yields, missing bindings, and repeated split.

Reproduce from the repository root, with the OCaml toolchain on PATH:

```text
cd compiler
dune exec --build-dir _build_system_contracts test/split_binding.exe -- ../FormalRV/Examples/SplitBinding
cd ..
python3 -m unittest ftq_vm.test_split_binding
dune runtest --root ftq_vm/ocaml
```

Universal R2 branch/context induction, general call/loop integration, and full scheduled
quantum interleaving remain open.

Validation: the full OCaml suite and all 274 independent VM tests pass.

The subsequent [channel proof increment](CHANNEL_PROOFS.md) adds generic reset/release
composition rules and audits the slice under all three machine profiles. It brings the
independent VM suite to 279 tests.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_split_binding
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
