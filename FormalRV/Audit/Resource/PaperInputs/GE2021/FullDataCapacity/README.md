# Full GE2021 source: necessary data-capacity failure

This is a historical necessary-capacity test of the dense resident-data layout. It diagnoses that implementation, not the paper's optimized layout or a later candidate.

[Current GE2021 findings](../../../../GidneyEkera2021/Resource/README.md) · [Input history](../README.md)

<details>
<summary>Recorded experiment and reproduction details</summary>

**The current implementation cannot fit the fixed 20,000,000-qubit machine at
the selected RSA-2048 workload scale under its dense resident-data layout.**
The source requires at least **25,967,709 physical data qubits**, before any
ancillas, magic outputs or factory workspace. This necessary data requirement
alone is **1.29838545 times** the fixed machine capacity.

This is a failure of the repository implementation/layout. It does not refute
the paper's algorithm or establish its actual optimized resource requirements.
There is no full-program runtime or peak upper bound in this report.

Reproduce from the repository root:

```sh
dune build --root compiler ./bin/qec_data_probe.exe
compiler/_build/default/bin/qec_data_probe.exe FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/program.qec FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/input.machine FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/parameters.witness --path gModExpIdealLoaded,gMultiplicationRwLoaded,gMultiplyAddRwLoaded,gLaRwAtLoaded,copyWindowTo
```

The probe prints `RESOURCE_VIOLATION` with `initial_data_qubits_required_at_least`
25967709 and exits with status 2. `program.qec` here is the generated input: **all 35
gadgets and the entire program**, lowered for this experiment from
`FormalRV/Audit/GidneyEkera2021/GE2021.prog` and its transitive `use` sources
through a fresh temporary OCaml QPPM candidate, using Surface [[729,1,27]].
No distance-3 program is relabeled. `parameters.witness` contains the partial
resource witness derived from the original Library estimator; `input.machine`
preserves the fixed machine values. The stale canonical QPPM snapshot was not used.

## Human-checkable calculation

The native checker parses the actual QEC and verifies this unconditional path:

```text
program → gModExpIdealLoaded → gMultiplicationRwLoaded
        → gMultiplyAddRwLoaded → gLaRwAtLoaded → copyWindowTo
```

At the selected paper scale, the padded register has 2,124 bits and multiplication
windows have five bits: `numWinMul = ceil(2124/5) = 425`. Both address windows have
width five. The source uses a different address zone for each window, with stride

```text
2*(5+5) + 2^5 + 2^5 = 84 logical blocks.
```

The last iteration of the copy at window 424 touches the actual operand
`LogicData[addrZone + 35620][0]`: `424*84 + 4 = 35620`. Since `addrZone` is a natural
number, a successful execution in the current dense data-register model needs
at least 35,621 resident logical blocks. The physical requirement is therefore

```text
(424*84 + 4 + 1) * 729 = 25,967,709 qubits > 20,000,000.
```

The calculation deliberately omits other nonnegative offsets and resources.
It does not depend on gate scheduling, service bandwidth assumptions or a guessed
factory contract. A sparse/recycled data-layout transformation would change the
implementation and needs separate justification; it is not performed here.

## What this check establishes

`qec_data_probe` follows a supplied call path in the parsed source, substitutes
actual arguments and selects a real last iteration of each nonempty loop. It
does not assume any measurement guard is true. Unknown natural terms contribute
zero to the necessary index bound. The full source's family/global-capacity
conventions are checked before tracing. The path is evidence read from the
source, not a manually asserted resource contract.

Seven controls, each the same command with one machine or witness value changed or a
longer `--path`, cover capacity immediately below/at/above the necessary bound,
a single-window arithmetic control, a zero-trip loop, a negative witness and an
unreachable call path. At or above the bound the status is only `PREFLIGHT_ONLY`;
the tool never claims full admission from this necessary condition.

This is a **compiler-based QEC preflight**, separate from the independent OCaml
SysProg VM. It does not validate source semantic preconditions, finish QEC-to-
SysProg compilation, execute the full program, or establish a full-paper timing
comparison. The positive scaled-readout VM result remains in `../ResourceScale`.

</details>
