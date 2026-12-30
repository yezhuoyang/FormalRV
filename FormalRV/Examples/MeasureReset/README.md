# MeasureReset: one qubit measured and reset, through every layer

[FormalRV](../../../README.md) · [All examples](../README.md) · [Quantum primer](../Primer/README.md) · [Compiler](../../../compiler/README.md) · [VM](../../../ftq_vm/README.md)

The shortest complete path through FormalRV: measure a qubit into a record, then apply `X` when the record
is 1, so the qubit ends in `|0⟩`. [`reset.prog`](reset.prog) is the Primer's `mz` gadget at `q0 = 0`,
`cb = 0`, with a basis-state specification. The compiler lowers it to logical measurements, to lattice
surgery on one Surface `[[9,1,3]]` block, and to a timed listing on the test machine
[`reset.machine`](reset.machine); the resource VM validates that listing at **18 physical qubits and
36,875 ns**.

| File | What it is |
|---|---|
| [`reset.prog`](reset.prog) | The source program and its specification (authored) |
| [`reset.machine`](reset.machine) | The test machine: capacities, latencies and the factory contract |
| [`empty.inputs`](empty.inputs) | The parameter point (the program has no parameters) |
| [`Proof.lean`](Proof.lean) | The triple of the command in the density semantics, in the Hoare notation |
| [`Row.lean`](Row.lean) | The `resource` line of `reset.prog` is what the program costs |

The generated stages are not stored here: the commands below write them to `compiler/_scratch/reset/`.
The animation at the top of the [root README](../../../README.md) shows each stage beside its drawing, and the
[Compiler Explorer](https://formalrv.org/explore/) steps through every pass.

## The four layers

**`.prog`.** `measure 0 ↦ c[0]` then `when c[0]: X(0)`. For a basis input `|b⟩` the record reads `b` with
probability 1 and the qubit ends in `|0⟩`; the cost row is one Clifford and one measurement.

**`.qppm`.** `measure Z q[0] -> c[1+0]` and `when c[1+0]: frame X q[0]`: the correction becomes a Pauli-frame
update, recorded rather than applied as a gate.

**`.qec`.** One Surface `[[9,1,3]]` block. The measurement of `Z̄ = Z₀Z₁Z₂` is lattice surgery: an ancilla
prepared in `|+⟩`, `merge` (checks `Z̄·X_a` and `X_a`), three rounds of `extract`, two `decode`s, `split`,
and `frame on c[4,6) X̄` with `X̄ = X₀X₃X₆`.

**`.sysprog`.** 103 lines: three merged-check rounds (`H`, `route`, `CZ`, `CNOT`, `measure`), three calls of
the generated `surfaceRound`, two decoder jobs of 10 µs, and a final `pauli_frame_update` at 36,850 ns.
The peak is 9 data qubits, 1 seam ancilla and the 8 check ancillas of a surface round.

## What checks it

| Layer | Evidence | Scope |
|---|---|---|
| density semantics | `reset_lands_in_zero`, `set_lands_in_one` ([`Proof.lean`](Proof.lean)) | The command `if measure q then X q else skip end` ends with wire `q` in `\|0⟩` from every state, and followed by `X q` in `\|1⟩`. A statement about the command of the density semantics, not about a compiled stage. |
| `.prog` | `reset_row`, `reset_layers` ([`Row.lean`](Row.lean)); `mz_correct` ([Primer proof](../Primer/Proof/LadderAndReleaseRows.lean)), `mz_specCostOK` ([Primer resource](../Primer/Resource.lean)) | The `mz` gadget with symbolic `q0`, `cb`: its `ensures` and its cost row. Its `outcomes` clause is not proved (the proof file records why). This file's own specification has no separate Lean binding. |
| `.prog` → `.qppm` | `artifact_is_compilation`, `mz_transport`, `mz_ppmSpecSat_at_cb_succ` ([Primer](../Primer/README.md)) | The stored `mz.qppm` is the verified compiler's output and meets its `ensures`. |
| `.qppm` → `.qec` | `surgeryBlock_measures` ([`SurgeryTemplate.lean`](../../Compile/Passes/SurgeryTemplate.lean)); the compiler's surgery certificate (`commuting=proved`) | The eight-statement surgery block is the projective measurement of `Z̄`, ideally and in the codespace. The merged code's distance is not claimed. |
| `.sysprog` | The OCaml resource VM: `RESOURCE_VALIDATED` | Qubits, time and service capacities of the printed schedule; not quantum meaning. |

## Reproduce

From the repository root, with OCaml (`eval $(opam env)`), the compiler built
(`cd compiler && dune build bin/prepare_qppm.exe bin/prepare_qec.exe bin/qec_sys_staged.exe`), the VM built
(`dune build --root ftq_vm/ocaml`) and the Lean normaliser built (`lake build nexpr_canon`):

```sh
mkdir -p compiler/_scratch/reset
compiler/_build/default/bin/prepare_qppm.exe --source FormalRV/Examples/MeasureReset/reset.prog \
  -o compiler/_scratch/reset/reset.qppm
compiler/_build/default/bin/prepare_qec.exe compiler/_scratch/reset/reset.qppm --code surface --distance 3 \
  -o compiler/_scratch/reset/reset.qec
compiler/_build/default/bin/qec_sys_staged.exe compiler/_scratch/reset/reset.qec \
  --machine FormalRV/Examples/MeasureReset/reset.machine --opt derive-contracts,region-qubits \
  --maintenance explicit --point FormalRV/Examples/MeasureReset/empty.inputs \
  -o compiler/_scratch/reset/reset.sysprog
ftq_vm/ocaml/_build/default/resource_vm.exe compiler/_scratch/reset/reset.sysprog --json --validate-resources
```

Expected: `"status":"RESOURCE_VALIDATED"`, `"peak_qubits_upper_bound":18`, `"runtime_upper_bound_ns":36875`,
2 decoders reserved and 219 dynamic instructions. The Lean side:

```sh
lake build FormalRV.Examples.Primer.Proof FormalRV.Examples.Primer.Resource \
  FormalRV.Examples.Primer.MzCompilerCertificate FormalRV.Examples.Primer.MzPPMSpecSat \
  FormalRV.Compile.Passes.SurgeryTemplate
```

Delete `compiler/_scratch/reset/` afterwards.
