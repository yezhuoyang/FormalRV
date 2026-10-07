# Cuccaro library and program specification

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`cuccaro.sysprog` contains 25 compiled gadget definitions. Its `spec program:` is
immediately above the final `program[...]` body. That body is intentionally `skip`:
the source, `FormalRV/Arithmetic/Cuccaro/cuccaro.prog`, defines a library and has no
program entry point. The `.qppm` has no entry point either; R1 represents that
absence as an explicit empty `.qec` program. R2 preserves it.

The program's resource budget therefore constrains only this empty body. It does
not certify running `ccAdder`, `ccModAddClean`, or every gadget in the file. Each
gadget has its own named resource specification. The current numeric budgets are
authored admission targets; their presence is not a resource proof.

To guard against accidental erasure, `compiler/test/program_completeness.ml` loads
the actual library and its `.machine` input, then compiles an in-memory entry point
calling `ccAdder(2, 0)` on five logical data wires. It checks that the call, compiled
adder body and nonzero symbolic span survive. The harness is a compiler regression,
not an authored standalone example or a Lean resource certificate.

From the repository root, with the OCaml toolchain available:

```powershell
Push-Location compiler
dune runtest
dune exec test/program_completeness.exe -- ../FormalRV/Examples
Pop-Location
python scripts/artifact_checks/check_sysprog_specs.py
lake env lean --run scripts/lean_checks/CheckExampleSysSpecs.lean
```

The corpus audit checks program and gadget erasure, retained call order, loop
bounds and guard counts without expanding witness loops. It distinguishes the
20 executable sources from the four libraries. It does not establish quantum
semantics, exact call arguments, all resource lifetimes, or universal compiler
correctness. Those require the separate semantic and resource certificates.
