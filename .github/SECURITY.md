# Security policy

[FormalRV](../README.md) · [Contributing](CONTRIBUTING.md) · [Verifier](../FormalRV/Verifier/README.md) · [Resource VM](../ftq_vm/README.md)

FormalRV's results are only as good as its checkers. A hole in one of them is treated as a security issue,
whether or not anyone could profit from it.

## What to report

- **The proof gate.** A declaration that `#verify_clean` accepts although its proof uses `sorry`, an axiom
  outside `propext`, `Classical.choice`, `Quot.sound`, or a compiled evaluation the kernel did not check.
- **The resource VM.** A `.sysprog` program that gets `RESOURCE_VALIDATED` although its schedule breaks a rule
  the VM states ([what a verdict establishes](../ftq_vm/README.md#what-a-verdict-establishes)): a service
  capacity exceeded, a qubit used by two operations at one time, an allocation without its release, a record
  read before it is ready, a gadget or the program over its declared budget. Also a reported qubit count or
  run time below what the schedule has.
- **The compilers and readers.** A compiled stage that passes its checks and does not mean what its source
  means; a specification that is read back differently from how it is printed.
- **A stated result.** A theorem whose statement does not say what the README or the paper says it does: a
  vacuous hypothesis, a definition that trivialises the claim, a number that no check produces.
- The usual kind: a script, workflow or generated page that runs untrusted input or leaks a credential.

## How to report

Use GitHub's private reporting: the **Security** tab of this repository, then **Report a vulnerability**. Give
the smallest program or Lean file that shows the problem, the command you ran, and the revision.

A report that is not sensitive (most soundness holes in a research artifact are not) may be an ordinary
issue; say there what is accepted and what should have been rejected.

## What happens next

The report is acknowledged, reproduced, and fixed with a regression test that fails before the fix: a dune
test for the VM or a compiler, a `#verify_rejects` line for the gate. If a published number depended on the
hole, the number is recomputed and the change is stated in the release notes.

## Supported versions

The `main` branch. Tagged releases are records of what a paper cited and are not patched.
