# Historical system-resource corpus

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This directory records an earlier resource-certificate corpus for the Pauli and
QPPM examples. Its instance proof files have been retired, and `All.lean` is empty.
**It is not a current proof entry point.** The older build drivers and scratch
validation logs described by this directory's handoff do not restore those proofs.

The useful idea remains simple: an accepted schedule must satisfy a bound at
every point, rather than just finish under a deadline. If operation $`i`$ reserves
$`d_{i,a}`$ units of service $`a`$ during $`[s_i,e_i)`$, let $`A(t)`$ contain
those reservations that have started but not yet finished. For every time and
service, check

```math
\sum_{i\in A(t)} d_{i,a}\le C_a.
```

Physical occupancy must also fit at every time:

```math
Q(t)\le Q_{\max}.
```

For example, four sequential 25 ns Pauli gates take 100 ns; this feasible schedule
does not prove that 100 ns is a minimum. A same-instruction lower bound may be
looser, and needs a separate argument.

For current examples, start with the [Primer resource proof](../Primer/Resource.lean)
or [PaperExtraction](../PaperExtraction/README.md). The shared
[resource-certificate command](../../QParamSpecSys/Commands/ResourceCertificateCommand.lean)
constructs kernel-checked resource obligations; the independent
[VM](../../../ftq_vm/README.md) checks its own executable resource model.
Neither resource conclusion alone proves algorithm semantics, decoder correctness,
code distance, or factory fidelity.

[The saved handoff](PROOF_AGENT_HANDOFF.md) is historical design context and contains
retired names and old validation counts. Consult the linked current guides before
using any of its commands or claims.
