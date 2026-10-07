# Extraction with an explicit resource contract

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A stabilizer list specifies what to measure; it does not specify the workspace,
flag records, services, or retries of a fault-tolerant implementation. This example
makes those extra costs explicit in an illustrative extraction contract.

The saved `Direct.qec` and `Direct.sysprog` use the opt-in contracted-extraction
compiler path. For the signed Steane declaration, the contract assumes **eight
workspace qubits and seven records per round**. The seventh record may represent
a protocol flag, but the resource contract does not prove its quantum meaning,
decoder, fault tolerance, or retry policy.

## Read the cost by hand

At two rounds, this conservative schedule reserves distinct workspace per round:

| Quantity | Recorded requirement |
|---|---:|
| Physical peak | 7 data + 2 × 8 workspace = **23 qubits** |
| Records delivered to decoding | 2 × 7 = **14 bits** |
| Extraction window | 256 ns, above the contract minimum of 200 ns |
| Allocation / decoding | 20 ns / 40 ns |
| Final release | **316 ns** |
| Gate / factory / decoder capacity | 3 / 1 / 3 |
| Classical / routing / ancilla bandwidth | 350 bits/us / 5 qubits/us / 800 qubits/us |

The contract's internal service reservations are additional to printed allocation,
record traffic, and the primitive decoder reservation. Workspace remains live
until explicit release. Resource admission would establish, for every time $`t`$,

```math
Q(t)\le 23,\qquad D_a(t)\le C_a\quad\text{for each modeled service }a.
```

It would not establish that a noisy extraction implements the intended syndrome
instrument. That needs a separate implementation and semantic proof.

## Current evidence and reproduction

[AddressedSource.lean](AddressedSource.lean) and
[MaintenanceSource.lean](MaintenanceSource.lean) are exported source/target AST
**definitions**, not compilation certificates. The earlier `DirectSource.lean`
and local audit modules are absent. Accordingly, the table above is a saved
contract calculation, not a claim of a currently checked whole-file Lean proof.
The saved `AddressedLimited.sysprog` additionally exercises decoder transfer time:
21 bits at 500 bits/us need 42 ns, followed by 40 ns computation.

The [compiler regression](../../../compiler/test/contracted_extraction.ml) checks
the direct contract path. To export a fresh comparison from `compiler/`:

```powershell
New-Item -ItemType Directory -Force _scratch/extraction-review | Out-Null
dune exec test/contracted_extraction.exe -- --export _scratch/extraction-review
```

Generated Lean source still needs a separate proof consumer. This component is
an accounting example, not a complete paper implementation.
