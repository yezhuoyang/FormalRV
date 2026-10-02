# Contract-backed extraction resource example

`Direct.qec` and `Direct.sysprog` are emitted by the opt-in OCaml API
`Contracted_extraction.compile`; `DirectSource.lean` reflects its actual source and supplied
contract. Regenerate with `compiler/test/contracted_extraction.exe --export <this-folder>`.
`scripts/ReviewQecExamples.ps1` checks freshness and builds `Audit.lean`.

**This is an illustrative resource contract, not an implemented or proved FT protocol.**
The assumptions reserve eight ancillas and seven records per round for the exact signed
Steane declaration. The seventh record can represent a protocol flag; its meaning and
decoder, the implementation, fault model, distance guarantee, and any bounded retry policy
must be supplied by a real protocol before making an FT claim. No random retry is free.

The emitted program remains parametric in `r`. The checked example point is `r = 2`:

| Quantity | Checked requirement |
| --- | --- |
| Physical peak | 7 data + 16 simultaneously reserved workspace = 23 qubits |
| Syndrome records | 14, all passed to the decoder |
| Extraction window | 256 ns; contract minimum is 200 ns |
| Allocation / decode | 20 ns / 40 ns; final release at 316 ns |
| Gate / factory / decoder capacities | 3 / 1 / 3 |
| Classical / routing / ancilla rates | 350 bits/us / 5 qubits/us / 800 qubits/us |

Each of the six service fields is mandatory. They are **additional internal instantaneous
reservations**: outer allocation resets, printed record traffic, and the existing primitive's
one decoder reservation are charged separately. All reserved workspace is explicitly
allocated, held by extraction, and released after decode. This conservative first path
allocates separate workspace for every round; it does not claim optimized reuse.

Lean checks the complete printed QEC source, the parsed system artifact, its header,
parameter point, register limits, exact four-operation interface, lifetimes, records and
service supply. The QEC format has no separate syndrome-total header, so source binding
uses the checked renderer; the explicit syndrome bands carry the required count.
The generic peak/service theorems use the existing resource interpreters. They apply at
every accepted environment; the fixture does not prove admission for every value of `r`.

The ordinary `Rules2.compile` path and strict primitive certificate remain separate. The
latter still rejects opaque extraction without this contract admission. The opt-in API
currently refuses source forms beyond one direct extraction followed by decode. Surgery,
rotation still need contract integration. The production integrations below cover implicit
maintenance and explicit parent extraction.

## Production maintenance integration

`Rules2.compile ~maintenance_contract` now selects the shared contract for all calls to
`maintain_block`: idle data, live encoded blocks/families, Y+ preparation maintenance and
restoration after reusable data readout. It remains opt-in. Contract types/validation live
in `Extraction_contract`, shared with the direct-extraction API. The existing last-use pass
releases each job's workspace; complete record bands go to a matching decoder.

`Maintenance.qppm` measures Z on block 0 in a three-block program. Its actual R1/R2 output
maintains idle blocks 1 and 2 through a retained loop. Each job reserves 24 workspace qubits
and 21 records. Quantum and record allocation strides are now independent: the old single
check-count stride would overlap jobs when a protocol adds workspace or flag records.
The artifact retains its concrete surgery and addressed parent extraction. Those operations
are not asserted fault tolerant by selecting a maintenance contract.

The whole-file certificate establishes a 52-qubit peak and a return to 21 live data qubits.
Its required service capacities are 3 gates, 1 factory, 3 decoders, 525 classical bits/us,
385 routed qubits/us and 1200 prepared ancilla qubits/us. These are bounds for this schedule
under the illustrative internal-service assumptions, not hardware or FT guarantees.

`ContractedMaintenance` checks mixed traces with the existing lifetime, record and machine
interpreters, and charges both internal extraction and factory service reservations.
`MaintenanceAudit` checks the actual source text, declared code, complete system file and
both idle blocks' disjoint workspace/record bands. It is a finite example and a resource
certificate, not a general proof of QPPM-to-system structural coverage.

Current limitation: contracted maintenance requires a literal round count satisfying the
contract; symbolic rounds are refused until a domain proof is supplied. Surrounding loops,
calls, register addresses and allocation bands remain parametric. Surgery connection checks
and rotations still need separate integration and verification.

## Production addressed extraction

`Rules2.compile ~extraction_contract` selects one implementation profile for source-addressed
extraction and implicit maintenance. Ordinary syndrome addresses remain those in the QEC
source. Additional flags occupy fresh private record bands and join the original decoder's
input. Each distinct parent receives its own full workspace; repeated factors on one parent
share one extraction. The source extract/decode pair must stay together in one lexical scope.
Conflicting profiles and unsupported symbolic round counts are refused.

`Addressed.qppm` uses the same three-block measurement as the maintenance example. Its system
file now has three contracted jobs: addressed block 0 and idle blocks 1 and 2. Each reserves
24 workspace qubits and 21 records. The addressed job preserves records 0–17 and adds flags
18–20. The complete schedule peaks at 76 qubits and returns to 21 live data qubits. This is
a conservative schedule: the addressed workspace remains live through the enclosing surgery.

`AddressedLimited.sysprog` sets classical bandwidth to 500 bits/us. All three 21-record
decoders need 42 ns input transfer plus 40 ns computation. The old contracted maintenance
builder used just 40 ns, implicitly requiring 525 bits/us; the shared coupled-decoder builder
now handles both sources. `AddressedAudit` checks both actual files, rejects lost flag writes
or reads, and reproduces rejection of the old maintenance latency.

The ordinary QEC check bands describe the source interface, not the entire FT footprint.
The selected contract's additional overhead appears in the system artifact and its checked
resource supply. The profile is still illustrative, surgery checks remain concrete, and no
general FT or parametric source-coverage theorem is claimed here.
