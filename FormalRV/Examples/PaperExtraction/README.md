# Current compiler extraction: local paper prerequisite

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These fixtures use the actual `Rules2.compile` entry point, with an explicit machine and
independent gadget/program contracts. `compiler/test/paper_extraction.ml` builds the source
and outputs. The declared code is an illustrative Surface [[9,1,3]] component. It does not
stand in for the distinct code families or full workloads of the three papers.
This is local compiler evidence, not universal compiler correctness or a paper theorem.

## Checked results

| Fixture | Peak physical qubits | Completion | Evidence |
| --- | ---: | ---: | --- |
| one | 10 | 25,700 ns | Lean source-linked quantum/resource/SSA certificate; VM |
| two | 10 | 41,400 ns | Lean source-linked quantum/resource/SSA certificate; VM |
| borrowed | 10 | 41,650 ns | Lean resource/ownership/SSA certificate; VM |
| Slow/one | 10 | 44,820 ns | Lean source-linked quantum/resource/SSA certificate; VM |
| Slow/two | 10 | 72,640 ns | VM |
| Signed/one | 10 | 25,750 ns | Lean source-linked quantum/resource/SSA certificate; VM |
| Signed/two | 10 | 41,500 ns | Automatic source-linked certificate; VM |

The baseline eight-check round has four X checks (two weight 2, two weight 4) and four
Z checks (two weight 2, two weight 4). The hand calculation is
`8*reset + 4*gate1q + 24*gate2q + 8*route + 8*measure = 15,700 ns`.
Decode costs a further 10,000 ns, once after the complete extraction request. Nine borrowed
data qubits plus one live scratch qubit give peak 10. Eight virtual scratch names per round
do not mean eight simultaneously live scratch qubits.

The Slow machine changes all six exercised latencies: reset 500, gate1q 35, gate2q 70,
route 2000, measurement 750, decoder 17000 ns. Its round is 27,820 ns. Its routing and
ancilla service demands change from 5 and 4 to 3 and 2 qubits/us respectively. Classical
traffic remains 2 bits/us after upward rounding. These are explicit experimental machines,
not recovered hardware assumptions from the papers. Factories and magic production are
not exercised here; their existing dedicated fixtures remain necessary.

`borrowed` prepares nine physical qubits, calls the actual logical-ancilla helper twice with
disjoint private frames, decodes, and releases the borrowed block. It asserts no logical
initialization from this physical reset. The compiler's extraction-only release pass now
distinguishes private RAnc from borrowed RAncPatch; ordinary bodies still conservatively
test their physical aliasing. Overlapping actual arguments are rejected by admission.

`Families.lean` proves the complete parsed gadget's canonical expansion and allocation/write
histories for arbitrary base and start time. Its `all_counts` theorem composes local SSA for
any number of calls and any start times without expanding the whole program in the proof.
This theorem is about identities; it does not permit arbitrary overlapping resource schedules.
The separate resource and ownership proofs still govern admission.

The resource certificates give feasible upper bounds. The source-linked examples also prove
schedule-independent, deliberately loose lower bounds of 9 qubits and one decoder latency
(10,000 or 17,000 ns) for every admitted same-instruction schedule. They do not establish
optimal scheduling, a tight qubit lower bound of 10, or equality with the upper bound.

## Independent checks

From the repository root:

```powershell
python -m unittest ftq_vm.test_current_paper_extraction
python -X utf8 scripts/vm_audits/audit_current_paper_extraction.py
```

`VM_AUDIT.json` records the saved positive fixtures and negative admission controls,
including insufficient capacity, private-name reuse, aliasing, and premature
decoding. Re-run checks after input changes. Earlier migration notes in this guide
referred to retired paper helpers and do not describe the current paper status;
see [the audit guides](../../Audit/README.md) for paper-specific evidence and gaps.

## Local compiler certification

`Composition.lean` reconstructs the two-round quantum proof from independently recognized
local regions using the universal `decodeChecks_append` theorem. `decodeChecks_flatten`
extends the same rule to arbitrary lists of varying regions. Execution order and the
resource/SSA obligations remain explicit and separate.

`Signed/Automatic.lean` invokes `sys_certify_qec_extraction` with four explicit paths: QEC,
machine, specification input, and system output. It generates the existing source-linked
quantum proof and resource/SSA certificate and proves input-field agreement. This is a finite
local proof producer for the direct extract/decode branch; it does not certify all R2 branches
or replace the scalable composition rules. See `Signed/README.md` for the remaining boundary.
