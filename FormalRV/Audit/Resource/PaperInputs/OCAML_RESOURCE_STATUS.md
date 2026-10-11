# Three-paper resource audit status

**GE2021 physical candidate, 2026-09-24, in progress:** padded coset/runway
preparation, short folding, all 3029 recycled exponent bits, and explicit
Clifford+T feedback now pass 37 executable component methods. Complete QPPM/QEC
generation repeats, with no opaque rotations. Initial physical data is
11,512,368 qubits; the full SysProg build and body admission are still pending.
The candidate charges encoded outcome memory as an alternative to classical
feedback. Canonical sources remain frozen for the proof task. **0/3 full-paper
admissions; no new formal proof or primitive.** See the
[implementation and precise scope](../../GidneyEkera2021/Resource/Reports/FULL_GE2021.md).

**Staged GE2021 exponent repair, 2026-09-24:** the candidate now handles the
2026/1003-bit register split inside five-bit lookup windows and processes exactly
3029 exponent bits. This addresses two of the five identified entry conflicts
in the staged implementation; three width/preparation conflicts remain.
All 29 focused tests pass, QPPM/QEC repeat, and full OCaml SysProg compilation
passes. Native VM preflight reports nine missing scalar inputs and has **not**
executed or admitted the body. Canonical sources remain unchanged for the ongoing
proof audit; the paper's recycled exponent schedule is also still missing.
**0/3 full-paper validations; no new primitive syntax or formal proof.** See the
[candidate and hash-bound evidence](../../GidneyEkera2021/Resource/Reports/EXPONENT_BOUNDARIES.md).

**Staged GE2021 repair, 2026-09-24:** sequential lookup workspace reuse passes
eight coherent-channel/address/negative tests and full OCaml compilation through
SysProg. Its source-derived initial data drops from 39,626,982 to 13,662,918
physical qubits. The native VM now stops at missing execution inputs; it has not
admitted the body. The candidate is isolated while canonical source-bound proofs
are rebuilding. All five width/exponent conflicts remain; **0/3** full papers
are validated. See the [repair and integration boundary](../../GidneyEkera2021/Resource/Reports/WORKSPACE_REUSE.md).

**GE2021 focus, 2026-09-24:** the complete historical SysProg now fails an
independent VM initial-data check at **39,626,982 qubits versus 20,000,000**,
using only a source-derived minimum layout. Five paper-point constraints also
conflict with the authored entry contract. These are implementation/input
failures, not a refutation of the paper or a completed resource validation.
See [the exact conflicts and rejection](GE2021/ExecutionReadiness/README.md).
The next GE repair concerns padded widths, exponent windows and workspace reuse;
filling the remaining witness fields alone cannot fix the current program.

The **2026-09-24** continuation passes 35,744 source/target record traces,
648 independent write-set cases and all ten focused public pipeline/VM methods.
Optional record selection now preserves imported records across loops with
provably separate writes. Exact decoded-tree reuse also fixes two compiler
timeouts while keeping verified normalization enabled. These are executable
component checks; there is no new formal proof or full-paper resource result.
See the [current receipt](../Reports/LOOP_RECORD_PRESERVATION_CONTINUATION.json).
Fresh generation repeats for all three papers, while stored snapshots still
differ. Gidney's current paper-point compilation still refuses possible
loop-carried aliasing; scratch/recBase separation is not a checked compiler fact.

For the latest full-program compilation attempts, record-interface work and
lifetime-scaling checks, see the
[compilation continuation](../Reports/THREE_PAPER_COMPILATION_CONTINUATION.md).
Generated review candidates and simplified architectures are distinguished
there from admitted full-paper resource results.
The earlier continuation includes a passing complete compiler checkpoint, final
public PPM-to-VM expression-sharing/table-input checks, a 929-method VM checkpoint and
unchanged LP24/BB18 extraction readmission. No new QParamQEC primitive was added.
GE2021 full public OCaml compilation completed in 1,739.144 seconds and emitted 681,075,103 bytes. The actual VM attempt reports `ERROR` / `WITNESS`; no full-paper resource total is admitted. Exact public attempts, inputs, compiler hashes and actual VM
outcomes are in the [pipeline checkpoint](../Reports/THREE_PAPER_PIPELINE_CHECKPOINT.json).
The earlier Gidney2025 source repair was coordinated with the proof task; fresh
QPPM repeats exactly, while incoming-record lowering remains blocked.

Selected-call expansion now resolves incoming-record components using existing
syntax; its complete compiler checks and six public VM integration methods pass.
Expansion alone still refuses the unresolved source-index separation.
See the [incoming-record checkpoint](../Reports/INCOMING_RECORD_CONTINUATION.json).

The earlier optional nested-record continuation passes
24,480 source/target record traces,
14 explicit specialization traces, the complete compiler checkpoint, nine public
pipeline methods and 50 additional VM regression methods. Bounded producer
metadata and dependent VM loop bounds now work with existing program syntax.
The explicit Table 5 Gidney parameter slice advances past nested lookup and
refuses a possible loop-carried overwrite; source separation is still unchecked.
The default GE2021 QEC remains byte-identical. No new full-paper total or formal
proof is claimed. See the [nested-record checkpoint](../Reports/NESTED_RECORD_CONTINUATION.json)
and the [earlier record-selection evidence](../Reports/RECORD_SELECTION_CONTINUATION.json).

**Complete, admitted full-paper resource totals: 0/3.** This is an empirical
OCaml resource audit, not a formal proof or a claim of bug freedom. The latest
work advances actual code implementations and checker speed without changing
the fixed machine assumptions or substituting a toy distance.

**2026-09-20 continuation:** current authored inputs were rechecked without
loading the previous task. All 892 root `ftq_vm` test methods now pass, as do
five generation CLI controls and the complete OCaml compiler `dune runtest`.
LP24/BB18 were recompiled and independently
readmitted with unchanged bounds and all fourteen negative controls rejected.
No new formal proof or complete physical protocol is claimed. See the
[continuation evidence](../Reports/RESOURCE_CONTINUATION.md).

**PPM-first multiple-code follow-up:** fixed wire-to-code mappings now compile
from PPM through generated typed QEC into SysProg, with disjoint family bases,
code-specific extraction/maintenance and generic heterogeneous logical parity.
No PPM instruction was added. See the
[implemented scope and executable checks](../../../../docs/design/MULTICODE_LAYOUT.md).
An explicit logical transfer now composes existing PPM measurements and
corrections, including process-and-return and packed spectator checks; no new
QParamQEC primitive was added. Paper-specific bridge/graph surgery, independent
cold-storage check phases and automatic transfer insertion remain missing;
generic canonical parity does not establish their fault tolerance or resource
estimates. The existing single-code Lean
certificates do not certify this new mapped path. The
[capability audit](../../../../docs/design/QEC_STORAGE_SURGERY_CAPABILITIES.md)
separates the implemented foundation from remaining protocol work. Simpler
alternative architectures remain separately labelled, outside paper inputs.
The transfer work also fixes idle maintenance for a syndrome wider than the
decoder can receive during its compute latency: existing system operations now
charge a separate input interval per complete round. Seven new/mapping VM
integration methods, 26 existing decoder/maintenance methods and focused native
checks pass. These are executable checks; the earlier whole-suite results above
predate this narrow scheduling fix.
An expanded generic PPM transfer/process/return using the actual LP24 and BB18
declarations also passes resource admission at 5,526 resident data qubits,
8,665 peak qubits and a 539,716,011,000 ns reservation horizon under the existing
11,033-qubit component machine. Its reproduction and explicit limitations are
in the [compiler example](../../../../compiler/examples/multicode/README.md).
It is kept outside paper artifacts: the canonical construction is not the
paper's bridge. The retained-call full-size compilation now completes within
the 180-second test limit after fixing the optional scheduler's per-callee
budget reset. It passes native admission at the same resident data count and
reservation horizon, with an 8,530-qubit peak bound. The optimizer preserves
the complete original schedule when its shared expansion budget is reached;
independent VM admission remains required. Focused native scheduler/scaling
checks and all seven isolated-build PPM/VM methods pass after this change.
All three full-size resource mutations are rejected on both completed runs;
the no-decoder control uses a longer runner allowance than 120 seconds. Thirty
independent scheduling/guarded-path/resource-mutation VM methods also pass.
The retained-call result is still a generic component, not paper validation.

The same existing PPM operations now also implement a Z-correlated logical
split and branch erasure on already encoded wires, with an authored streaming
example outside Audit. Twelve complete encoded-channel cases and four rejected
correction mutations check the isometry, phase kickback and spectator behavior.
Its small example passes native resource admission at 39 resident data qubits,
85 peak qubits and 487,300 ns. This is a generic logical component; it retains
both blocks and supplies neither the paper's geometric split nor its yoke
maintenance, decoder context or fault-tolerance argument. No QParamQEC primitive
was added. See [streaming scope](../../../../docs/design/MULTICODE_LAYOUT.md#correlated-logical-streaming).
All nine isolated-build PPM/VM integration methods pass after this addition,
including five streaming generated-stage cases and three resource rejection
controls. The existing surgery and transfer quantum-channel checks pass again.

Fresh OCaml QPPM candidates for all three `.prog` programs reproduce byte-for-byte;
fresh distance-27 GE2021 QEC from its candidate does too. The canonical QPPM
snapshots and historical GE2021 QEC remain different from those current outputs.
The compiler check now exits nonzero on that mismatch. Reconciliation with
dependent proofs is still required; repeatability does not certify semantics.

The old distance-3 paper QEC/SysProg snapshots and provisional machine inputs
have been deleted, together with dependent experimental proofs. Actual-code
components remain. Program files contain no `#` comments; diagnostics and
assumptions belong in reports. Historical hash-bound reports must be rerun
against the cleaned bytes before being used as current evidence.

| Paper | Source-linked result available | Full-program blocker |
|---|---|---|
| Gidney–Ekerå 2021 | The current `.prog` and include closure, freshly lowered through all 35 gadgets at distance 27, still need at least 25,967,709 resident physical data qubits under the dense layout: 1.29838545 times the fixed 20-million budget, before ancillas/factories. Full public compilation now completes; the full-width standalone readout also passes the native VM. | Supply justified execution scalars and tables; correct/reuse the source's scratch layout and reconcile current gadget contracts before whole-program admission. The actual full VM attempt refuses missing witness inputs. No full-program time upper bound is available. |
| Gidney 2025 | Actual distance-25 hot-patch extraction components are available. | Explicit yoked cold-storage and streaming/transfer implementations are missing from the paper input. The old distance-3 snapshot is not an implementation of the selected million-qubit architecture. |
| Cain–Xu 2026 | Actual LP24 and BB18 extraction now compile and pass independent resource admission, including 24/18 repeated rounds and fourteen rejection controls. | The PPM-to-SysProg multi-code foundation is implemented; paper-specific memory–processor transfer/bridge surgery and full workload composition remain missing. |

The GE2021 data figure is a necessary-condition rejection of the **repository
program's current dense layout**, not a refutation of the paper or a simulated
peak including every resource. It must not be called a full-paper resource upper
bound. See the [FullDataCapacity README](GE2021/FullDataCapacity/README.md) for the actual
unconditional operand path and boundary tests.

See [Cain–Xu physical code audit](components/CainXu2026Codes/README.md) for the
new matrix inputs, explicit machines and complete resource reports. LP24's
24-round component has a validated 8,147-qubit upper bound and 91,852,528,000 ns
reservation horizon. BB18's 18-round component has a 436-qubit bound and
4,489,714,000 ns horizon. These are standalone components under authored service
assumptions; they are not full-algorithm totals.

## Changes and tests

* Exact arbitrary-precision algorithm scalars now support RSA-size moduli,
  powers and bit masks in the native VM. Resource quantities retain checked
  native bounds; excessive expressions fail explicitly rather than wrapping.
* The GE2021 workload gate no longer confuses the estimator's `delta=m-l` with
  the source algorithm's unrelated `ehD` input.
* Packed exact logical parity, indexed private extraction releases and a fixed
  operation hash remove three compiler scaling problems. The actual LP24 input
  now compiles in about fourteen seconds instead of timing out beyond 180.
* Exact merging of adjacent borrowed intervals reduces LP24 admission from about
  52 seconds to approximately 6–16 seconds, with unchanged resource bounds.
  Private allocations, readiness and busy intervals retain their own checks.
  The unchanged GE2021 masked component also rechecks at the same 4,604-qubit /
  268,775,085-ns bound in about nineteen seconds, previously 51–55 seconds.
* All 39 focused native VM test methods pass after these changes. They include
  small literal-VM comparisons, randomized nested calls, all machine capacity
  axes, primitive latencies, bandwidth overlap, factory release and RSA-size
  arithmetic. Both paper-code construction tests also pass.
* Native compiler regressions pass for resource scheduling, signed extraction,
  release horizons, last-use indexing, packed parity and 100,000-instruction
  scheduling. No Lean verification was run for these changes.

The earlier broader run executed 886 Python/native VM test methods and reported **eleven
failure entries across six methods**, all in Python lower-bound expectations.
Those historical failures are recorded in `compiler/_scratch/ftq_resource_regression.log`.
They are now explained: a common 500 ns measurement release floor precedes
decoder work. Feasible schedules attain that stronger floor; inserting idle
time does not strengthen it; a claim one nanosecond above it is rejected.
The current 892-test run also repairs controls that targeted removed comment
headers and a Windows default-encoding error in the test harness. It passes
without weakening resource rejection. This result covers the root VM discovery
suite, not every repository test or every formal proof.

## Scope agreed with the user

Implement physical memory and transfer protocols as far as the available code
definitions permit. Magic production may use a VM system-call contract. Missing
memory/surgery implementations must still be reported explicitly. The native
checker validates upper resource budgets and the printed schedule; it does not
certify quantum semantics, classical-record causality/SSA, a lower bound or an
optimal schedule. Full-paper comparisons remain withheld until complete,
appropriate-scale implementations pass admission.
