# Machine inputs and system specification coverage

System lowering is a function of the code, the QEC program **and the machine**:
`lower(code, machine, factory contracts, qec)`. The OCaml entry point requires `Rules2.compile ~m`.
The `qec` and `sys` CLI commands currently run the combined QPPM → QEC → system pipeline;
they require the machine before producing the system schedule.

Every one of the 29 `.sysprog` files under `FormalRV/Examples` contains a machine declaration,
a program budget, factory assumptions, and a budget for each named gadget (313 total).
There are 24 sibling `.machine` files for the 24 listings with a `.qppm` source. The two FTQVM
and three SystemDemos listings are hand-authored. `FormalRV/Audit`, compiler test fixtures,
and the legacy `ftq_vm` tree are separate from this example coverage claim.

## Required compiler input

Select `--machine FILE`, or place `<input-stem>.machine` beside the `.qppm` source. A complete
inline one-line `machine { key: value unit, ... }` declaration is also accepted when no machine
file is selected. Standalone `.machine` files may use multiline blocks.
Simultaneous file and inline declarations are rejected. Missing or incomplete inputs fail;
the production driver never fills them from `Rules2.default_machine`.

For example, the DJ test machine input can be formatted as:

```text
machine { qubits: 9739 total, factories: 1 total,
  max_parallel_gates: 1 total, decoders: 5 total,
  classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 16 qubits/us,
  ancilla_bandwidth: 64 qubits/us,
  gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns,
  reset_ns: 250 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns,
  magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }
```

Every machine value requires an explicit unit, including keys ending in `_ns`, following
[MachineSpectable.md](../../MachineSpectable.md). Counts use `total`; times use `ns` or `us`;
rates use `bits/us` or `qubits/us`. Missing units, unknown units and wrong dimensions are
distinct errors. Time is normalized exactly to integer nanoseconds: `1 us` becomes `1000 ns`.
There is no division or rounding; fractional input is refused, and OCaml checks multiplication
overflow. `1500 us` is exactly `1500000 ns` (the table's contrary example is a typo).
Factory workspace belongs to a separate `spec factory` block, measured in physical qubits.
QEC cycle duration is derived from the schedule and primitive resource constraints.
The older `machine key=value unit ...` input spelling remains supported with mandatory units;
its `react` and `decode_syndrome` fields must agree. The canonical block has one decoder latency.
Unknown, duplicate, negative, unresolved and missing required fields are refused. Zero timing
is refused. A zero service capacity can describe an unavailable service and is not admission
of a program that uses that service. Legacy `bandwidth` must agree with the canonical classical
bandwidth; a legacy `routes` count is not interpreted as a qubits/µs rate.

From the repository root, after building the executable:

```powershell
compiler/_build/default/bin/main.exe sys FormalRV/Examples/DJ/DJ.qppm --machine FormalRV/Examples/DJ/DJ.machine -o compiler/_scratch/dj-review.qec
compiler/_build/default/bin/main.exe lower FormalRV/Examples/DJ --check
```

Create the scratch output directory before the first command. `-o` names the QEC artifact;
the system artifact gets the same stem and `.sysprog` extension. `lower --write` preserves
authored specifications but rejects a carried machine that contradicts the selected input.
To change a machine intentionally, compile to a fresh output location, review its rescheduled
instructions and specifications, and replace the previous artifact only after that review.
Editing only an output machine declaration does not reschedule its instructions.

## Explicit assumptions and obligations

The newly annotated legacy examples retain their existing timings and executable text.
Their schedules use test timing profiles, not the much slower reference architecture timings.
The two FTQVM reference examples retain their own machine profiles.

Where a legacy listing lacked capacity assumptions, the authored starting values are 9,739
physical qubits, one parallel gate, five decoders, 64 bits/µs classical bandwidth and
16 qubits/µs routing bandwidth. Existing capacities and factory counts are preserved.
Missing factory contracts assume nine output qubits, 819 workspace qubits (91 tiles), and
internal reservations of one gate, one decoder, 8 bits/µs and 2 qubits/µs. These are provisional
engineering assumptions, not measurements or values attributed to a paper. The declarations
record them directly so later estimation and sensitivity analysis can replace them explicitly.

New program/gadget scalar targets default to the machine's qubit capacity and one second.
Previously authored targets are preserved, including Shor's 30-qubit / 9,931,232,600-ns program
target and DJ's tighter `surfaceRound` target. Preservation does not certify those targets.
No implicit parameter witness was introduced: parameterized admission needs a supplied point
or a theorem covering the relevant parameters.

`machine { ... }` describes available capacity and instruction latencies. System specifications
use the same named-block style as the higher-level specification language, with only a resource
clause:

```text
spec surfaceRoundLogicalAncilla:
  resource { qubits: 9739 total, runtime: 100000000 ns }

spec program:
  resource { qubits: 9739 total, runtime: 1000000000 ns }
```

`qubits` is the upper bound on maximum simultaneous live physical qubits, including owned data,
ancillas and factory workspace. `runtime` is the upper bound on completion time from the unit's
time origin, including syscall latency and waiting. Values retain explicit units. These are
authored admission targets, not compiler-computed measurements or automatically proved bounds.
The initial syntax accepts nonnegative integer quantities; symbolic resource formulas and
quantifiers are not yet implemented in this system-spec reader. Existing parameter witnesses
and resource theorems retain their stated scopes.

Each gadget name must match an actual gadget, including generated names such as `!rev!andChain`.
`program` and `factory` are reserved specification names. A specification has exactly one
indented, single-line `resource { ... }` clause. Duplicate names/fields, missing budgets,
unknown resources, wrong units and unmatched gadget names are rejected. Old flattened blocks
such as `spec { gadget_peak_qubits_max: ... }` are rejected.

`spec factory:` uses a resource clause with `output_qubits`, `workspace_qubits`, `latency`,
`gates`, `decoders`, `classical_data_bandwidth` and `qubit_routing_bandwidth`. These state factory
implementation assumptions; they do not assert a proved factory implementation.
Factory workspace and output qubits must have explicit lifetimes
in an admitted execution; recording their sizes alone does not prove allocation or release.
The current declaration schema does not provide a classical-memory capacity bound.

## Checks and proof boundary

Run the recursive coverage guard and its negative controls from the repository root:

```powershell
python scripts/artifact_checks/check_sysprog_specs.py
python -m unittest discover -s scripts/tests -p test_sysprog_specs.py
lake build FormalRV.QParamSpecSys.AuthoredResourceSpec
lake build FormalRV.QParamSpecSys.MachineUnitsTests
lake build FormalRV.QParamSpecSys.NamedResourceSpecTests
lake env lean --run scripts/lean_checks/CheckExampleSysSpecs.lean
python scripts/artifact_checks/check_machine_input_cli.py --compiler compiler/_build/default/bin/main.exe
```

The Python guard checks complete unit-bearing fields, header agreement, every actual gadget name,
and agreement with sibling machine inputs. CI runs this guard. The Lean sweep uses the actual
QParamSys header and QParamSpecSys contract readers on all 29 files / 313 gadgets. It checks
declaration readability; it does not parse and prove every instruction body or admit every
program budget. The CLI regressions confirm refusal without a machine, instruction changes
when machine timing/footprint changes, and preservation of specs during regeneration.

`NamedResourceSpec.lean` parses named blocks into the existing internal field vocabulary.
Gadget prefixes remain only in that internal representation, preserving the existing proof
connection and avoiding a second resource ledger. Indented resource clauses do not contribute
to the file's top-level compiler resource report.
`QParamSpecSys/AuthoredResourceSpec.lean` connects authored budgets to the existing verified
resource ledger and schedule windows. The focused `DJ/SystemSpec.lean` and FTQVM
machine/gadget/program proofs demonstrate actual admission at their stated scope. Their
proofs are not transferred automatically to other examples. Full extraction/surgery semantic
composition, factory encoding/fidelity and complete program admission remain separate proof
obligations. `scripts/drivers/CheckSystemResources.ps1` includes the coverage, CLI and Lean reader checks
alongside the existing focused resource certificates.
## Program entry points and empty libraries

Every listing carries exactly one `spec program:` with explicit qubit and runtime
units. For an explicit `program[...]`, this specification is placed immediately
before its body; compiler regeneration preserves that placement and the authored
values. The three implicit-body listings retain their program specification in
the file preamble.

`Cuccaro/cuccaro`, `Gidney/gidney`, `ModMult/modmult`, and `Primer/primer` are
libraries with no source entry point. Their generated `skip` programs are labelled
as such. A bound on that empty program says nothing about executing the gadgets;
use a concrete caller and its program contract for a whole-computation proof.
See [the Cuccaro explanation and regression](Cuccaro/README.md).

The source parser refuses duplicate program declarations instead of replacing an
earlier body. `compiler/test/program_completeness.ml` audits fresh R1/R2 output
against source structure, includes deliberately erased-program/gadget controls,
and compiles a real Cuccaro adder call in memory. The Python coverage check also
compares checked-in `.qec` and `.sysprog` program bodies for accidental `skip`.
These checks supplement, rather than establish, semantic correctness or resource
admission proofs.

## First complete compiled-program certificate

[The joint-Z program](QParamPPM/ZZ_RESOURCE_SPEC.md) now has a kernel-checked
whole-program resource certificate: 26 physical qubits and completion at 125950 ns,
with every machine capacity checked. Its independent scheduling bounds are at
least 18 qubits and 13875 ns. The original authored budget is proved without being
replaced by the measured values. This is a concrete witness instance, not a claim
that all listed program and gadget budgets have been discharged.

## Compiled proof corpus

[Eight further compiled instances](SystemResources/README.md) now use one proof-producing
command over the same canonical certificates. They cover frames, sequences, four loop trips,
both static branch values, calls, readout, and the single-trip merge instances. The corpus
includes actual completion and peak proofs, admitted witnesses for its scheduling lower bounds,
and controls for a missing classical decoder and unsupported positive idle extraction.
The linked table states each witness and machine assumption; it is not an all-parameter or
whole-DJ/Shor claim. The read-only proof review and next semantic task are recorded alongside it.


Machine-input correction: `cycle_ns` and `factory_tiles` are rejected. QEC cycle time is derived
from the scheduled operations and available machine services. Factory physical workspace is an
explicit `spec factory` implementation requirement, also supplied beside the machine block in
the compiler configuration file, and remains charged until its explicit release.
