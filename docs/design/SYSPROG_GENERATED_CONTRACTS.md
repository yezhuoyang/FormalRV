# Generated gadget contracts, the strict VM mode and point folders: design record

Installed 2026-10-06 from the working notes of the GE2021 gap audit (session formalrv-39). Owner decisions of 2026-10-05: every proven gadget spec is explicit, compiler-generated and tight, in `<gadget>.spec.sysprog` beside its gadget; the machine spec is compiler input in a separate `.machine` file; every output with fixed specs has its own folder; the VM checks the printed contracts in its default mode; a contract declares its service window. Implemented by the compiler options `derive-contracts` (e3156c4f) and `local-rounds` (a78b1667), by `reserve-maintenance` and `derive-decoders` (compiler owner), by the VM stages of 91483ed3, and by the folder tools `point_folder` (OCaml, `ftq_vm/ocaml/points`), `scripts/program_sources.py` and `scripts/check_audit_layout.py`.

The text below is the design as written before the review rounds. Where a review changed it, the implementing commits and `SYSPROG_MAINTENANCE_INTERFACE.md` are authoritative. Paths of the form `specs/...` refer to the audit's scratch folder `compiler/_scratch/ge2021-gaps-20261002/specs`, which is deleted when the work is closed.

---

# Generated constant contracts with a declared service window: design v2

2026-10-05, formalrv-71. Replaces `specs/DESIGN.md`; answers `ATTACK_soundness.md` B1-B5 (S-) and
`ATTACK_feasibility.md` B1-B4 (F-) under the owner decisions of 2026-10-05. Nothing in the repository was changed
and no code patch comes with this note: it is a specification. Line numbers are against the snapshot in
`specs/v2/snap/` (sha1 per file in `specs/v2/SHA1SUMS.txt`; `resource_vm.ml` bcfa7f06, `sysc.ml` b6b12fec,
`sysc_schedule.ml` 9fccf76f; HEAD 7b5a02e5). `VM:n` = `ftq_vm/ocaml/resource_vm.ml:n`; `sysc.ml`, `sysc_schedule.ml`
are in `compiler/lib/qec_to_sys/`; `A/` = `FormalRV/Audit/`. New runs: `specs/v2/exp/` (`vm_final.exe`, default mode).

## 0. The design in one paragraph

A folder fixes the machine file and the execution inputs. There the compiler (`--opt derive-contracts`) prints
for every reachable gadget ONE block of literals (`qubits`, `runtime`, a service window, six service peaks), each
a bound over all called instances, derived bottom-up from its own schedule tables. The VM in default mode with
`--require-specs --machine FILE` measures every called instance against the block, charges callers the printed
peaks over the printed window, refuses a spec it never checked, and checks the maintenance load against the
round gadget's body. The compiler's numbers are the source; the VM's measurement is verdict and slack report.

## 1. Each blocking finding and its answer

| Finding | Answer | Where |
|---|---|---|
| S-B1 unreached gadget has an unchecked spec | No spec is printed for a gadget the compiler finds unreachable at the point; the VM refuses `UNCHECKED_SPEC` for a gadget spec whose check never ran | 2.4, V2 |
| S-B2 `spec maintenance` trusted | The maintenance spec names its round call (`round_body`); the VM measures that body against the load. Alternative: authored in the machine file | 2.3, V5, (g)1 |
| S-B3, F-B2 a field with a loop-varying formal is refused or switches off loop compression | Constants only; `--require-specs` refuses `SPEC_NOT_CONSTANT`. No VM change to `spec_value` is needed | 2.1, V2 |
| S-B4 V1 re-checks a summary that already holds the contract | The template stores the pre-contract summary; the contract function runs on its translation | V1 |
| S-B5 recursion without a constant contract | The compiler emits self calls as barriers only, so own services never lie inside a child's span; such a recursion has a constant fixed point (run `r1`), the other shape is refused (`r2`). Extract gate before the full run | C1.6, G0 |
| F-B1 capacity contracts propagate to every ancestor | A literal bound of each symbolic demand over the gadget's instance box; walks print their accumulated peaks; printed peaks are kept in a table separate from the scheduling profile | C1.2-C1.4 |
| F-B3 the gate keeps no baseline | Every byte-identity gate is old binary against new binary on the corpus, by md5 | section 6 |
| F-B4 bodies and the figure may change | The option changes no scheduling table. Only the removal of the authored spec file can change a schedule, through one input (the qubit budget); a counter and a member diff detect it | C1.1, G1 |

`specs/v2/exp` (new, CONFIRMED): `r1_rec_after_const` (recursion at rank 3, constant runtime 4000 ns and routing
20, own route after the child's span): `RESOURCE_VALIDATED`, root routing 20. `r2_rec_inside_const` (route inside
the child's span): `GADGET_PROFILE_NOT_ADMITTED`, 40 > 20. `u1_unreached_nospec` (no call, no spec): validated.

## 2. (a) Spec syntax after the change

### 2.1 A gadget spec member, as printed (`relocMajChain.spec.sysprog`; values illustrative, from `vm.md` (c))

```
spec relocMajChain:
  resource { qubits: 2681693 total, runtime: 110124220 ns, service_window: 0 .. 110124220 ns, gates: 531168 total, factories: 4 total, decoders: 712 total, classical_data_bandwidth: 1065792 bits/us, qubit_routing_bandwidth: 407960 qubits/us, ancilla_bandwidth: 303056 qubits/us }
```

- Two lines, no `#`. Field order is fixed: `qubits`, `runtime`, `service_window`, then the six services in the
  order of `service_fields` (`VM:979`). Every value is a literal natural number with its unit.
- `qubits` (total): bound of private peak + borrowed sites (`VM:3773`). `runtime` (ns): bound of the header span
  over all called instances. Services: peak held, in the unit of `spec_units` (`VM:983-989`).
- `service_window: <lo> .. <hi> ns` (new field): the half-open window `[lo, hi)` in ns from the gadget's start
  that contains every nonzero service reservation of every called instance; `0 <= lo <= hi <= runtime`. Parsed
  after the existing field split (`VM:991-996`): the value is cut at the top-level `..`, the unit applies to
  both ends. Only in a gadget spec that has all six services. Absent = `[0, span)`, today's rule.
- Growth (not in the first version): an optional `<service>_window: <lo> .. <hi> ns` (for example
  `qubit_routing_bandwidth_window`) overrides the base window for that one service.
- Not printed: `qubits_min`, `runtime_min`, or any other field the VM does not check (V2 item 3).

### 2.2 The machine member `GE2021.machine` (first in `sources`; byte-equal to the compiler's `--machine` input)

```
machine { qubits: 22325184 total, decoders: 14238 total, factories: 28 total, classical_data_bandwidth: 20730528 bits/us, qubit_routing_bandwidth: 2834944 qubits/us, ancilla_bandwidth: 41461056 qubits/us, max_parallel_gates: 10365264 total, decoder_bandwidth: 728 bits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 40 ns }
spec factory:
  resource { output_qubits: 729 total, workspace_qubits: 188160 total, latency: 135000 ns, gates: 87360 total, decoders: 120 total, classical_data_bandwidth: 174720 bits/us, qubit_routing_bandwidth: 729 qubits/us }
spec factory_ccz: ...   (and `spec factory_autoccz`; two lines each, as in the input file)
```

Canonical form = the printer's field order (`sysc.ml:25-38`), `ns` units, one line per block, no blank line, LF.
Under the option the compiler prints the input text itself and refuses a non-canonical input (the refusal
prints the canonical text). Factory specs are authored machine input, not checked inside (`VM:4322`).

### 2.3 Maintenance and program specs

```
spec maintenance:
  resource { block_qubits: 729 total, measure_qubits: 728 total, gates: 704 total, decoders: 1 total, classical_data_bandwidth: 1456 bits/us, ancilla_bandwidth: 2912 qubits/us, round: 1175 ns }
  round_body surfaceRound(0, 0, 0)
spec program:
  resource { qubits: 14963869 total, runtime: 1408665600000000 ns }
```

- `round_body <gadget>(<literal arguments>)` (new line, indented like `resource_interface`, `VM:1067`): "one round
  of one maintained block is this call". Allowed under any `spec maintenance[@<Code>[.<phase>]]`. The values are
  still derived by the compiler from the round helper (`sysc.ml:776-806`); the line makes the VM check them
  (V5). A helper compiled only for the contract (`sysc.ml:773-796`) is emitted under the option, with its spec.
- `spec program` has exactly `qubits` and `runtime` (what the VM checks at the root, `VM:4267-4270`), both derived:
  qubits = data + blocks x `measure_qubits` + program live bound; runtime = the program span at the point
  (dropped today, `sysc.ml:728`). A user requirement is an input (`--limits`, C1.1). Numbers above: illustrative.

### 2.4 A gadget no call reaches

The member `<gadget>.sysprog` is printed (the program is not reduced); NO `<gadget>.spec.sysprog` exists and no
number is printed for it. The compile report lists it under `unreached`, the VM verdict under `unreached_gadgets`;
the layout check requires both lists to equal the set of gadget members without a spec member. GE2021 today:
`cuccaroMAJ`, `cuccaroUMA`, `holdCtrl`, `mulInPlaceConst` (`ATTACK_soundness.md:38-39`).

### 2.5 Print order (one text, 7 kinds of member)

machine line; factory specs | census `resource` line; `params`; tables | `spec maintenance*` | per gadget: its
spec (if reached), then the gadget | `spec program`; `program[`. Members: `NAME.machine`, `NAME.sysprog`,
`maintenance*.spec.sysprog`, `<g>.spec.sysprog`, `<g>.sysprog`, `main.spec.sysprog`, `main.sysprog`. Readers find
blocks by keyword (`VM:1049-1101`); trial `specs/try/run_try.out`: 137 members for GE2021 (133 after 2.4).

## 3. (b) VM stages (file `ftq_vm/ocaml/resource_vm.ml`, owner formalrv-0e)

All are additive. With no new option and no new field, the VM's JSON on every corpus listing is identical
(`cpu_seconds` aside). No existing check is removed or loosened.

**V1. Contract check on reuse.** Move `VM:3770-3795` into `apply_contract name line local bounds duration s`
(returns the charged summary). At `VM:3797-3798` store the summary BEFORE `apply_contract` in the template
(`tsummary`, `VM:2384`). At `VM:3735-3737` return `apply_contract` of the translated template. Translation moves
sites only, so for a constant contract the result equals today's. `measured_*` (`VM:3786-3788`) then always
receives measurements. Controls: `vm_exp/q_formal_offset_q`, `q2_formal_offset_route` refused (validated today).

**V2. `--require-specs`** (off by default). With it:
1. `MODE`: `FORMALRV_VM_ACTUAL_SERVICES=1`, `FORMALRV_VM_LOC_COUNT_ONLY=1` (`VM:2239-2241`) or `--bounds-only` set.
2. `SPEC_NOT_CONSTANT`: a field of a gadget spec or of `spec program` whose expression is not a literal.
3. `UNCHECKED_FIELD`: a field of a gadget or program spec that no check reads in this run (`qubits_min`,
   `runtime_min`, `pending_syndrome_bits`, six services on `spec program`, ...). Implemented as a read mark per
   (spec, field) set in `spec_value` (`VM:2609-2611`), tested at exit.
4. `MISSING_SPEC`: at a call, the callee has no spec, or its spec lacks `qubits`, `runtime` or any of the six
   services (today: charged measured, `VM:3771`, `VM:3795` `else s`).
5. `UNCHECKED_SPEC`: at exit, a `spec <name>` where `<name>` is a gadget whose `apply_contract` never ran, or a
   name that is no gadget, not `program`, not a maintenance or factory contract; after V5 also a maintenance
   contract with a nonzero load and no `round_body`.
6. JSON gains `"require_specs": true`, `"listing_md5"` (joined text), `"inputs_md5"` (the `--inputs` file),
   `"unreached_gadgets"`, and `"contracts"`: per checked gadget the instance count, the maxima of footprint, span
   and six peaks, and the hull of the busy windows (the `FORMALRV_VM_MEASURE` file, `VM:1223-1238`, lacks two).

**V3. `--machine FILE`** (off by default). FILE holds one `machine` block and `spec` blocks. Refusal
`MACHINE_MISMATCH` unless (a) every block of FILE is in the listing with the same parsed keys, values and units,
(b) the listing's machine block and each of its factory contracts (`VM:2612-2614`) is in FILE, and (c) when the
listing is a stage folder whose first `sources` entry ends in `.machine`, that member is byte-equal to FILE.
JSON gains `"machine_input": {path, md5}`. `--inputs` needs no option: V2 item 6 and the layout check (5.4).

**V4. `service_window`.** Parse per 2.1 (new key in `spec_units`; refusal `SPEC_FIELD` on a non-gadget spec or
without six services). In `apply_contract`, with `D` the declared span of the instance and `[lo, hi)` the field:
- static: `0 <= lo <= hi <= runtime` else `GADGET_WINDOW`;
- check (both modes): if a measured service is nonzero, let `[m0, m1)` be the body's busy window (`s.busy`,
  `VM:1885`, `VM:2274-2276`; `None` counts as `[0, D)`); require `lo <= m0` and `min(m1, D) <= hi`, else
  `GADGET_WINDOW g: busy window [m0, m1) outside declared [lo, hi)`;
- charge (default mode): `{s with services=profile; busy=Some (lo, min hi D)}` instead of `Some (0, D)`
  (`VM:3795`). The existing code then holds the profile over that window (`VM:2897-2903`) and gives a loop of
  calls the factor `min(count, overlap, ceil(max(1, hi-lo)/period))` on the DECLARED window (`VM:3535-3541`);
  the staircase's premise "no reservation outside the busy window" holds for a flat charge on `[lo, hi)`.
- Sound: the caller is charged peaks >= measured peaks over a window that contains the measured one. Field
  absent: `Some (0, D)`, byte-identical.

**V5. Maintenance check.** Parse `round_body g(args)` under a maintenance spec (other specs: `SPEC_SYNTAX`).
Before the program walk, for each such contract: evaluate the call at time 0 in a fresh root frame whose four
registers are the extents of g's header at those arguments, the data extent allocated as initial data; run
`apply_contract` (so g's own spec is checked and g counts as reached). With `P` the pre-contract summary, refuse
`MAINTENANCE_ROUND` unless: `round` = g's span; `block_qubits` = borrowed data sites; `measure_qubits` >= `P.peak`;
for gates, decoders, classical and ancilla, declared load >= `P.services`; `P` uses no factory; routing: if
declared, load >= measured, else not compared and the JSON says `"maintenance_routing": "undeclared"` (owner
rule 2026-10-04: rounds inside a patch are unrouted). A phase contract is compared with its own fields.

**V6 (convenience). `--collect-contract-violations`.** A `GADGET_BUDGET`, `GADGET_PROFILE_NOT_ADMITTED` or
`GADGET_WINDOW` is recorded, the caller is charged the larger of contract and measurement, and the run ends
`ERROR CONTRACTS_NOT_ADMITTED` with the full list; never a validated status. N refused runs become one.

## 4. (c) Compiler stage `derive-contracts` (formalrv-45's files; `sys_ast.ml` print order)

**C1.1 Inputs.** `qec_sys_staged x.qec --machine M --point P --opt ...,derive-contracts [--limits L] -o DIR`:
`--point` is required (`qec_sys_staged.ml:49`), `--system-spec` is refused, `--limits L` is optional. L has
today's grammar (`System_contracts.parse`) and one meaning: upper limits that are scheduling inputs, never
printed. A gadget entry is the unit's live budget and `late-items` cap (`sysc.ml:481-497`,
`sysc_schedule.ml:2280-2281`) plus a post-check `derived <= limit`; a round helper's `qubits` / `private_qubits`
as today (`sysc.ml:268-288`); `spec program` is the requirement on the derived program spec.
A unit with no entry gets services = machine capacity, put in `contract_services` before scheduling (what the
61 GE2021 placeholders say), and qubits = the machine's qubits (the placeholders say 10^12).
- What can change a schedule: nothing in C1.2-C1.8 (they write only new tables); only the qubit default can.
- Detection: a counter `limit_bound_events` per unit (a `pack` refused for `room`, `sysc_schedule.ml:916-933`,
  or a request refused for the budget, `2166-2168`). All 0 means the budget decided nothing and the bodies
  equal the option-off bodies. The report prints the counts; G1 also diffs every gadget member.

**C1.2 Instance boxes (new pass after P5).** Top-down over the call graph from the program, with the point's
values for `params` and the units' `requires` facts: box(g) = per formal, the hull over all call sites of the
interval of the argument under box(caller) and the enclosing loop ranges. Recursion: iterate the self-call
arguments to a fixed point, at most 64 rounds, then `unbounded`. A site in a loop whose trip count has upper
bound 0, or in a unit with no counted site, does not count; a unit with no counted site is `unreached`. A
recursion's span formal (`sysc.ml:722-725`) gets its interval after P6 from the solved span. Evaluator: plain
interval arithmetic; a table read is the whole table's range; truncated subtraction as in the VM.

**C1.3 Symbolic demand (F-B1).** Where `note_symbolic` marks a service (`sysc_schedule.ml:441-451`, call sites
`2135`, `2159`, `2177`), under the option also compute the operation's demand at the upper end of its width
over box(unit) (demand is monotone in the width; an operation kind without that property, or an unbounded
width, keeps the mark) and raise the printed peak by that literal. Placement is unchanged (alone, capacity
reserved). A remaining mark is reported (`capacity_fallback: unit, service, operation`) and printed at capacity.

**C1.4 Printed peaks, bottom-up.** New table `printed_services`, filled in the scheduler's own order (callees
first). For unit u: the routine that fills `unit_peaks` (segments `1714`, pipelined loops `1944-1991`,
independent trips `1879`, barrier calls `2247-2250`) is run a second time with each callee's demand taken from
`printed_services` instead of `contract_services`, plus C1.3. A walk prints these peaks (the `~walk` capacity
rule, `sysc_schedule.ml:856`, stays for scheduling only). No ancestor inherits a capacity. The scheduling
profile is >= the printed one for every callee, so the schedule placed under the former is valid under the
latter. A printed peak above the machine is the existing refusal (`sysc.ml:512-523`).

**C1.5 `runtime`.** Upper end of the header span text over box(g) (C1.2 evaluator); recursion: upper end of the
span formal. The VM's duration is the same expression on a sub-box, exact or by interval with refinements
(`VM:3707-3727`), so by inclusion it is <= the printed value.

**C1.6 Recursion.** Peaks: self calls add nothing, as today (`sysc_schedule.ml:2247`), which is the fixed point
C = max(own peak, C) exactly when every self call is a barrier (never packed: a recursion has no footprint,
`pack` needs one, `916-918`). The compiler asserts that; a packed self call under the option is a refusal.

**C1.7 `qubits` and window.**
- `qubits` = borrowed bound + live bound. Borrowed: sum over the unit's footprint entries that are not `fopen`
  of the upper end of their length over the box. Live: `unit_live_peak` (`697-702`) with a symbolic request
  bounded over the box instead of `request_sym` (`1411`). Footprint or live peak unknown: the machine's qubits,
  and the unit is listed under `qubits_at_machine`. Helper kinds keep their formulas (`sysc.ml:757-760`).
- Window: `lo` = the earliest start of an item with a printed demand (a call counts from its callee's `lo`),
  but no later than the start of the first statement of non-literal span before it (the VM lowers starts to
  that statement, `VM:2274-2276`); lower end over the box, 0 if unknown. `hi` = upper end over the box of the
  latest end (a call ends at its callee's `hi`; a loop at `(count-1) x period + hi`), `runtime` if unknown.
  The scheduler still reserves a packed call over its whole span, so no schedule changes.

**C1.8 Print and report.** Order of 2.5 (`sys_ast.ml:1231-1239` under the flag). Maintenance with `round_body`
(the helper's formals at 0). Report (also `compile.report.json`): options, compiler commit, md5 of `.qec`,
machine, point and listing, program span, `unreached`, `capacity_fallback`, `qubits_at_machine`,
`limit_bound_events`, and a root pre-check (program printed peaks + blocks x maintenance load against the
machine, the VM's rule `VM:4180-4184`, `4262`): report only, the VM decides.

**Why printed >= measured, and the choice.** Two implementations compute one rule, the VM's default charge:

| Quantity | Compiler | VM | Relation |
|---|---|---|---|
| callee charge | printed peaks | printed peaks over the declared window | same numbers |
| loop of calls | `ceil(S/P)` trips x trip peak | `min(count, overlap, ceil(window/P))` | compiler >= VM |
| span | interval over the box | exact or interval on a sub-box | compiler >= VM |
| window | widened to literals | measured hull | compiler contains VM by C1.7's rule |
| qubits in a loop | scheduler's live count | `overlap x child.peak + (count-1) x retained` (`VM:3546`) | NOT proven |
| items after a varying-length statement | sequential (max) | interval timing may overlap them (sum) | NOT proven |

The last two rows have no dominance proof (the second is why `recursion-share` exists, `sysc_schedule.ml:366-379`),
so the guarantee is the VM's refusal, not construction. Options: (1) a closing step writes the VM's measured
envelope into the specs. Sound (the final default-mode run refuses any number below its measurement, whoever
wrote it), but the printed contract is then not what the scheduler reserved, slack is 0 by construction and
hides every compiler-model defect, and each point costs two or more VM runs (44 points: 100-180 h). (2) The
compiler is the only source. A disagreement is a refusal naming gadget and field, fixed by a general change of
the derivation, at the cost of one compile and one VM run (V6 lists all at once). **Chosen: (2).** Measured
figures serve only the slack report (printed - measured per field; 0 = tight) and the gates.

## 5. (d) Folder stage (me; `program_source.ml` and `sys_ast.ml` carry no claim)

**5.1 `plan()`** (`scripts/program_sources.py:151-204`, `compiler/lib/syntax/program_source.ml:109`): new keyword
argument `layout` (`None` = today's rule, every existing folder unchanged). With `layout='machine'`: the first
block must be `machine`; that block and the `spec` blocks directly after it, up to the first block of another
kind, are the member `NAME.machine`; the plan refuses if one of those specs names a gadget or a program of the
text. Everything else by the existing rule. `plan` returns full file names. Writers pass the layout when the
existing `sources` starts with `NAME.machine`, or on request: `write_program(..., layout=)`, `split --layout
machine`, `Artifact_io.write_file ?layout` (passed under `derive-contracts`; `write_folder`, `program_source.ml:163`).

**5.2 Readers and checkers to update.** `program_sources.py` writers (`:64`, `:212`, `:246`);
`compiler/test/program_source_plan.ml` (both plans on the corpus, both layouts);
`scripts/check_audit_layout.py:35` (one member of another suffix, it is `NAME.machine` and first in `sources`);
`compiler/lib/inputs/system_contracts.ml:54-56`, `:87`, `ftq_vm/sysprog.py:178`, `:294` and
`FormalRV/QParamSpecSys/Core/NamedResourceSpec.lean:9-23` learn `service_window` and `round_body` (Lean in the
next shared build; no Lean module reads a paper listing by path); `docs/design/PROGRAM_STAGE_FOLDERS.md`,
`docs/design/QEC_TO_SYS_PASSES.md`, the stage-folder bullet of `AGENTS.md`, `docs/codemap/areas.json:832-834`;
`.gitattributes`: `-text` for `*.sysprog *.qec *.qppm *.prog *.machine sources` (`ATTACK_feasibility.md:153-156`).

**5.3 Layout (GE2021; Gidney2025 identical with its names, applied by formalrv-0e).**

```
A/GidneyEkera2021/GE2021.sysprog/                  the paper point: members of 2.5
A/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_route100.machine   canonical; = member GE2021.machine
A/GidneyEkera2021/Resource/Reports/PaperPoint/     inputs.ref.json, compile.report.json, vm.json
A/GidneyEkera2021/Resource/Sensitivity/README.md   index: point, changed fields, runtime, verdict
A/GidneyEkera2021/Resource/Sensitivity/<point>/
  GE2021.machine          this point's machine input, canonical (written once by the sweep tool)
  inputs.ref.json         {"path": ".../RuntimeGap/execution.inputs", "md5": ...}
  GE2021.sysprog/         complete stage folder; member GE2021.machine byte-equal to the file above
  compile.report.json     C1.8; for a refused compile {"status": "REFUSED", "message": ...} and no stage folder
  vm.json                 stdout of the VM run: default mode, --require-specs --machine GE2021.machine
```

`<point>` = the 47 names of `sweep_v2/results.json` other than `base` (43 with a listing, 4 refused by the
compiler). Gidney2025 has no `--point` today (`scripts/regenerate_paper_listings.py:54-59`); it needs one.
All listings are stored: about 6,200 files, 313 MB of working tree, 4.4 MB of pack (`folders.md` (e)).

**5.4 Layout check extension** (`check_audit_layout.py`, new walk over `Resource/Sensitivity/*/` and
`Resource/Reports/PaperPoint/` of each paper): exactly the entries above; machine file byte-equal to the member;
`inputs.ref.json` md5 = the file's; `compile.report.json` md5s = machine, inputs, joined listing; `vm.json`:
`require_specs` true and `listing_md5`, `inputs_md5`, `machine_input.md5` equal to the same three; gadget members
without a spec member = report `unreached` = VM `unreached_gadgets`; status `ERROR` only if the index says refused.

## 6. (e) Gates and mutant controls

Byte identity (all stages): build the snapshot (old) and the patched (new) binary in private `dune --root`
folders; run both with no new option on the corpus (`scripts/check_staged_corpus.py`'s cases, `compiler/test`,
`ftq_vm/listings`, `specs/*_exp`); compare md5 of every listing and VM JSON minus `cpu_seconds`. Paper listings:
option-off compile against md5 `c43296e0...` (GE2021) and `62c276ff...` (Gidney2025, by 0e).

| Stage | Gate (must pass) | Mutants (must be refused with the named code) |
|---|---|---|
| V1 | old/new JSON equal on the corpus | `q_formal_offset_q`, `q2_formal_offset_route` |
| V2 | option off: equal | `a_uncalled`, `a2_zero_trip` -> `UNCHECKED_SPEC`; `m_nospec_leaf*`, `o_qonly` -> `MISSING_SPEC`; `b_runtime_expr` -> `SPEC_NOT_CONSTANT`; a spec with `qubits_min` -> `UNCHECKED_FIELD`; each of the three switches -> `MODE` |
| V3 | option off: equal; canonical file accepted | each of the 16 machine fields and one factory field changed; member with one byte changed -> `MACHINE_MISMATCH` |
| V4 | field absent: equal; `d_tight_default` with the measured window validated and root routing <= 80 | `lo + 1`, `hi - 1`, `hi > runtime` -> `GADGET_WINDOW`; window on `spec program` -> `SPEC_FIELD` |
| V5 | line absent: equal; `CallProjection/nested` with the line validated | `mt_zero` (loads 0), `round - 1`, `block_qubits - 1`, `measure_qubits` below peak -> `MAINTENANCE_ROUND` |
| F1 | OCaml and Python plans equal on the corpus in both layouts; join md5 = text md5 | a gadget spec directly after the machine line -> plan refusal |
| C1 | option off: md5 equal; option on, same limits: every gadget body md5 equal to option off; on three corpus examples the VM (`--require-specs --machine`) validates | per gadget and field with measured value m > 0: field := m - 1 refused; field := m validated (scope of `ATTACK_soundness.md:173-175`); script under `scripts/vm_audits/`, skipped without a VM binary |
| G0 | on the compiled GE2021 folder, the one-call extracts `relocMajChain`, `unaryQROMSegCoh`, `gLaRwAtLoaded` (`vm_exp/tighten_iter.py`, `try/tighten_iter_long.py`; under 1 GB, 45-90 s each) validate with `--require-specs` semantics | the six-gadget `relocMajChain` subtree, every field m - 1 |
| G1 | `limit_bound_events` all 0 or bodies diffed; full VM run `RESOURCE_VALIDATED`; layout check | `surfaceRound` routing, `spacelikeTrip_cuccaroMAJ` qubits, `relocMajChain` window `hi`, each m - 1; deleted spec member; machine member `decoders - 1` |
| G2 | layout check per point | none new (V3 and V2 run at every point) |

Refusal rule for G1 and G2: no contract is edited by hand, no mode is switched, no measured value is copied
into a listing. A gadget refusal is a derivation defect (fix C1 generally, recompile); a root refusal is a result.

## 7. (f) Installation order and who applies what

| # | Stage | Applies | Cost |
|---|---|---|---|
| 1 | Baselines: corpus md5 with the snapshot binaries, kept in scratch | me | minutes |
| 2 | V1, V2, V3 | formalrv-0e (reviews and installs my diff, or writes it) | corpus only |
| 3 | V4, V5, V6 with the reader updates of 5.2 for the two new syntax items | 0e (VM); me (Python VM, input parser, Lean reader, docs) | corpus only |
| 4 | F1 and the layout check | me | corpus only |
| 5 | C1 (boxes, printed table, window, print order, report), rebased on 45's next commit | formalrv-45 | corpus only |
| 6 | G0, G1: canonical `paper_route100.machine` (45's claim), one compile (13-17 min, 4 GB), extracts, one VM run (70-120 min, 4.6 GB, alone) | me, with 45 for `RuntimeGap/**` and `regenerate_paper_listings.py` | about 2 h per attempt |
| 7 | G2: 43 compiles (9.6 h measured) and 43 VM runs (52-88 h), one at a time; 4 refusal folders | me | 3 to 4 days |
| 8 | Gidney2025 paper folder and its sweep, same layout | formalrv-0e | its own runs |

CainXu2026 (formalrv-8e) follows when its owner recompiles with the option; nothing here touches it.
45 and 0e receive each hunk as a diff against the snapshot sha1 above, with the patched file.

## 8. What stays not tight or not proven, stated plainly

- `qubits` of a unit listed under `qubits_at_machine` is sound and loose. Callers never use it (`VM:2896`).
- A constant is a maximum over instances; a proof holds at the called instances of this point only.
- A caller still reads the callee body's retained storage, ports, record windows and classical-memory peaks
  (`VM:3795` replaces only `services` and `busy`): encapsulation holds for services, window and span.
- Factory internals and the missing routing load of background maintenance are modelling inputs, not checks.
- Default mode has never completed on the full listing (the probe in `specs/probe` is still running).

## 9. (g) Decisions that still need the owner

| # | Decision | Recommended default |
|---|---|---|
| 1 | Maintenance: VM-checked through the new line `round_body` (language addition, 4 readers), or authored in the `.machine` file and labelled unchecked | `round_body` |
| 2 | Routing of background maintenance stays undeclared and is not compared by V5 | keep (decision of 2026-10-04); the verdict JSON says so |
| 3 | Unreached gadget: body member kept without a spec member, or the unit dropped from the listing | keep the body, no spec |
| 4 | `qubits` printed at the machine's value where the compiler has no literal bound, listed in the report | accept for the first installation; tightening is a separate compiler item |
| 5 | Root refused in default mode even with windows | report the refusal; a scheduler that reserves the maintenance load is a separate, figure-changing item |
| 6 | Qubit budget default = the machine's qubits; if `limit_bound_events` is not 0 the bodies and the 16.304 d figure may change | accept the machine's qubits as the rule and report the new figure |
| 7 | Spelling `service_window: <lo> .. <hi> ns`; later `<service>_window` | as written |
| 8 | Paper-point report and verdict under `Resource/Reports/PaperPoint/` (the paper root may hold only stage folders) | as written |
| 9 | `.gitattributes -text` for stage files and `.machine` | yes |
| 10 | V6 collect mode in the VM | yes |
| 11 | G2 order and cost (3 to 4 days of sequential runs; the four measured-mode sweep verdicts are redone) | base first, then the points the gap report cites |
| 12 | Gidney2025 gets an execution point file as a compiler input | yes (0e) |
