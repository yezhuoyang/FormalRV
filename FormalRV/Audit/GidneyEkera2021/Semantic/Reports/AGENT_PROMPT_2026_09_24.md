# GE2021 logical proof assignment

Work in `C:/Users/yezhu/Documents/FormalRV`. Own **GE2021 only**. Continue until
every authored QParamSpec assertion in `FormalRV/Audit/GidneyEkera2021/GE2021.prog`
is proved about its actual parsed gadget/program, or has a precise, evidenced
remaining obstruction. Include full admitted input scope and final outcomes.
The existing coordinating task owns Gidney2025; a separate agent owns CainXu2026.
Do not start additional agents or a parallel proof project.

## Read first and preserve prior work

Read the memory index at
`C:/Users/yezhu/.claude/projects/C--Users-yezhu-Documents-FormalRV/memory/MEMORY.md`,
root `AGENTS.md`, the available Lean skill, and these repository files:

- `FormalRV/Audit/Semantic/Reports/CHAIN_STATUS_PAPERS.md`.
- `FormalRV/Audit/DesignReview_2026_09_04/StrictHoareClosureAudit_2026_09_18.md`.
- `FormalRV/Audit/GidneyEkera2021/Semantic/README.md`.
- `FormalRV/Audit/GidneyEkera2021/Semantic/Reports/GE2021_FAITHFULNESS_GAP_MAP.md`.
- `FormalRV/Audit/DesignReview_2026_09_04/FullChainValidation.json`.

The September 21 validated reviewed minimum is **GE2021 13/36**, CainXu2026 5/64,
Gidney2025 46/52: 64/152 total. These are individually reviewed lower bounds,
not exact counts of all existing proofs or percentages of work completed.
GE2021 has recognized conclusion theorems for all 36 assertions. Some conclusions
are conditional or restricted to prepared inputs; review their exact scope.
The other 23 assertions are unreviewed here, not automatically unproved.

**GE2021's source-bound top-level semantic proof, including its authored outcome,
already exists. Reuse and revalidate it.** The endpoint is
`HoareContractChain.canonical_program_semantic_row_from_proved_contracts` in
`Semantic/Contracts/HoareContractChainMeasured.lean` under this paper directory.
It uses existing modular-exponentiation, preparation and measured-readout proofs.
Inspect its parsed source bindings, environment/array correspondence, declaration
record origin and source requirements; do not replace this work with a new chain.
Old gap-map entries and proof comments may be superseded by later dated evidence.
The shared symbolic-expression refactor still needs fresh aggregate validation.

## Meaning of a completed assertion

Use the maintained QParamSpec semantics and standard Hoare logic. The user removed
mandatory recursive caller-use accounting on September 19. Sound proofs from the
actual lowered bodies remain accepted. Do not restore removed use/citation
checkers or reprove valid mathematics merely to force a parent to cite each
callee's assertion. Conditional lemmas are useful intermediate results; an
undischarged semantic premise is not a complete proof of the source assertion.

For every assertion, identify the parsed source declaration and actual command,
the existing theorem, all binders and admitted preconditions, and the complete
postcondition and outcome. Check spectator correlations, coherent phases,
declaration-derived widths and measurement-record origins, initialization and
cleanup. Derive auxiliary premises from the authored requirements and genuine
parser/context bindings. A local zero-origin or prepared-input theorem is not
automatically the full standalone assertion.

**Every semantic proof obligation must be explicit in QParamSpec in the `.prog`
source.** Do not hide extra mathematical assumptions in a Lean endpoint, assert
the desired conclusion in `requires`, use circular implementation premises, or
count a hand-written replacement command without a checked equality to the
actual parsed command. No `sorry`, `admit`, new axioms, `native_decide`, replacement
interpreters, toy programs, weakened success bounds or unreported restrictions
on inputs. Preserve the paper's circuit family and scale. Do not silently weaken
an assertion to make it provable. Document evidence distinguishing transcription
bugs from paper bugs; state any proposed repair and its scope change explicitly.

## Avoid duplication and shared-tree conflicts

Search existing GE2021, CainXu2026, Gidney2025, QParamSpec and mathematical proofs
before adding a lemma. Reuse the unified symbolic-expression core. Prefer small
adapters or factoring an existing proof once over parallel implementations.
Preserve established Lean namespaces, theorem signatures and sound proof bodies.
Do not create a second Hoare framework, interpreter, census or validation system.

Own changes inside `FormalRV/Audit/GidneyEkera2021/Semantic/` and the authored
GE2021 `.prog` only. GE modules are imported by the other papers: coordinate
source/interface changes before applying them. Read cross-paper files freely;
coordinate with their owner before editing. The Gidney task coordinates shared
framework edits, aggregate imports, `FullChainValidation.json`, global status and
shared census records. Supply paper-specific evidence for one coordinated merge;
do not overwrite global reports concurrently. Do not edit the shared memory index
concurrently; record your handoff in this paper's reports.

An independent resource task owns `.qppm`, `.qec` and `.sysprog`. Do not edit or
regenerate those stages. Physical candidates and resource tests do not certify
these logical assertions. Keep `GE2021.shared.prog` and proof-specific input
files distinct from the 36 main-source assertions, while honoring real imports.
Its separate current handoff is
`FormalRV/Audit/GidneyEkera2021/Resource/Reports/GE2021_HANDOFF_2026_09_24.md`.
Read it for source-boundary coordination; the physical candidate is not covered
by the old proofs merely because the canonical program is proved.

Preserve the dirty shared tree: no reset, clean, stage, commit or unrelated
deletion. Never run `tmp/repair_x_readout_source.py`. Use PowerShell with
`login:false`, Lean **4.29.1**, and `LEAN_NUM_THREADS=2`. Keep new Lean lines at
most 100 characters. No `#` comments in program artifact files. Put scratch
experiments/logs in `compiler/_scratch`; keep proof/report layout and indexes.

## Work and validation sequence

1. Inventory existing evidence for all 36 assertions using the maintained census
   and source-binding machinery. Record exact missing premises; choose a real
   gap. Do not recreate proofs merely because an assertion was not yet reviewed.
2. Close gaps with existing lemmas, preserving complete source scope. Continue
   independent proof work when a build is queued. Leave false or difficult claims
   explicit with a counterexample or precise missing mathematical statement.
3. **Only one cache-mutating build may run across the shared project.** Coordinate
   with the Gidney task before starting any; inspect live processes afresh. At
   handoff a canonical build and queued audit validator already exist. Do not
   kill them, run a competing build, or start another full validation pipeline.
4. After a `.prog` edit, use `scripts/build/build_hoare.py --source-directory
   FormalRV/Audit/GidneyEkera2021` or `--target <module>`. Lake alone does not
   invalidate a `qparmspec_def` reader after a source edit. Use fresh bindings and
   current source bytes, not just archived `.olean` files.
5. Before any completion milestone, coordinate an aggregate build, all expected
   `#verify_clean` checks, a fresh implementation census, and freeze/rehash of the
   aggregate import closure. Use `scripts/surveys/SurveyImplementationCensus.lean` and
   existing analysis tools. Update the paper gap map and design notes; supply
   evidence for `FullChainValidation.json` and `CHAIN_STATUS_PAPERS.md`.
   Run `python scripts/check_audit_layout.py` after layout changes. A known
   unrelated missing `FormalRV/Examples/Shor/Shor_LP2.qppm` binding must be
   reported/checked, not silently restored or bypassed.
6. Report newly closed assertions by name, reused theorems, exact remaining gaps,
   and current validation status. Always distinguish theorem coverage, reviewed
   full-source proofs, and the existing top-level outcome proof. Report global
   status from the latest dated validated evidence; never call a presence census,
   conditional chain or collection of raw lemmas complete paper correctness.

Begin with the inventory and then implement the highest-value actual gap.
