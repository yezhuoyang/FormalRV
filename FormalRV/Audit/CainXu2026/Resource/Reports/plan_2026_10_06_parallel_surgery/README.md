# Plan 2026-10-06: high-rate (parallel) surgery as a first-class `.qec` construct

Status: **design for owner review; nothing built.** No compiler, lake or VM was run for anything in this folder.
Every number is MODEL (arithmetic on read values or on bit-mask computations).

Owner decisions behind it (2026-10-06): try parallel lattice surgery by a general pass that follows the authors'
cited construction where one exists; state high-rate surgery syntactically at the `.qec` layer; charge every
operation and ancilla; report what the paper leaves unstated as the paper's gap; design to the owner before any
build.

Context: item A1 ("parallel surgery", OPEN) of
`../CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md`; fix plan `../plan_2026_10_05/`.

## Read first

| File | Content |
|---|---|
| `DESIGN_parallel_surgery.md` | The design, revision 2. Starts with a one-page summary for the owner. Section 9 lists the open questions and the 16 decisions needed. Section 10 is the review log (54 findings and their resolutions). |

## Notes (`notes/`)

| File | Content |
|---|---|
| `R1_paper_claims.md` | What Cain-Xu 2026 asserts about parallel surgery, with line numbers |
| `R2_cited_constructions.md` | The cited constructions: measurement sets, ancilla systems, rounds, hypotheses LP24 may not meet |
| `R3_lp24_and_compiler.md` | LP24 logical supports; the current `.qec` grammar; how a measurement is lowered today |
| `R3_lp24_stats.py` | Loader and overlap statistics of the LP24 rows (bit masks; reads the stage through `scripts/program_sources.py`) |
| `R4_program_demand.md` | Where the program needs same-block parallel measurements, and a runtime model. Its table 4.3 is uncalibrated: at t = 1 it is 1.9 to 7.5 times below the compiled adder (design section 5). |
| `R4_program_demand_model.py` | The arithmetic of R4 |
| `D_support_hypergraph_size.py` | Sizes of the support-hypergraph skeleton for single-type prefix sets on one LP24 block. These are not program windows (design section 2.6). |
| `REVIEW_qec-correctness.md` | Review 1: 1 blocker, 8 major, 9 minor |
| `REVIEW_audit-honesty.md` | Review 2: 2 blockers, 10 major, 7 minor |
| `REVIEW_compiler-feasibility.md` | Review 3: 5 blockers, 9 major, 3 minor |

## What is not in this folder

- No `.qec`, `.sysprog` or machine file. The syntax examples are inside the design document only.
- No script for table C of the design (bridge weights): it was computed inline for revision 2 and is to be redone
  as part of experiment X1.
- The results of phase 0 (experiments X1 to X6, studies V0 to V2). They will be added here when run.

## Not resolved by the design

- How the two VMs treat a block inside a surgery window (study V0, decision D4).
- A finite machine file for CainXu; on the current one no limit binds (decision D5).
- The sizes of the program's real windows, bridges and frames (experiment X1).
- The frame rule of design section 2.4, which is new in revision 2 and unreviewed.
- The fault distance of any merged code: unclaimed in every case.
- Two cited papers that carry the paper's size claims are not in `Library/` and are unread.


## Revision 4 (2026-10-06): fault tolerance out of scope

Owner rule: "We don't need to consider fault tolerance". The design is at revision 4: the system with one
layer is the artifact, no distance is claimed, weights are a cost and not a refusal. Where this README says
"revision 2" or lists the fault distance among the unresolved points, the design's section "Revision 4"
governs.

| File | Content |
|---|---|
| `DESIGN_parallel_surgery.md` | revision 4; owner summary first; change log in "Revision 4 (fault tolerance out of scope)"; reduced decision list in section 9.4 |
| `phase0/GATE_rev4.md` | the phase 0 gate under the rule: remaining criteria, verdicts, obligations, the filled gap statement, the reduced decision list. `phase0/GATE.md` is the record of the gate as first run |
| `phase0/X7_text_size.md` | phase 0b: text size without thickening and five ways under a cap; recommends an orbit basis with whole-orbit windows |
| `phase0/X7_text_size.py`, `phase0/X7b_orbit_padding.py` and their `.out.txt` | the scripts and their printed output (small Python, under 0.6 GB) |

## Phase 0 (2026-10-06)

`phase0/GATE.md` is the gate verdict; the design is at Revision 3 (after phase 0). Items X1, X2 (with X5), X4, X6, V0, V1, V2 and REF each have a verified report in `phase0/`, with their scripts. `phase0/STAGED_COMPILER_OWNER_points.md` and `phase0/VM_OWNER_points.md` are the two lane owners' inputs. The gate did not pass as designed: see GATE.md sections 1, 2 and 5 (decisions N1-N12).
