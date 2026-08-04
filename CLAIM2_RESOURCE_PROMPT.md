# TASK: Close CLAIM 2 of the Gidney 2025 formalization — full resource vector on the value-bridged efficient oracle

You are a fresh agent with no prior context. Your job is to produce a FULL resource vector (T, Toffoli, CNOT, measurement, depth, qubit) on a well-defined Gidney2025 SYNTACTIC circuit, so that the resource vector is carried by the SAME object (or a same-value GAP-1-bridged object) as the Gidney2025 semantic success proof — exactly mirroring how CainXu2026 already did this.

Repo root: `c:\Users\yezhu\Documents\FormalRV` (git repo, current branch `audit/ge2021-eh-oracle-m1`). Lean 4 + Mathlib project built with `lake`. All paths below are absolute-from-repo-root; convert to absolute Windows paths when you open files.

## HARD USER CONSTRAINTS — READ FIRST, THESE OVERRIDE EVERYTHING

1. **REUSE, DO NOT REDEFINE.** You must reuse the CainXu2026 resource-ledger infrastructure AND the shared `FormalRV/Resource/` count layer. You may NOT define any new resource-count function or any new resource vector type. If you find yourself wanting to write a new `countXxx`, a new record with gate-tally fields, or a paper-local tally framework — STOP. That is forbidden and is the exact anti-pattern this task exists to avoid. The ONLY shared vector type is `RVec` and the ONLY folds are `uRVec` / `comRVec` (see catalog below).

2. **MIRROR THE CAINXU LEDGER PROOF STRUCTURE.** Follow the same 8-step skeleton CainXu2026 used: (build Com circuit) -> (prove BaseComWellTyped) -> (comRVec structural fold) -> (decompose by `comRVec_useq` / `comRVec_embedU`) -> (substitute Gate-level counts via `uRVec_toUCom`) -> (close per-cascade closed forms by induction) -> (combine) -> (extract per-field corollaries) -> (assemble the ledger tuple). Do not invent a new proof architecture. Avoid redundant work: if a closed form already exists (e.g. the measured-adder core `comRVec_gidneyAdderMeasuredPhys`), reuse it rather than re-deriving.

3. **THIRD-PARTY AND SHARED INFRA IS REUSABLE.** Mathlib, `FormalRV/Framework/`, `FormalRV/Resource/`, and the CainXu2026 ledger files are all fair game to import and reuse. Only NEW resource counters/types are forbidden; NEW circuit definitions and NEW closed-form LEMMAS about existing shared counters are expected and fine.

## STEP 0 (MANDATORY, BLOCKING): READ-ONLY SCOPING REPORT FIRST

Before you build ANYTHING, produce a read-only scoping report. Do NOT write any `.lean` file, do NOT run `lake build`, until this report is done and its conclusion is recorded. The report must:

- Open and read each object/file listed in "GROUNDING" below and confirm the names/line-ranges still match (the repo moves; verify, do not trust).
- Classify EACH of the six resource axes (T, Toffoli, CNOT, measurement, depth, qubit) for the chosen target object into exactly one bucket:
  - **REUSABLE-GLUE** — a shared counter exists and a closed form is derivable by the CainXu mirror pattern with only new lemmas (no new counter).
  - **GENUINELY-OPEN** — no shared counter or no closed form is reachable without solving a named sub-problem. Name the exact sub-goal (see "HONEST STOPS" for the known ones).
- Decide the target object (see "OBJECT-MISMATCH RESOLUTION"). State explicitly, with file+line evidence, that the object you will count is the value-bridged EFFICIENT object, not the exponential SELECT and not the disconnected schedule formula.
- End with a go/no-go: which axes you will close this session, which you will honestly stop on and name.

Deliver the scoping report as plain text in your final message (do NOT write it to a `.md` file — the user has a standing rule against report/summary `.md` files).

## THE THREE OBJECTS AND THE MISMATCH (why naive counting is wrong)

There are THREE distinct Gidney2025 circuit objects. They are NOT interchangeable:

- **Object 1 — SEMANTIC / exponential SELECT.** `selectTruncEHModexpOf` (`FormalRV/Shor/CFS/SelectTruncEHModexp.lean:74`, type `Gate`, exponential 2^(nx+ny)-branch SELECT) and its wrapper `ehPeriodFindingCircuitBR` (`FormalRV/Shor/CFS/EHPeriodFinding.lean:75`, type `BaseUCom`, adds two bit reversals + two-register IQFT). Semantically correct, but resource-INFEASIBLE: the exponential SELECT has NO single closed T-count. DO NOT try to count this object. `Gate.tcount selectTruncEHModexpOf` is not closable — the per-branch cost varies.

- **Object 2 — EFFICIENT / polynomial coherent (THIS IS YOUR TARGET).** `ehCoherentModexpOracle2` (`FormalRV/Shor/CFS/CombineExpBridgeCapstone.lean:110`, type `Gate`, noncomputable, `Gate.seq (ehResidueStage ...) (loop4Routed ...)`). Pure Gate-level, reversible, measurement-free, polynomial (no exponential branching). Its VALUE on the physical clean seed is PROVEN equal to Object 1 by the GAP-1 bridge `ehCoherentModexpOracle2_seed_bridge` (`CombineExpBridgeCapstone.lean:121`, UNCONDITIONAL, no residual hypothesis). This is the object whose resource vector you must produce.

- **Object 3 — DLOG variant.** `ehCoherentDlogModexpOracle` (`FormalRV/Shor/CFS/EHDlogOracleWeld.lean:85`, type `Gate`). Value bridge only closes IF `hstageDlog` (EHDlogOracleWeld.lean, the 7-gate stage equality) is proven — it is NOT. Do NOT pick this object; its value bridge is open.

**MISMATCH RESOLUTION (do this):** Count Object 2 (`ehCoherentModexpOracle2`) — the value-bridged efficient oracle — NOT Object 1 (exponential, uncountable) and NOT a disconnected paper-schedule formula. Two existing files count the WRONG objects and are NOT your deliverable:
- `FormalRV/Audit/Gidney2025/ToffoliReproduction.lean` — counts an EGate-level Babbush schedule reconstruction (`gidney2025_toffoli_rsa2048 = 8503395697`), a DIFFERENT object from the coherent oracle. It is a schedule formula, not the counted circuit.
- `FormalRV/Audit/Gidney2025/GAP2ResourceCount.lean` — counts the coherent dlog gate with only a LOWER BOUND (`coherentMulStep_tcount_lower`) + a per-prime numeral (`dlogLoop1_tcount_paperPrime = 476364`); it is explicit that no closed exact form exists yet.

**SAME-OBJECT DISCIPLINE (the crux of Claim 2).** The resource vector you produce must be about the SAME `Gate`/`BaseUCom` object that the success proof rides, welded through the GAP-1 seed bridge. Concretely, the deliverable ledger tuple must conjoin, about ONE named object:
- (SUCCESS) the value equality `ehCoherentModexpOracle2_seed_bridge` (or a lemma that consumes it) — the efficient oracle behaves as the semantic SELECT on the seed;
- (RESOURCE) the `comRVec`-computed resource vector of the SAME `ehCoherentModexpOracle2` lifted into `BaseCom` via `Com.embedU (Gate.toUCom dim ehCoherentModexpOracle2)`;
- (WELL-TYPED) `BaseComWellTyped` of that same lifted object.
Do NOT count a re-typed or renamed twin. The lift `Com.embedU (Gate.toUCom dim g)` is the SAME object CainXu counts — that is how a Gate-level circuit enters the `comRVec` fold (see `uRVec_toUCom` bridge). Keep the lift identical between the success side and the resource side.

**AUDITOR ADDENDUM 4 (reach goal — weld to the actual Claim-1 success, not just the seed bridge).** The certified Claim-1 end-to-end capstone is `ge2021_ekeraHastad_expectedShots_endToEnd` (`FormalRV/Audit/Gidney2025/EHWeldedExpectedShotsEndToEnd.lean:53`) — the theorem that the circuit factors RSA-2048. IF it is feasible (more than glue is acceptable to skip), conjoin THAT capstone into your ledger *through* the seed bridge, so the ledger literally states "the object that factors RSA-2048 has this resource vector." If welding the full capstone is more than glue, the seed-bridge value equality is the acceptable minimum SUCCESS conjunct — but note explicitly in your report which one you achieved, because welding to the real success capstone is what makes success-and-resource genuinely ONE object.

## EXACT REUSABLE FUNCTIONS AND TYPES (the ONLY ones you may use — do not add to this list)

Shared vector type and folds (all in `FormalRV/Resource/BaseComResourceVector.lean`):
- `structure RVec` (line 89) — the ONLY resource vector type. 10 fields: `t, s, h, x, idc, cnot, oneQ, gates, meas, ambientWidth`. Deriving Repr/DecidableEq. Additive monoid on time fields, `Nat.max` on `ambientWidth`. `RVec.physical` (zeros idc, subtracts from oneQ/gates). `RVec.otherOneQ` residual.
- `uRVec : BaseUCom dim -> RVec` (line 349) — leaf fold for unitary circuits.
- `comRVec : BaseCom dim -> RVec` (line 398) — the density-circuit fold. THIS is the master counter. Fields carry T/Toffoli(=7T)/CNOT/H/X/S/meas/gates/ambientWidth.
- `comEraseId : BaseCom dim -> BaseCom dim` (line 1017) and `comRVec_comEraseId_eq_physical` — identity-erased physical projection.
- `comSupportWidth : BaseCom dim -> Nat` (touched-wire span, NOT in RVec).

Gate-level shared counters (do NOT redefine):
- `FormalRV/Resource/GateCount.lean`: `countT`, `countCNOT`, `countToffoli`, `countX`, `countI`, `gateCount`, `depth`, `width`. Key facts: `countT_eq_seven_countToffoli`, `countT_eq_tcount`, `depth` (Gate-level sequential depth via `seq`-sum), `width` (max touched index+1).
- `FormalRV/Resource/UComCount.lean`: `oneQCountU`, `cnotCountU`, `gateCountU`, `widthU`, `supportWidthU`, `hCountU`, `xCountU`, `idCountU`, `sCountU`.
- `FormalRV/Resource/BaseComTCount.lean`: `comTGateCount` (literal-T BaseCom walk), `tGateCount_toUCom : tGateCount (Gate.toUCom dim g) = Gate.tcount g`.

Bridges / compositional lemmas (reuse, do not reprove from scratch):
- `comRVec_embedU : comRVec (Com.embedU u) = uRVec u` (line 409).
- `comRVec_useq : comRVec (Com.useq a b) = comRVec a + comRVec b` (line 412).
- `uRVec_toUCom_t/_s/_h/_x/_idc/_cnot/_oneQ/...` (lines ~744-950) — the Gate->RVec bridge; e.g. `uRVec_toUCom_t` gives `.t = 7 * countToffoli g`, `uRVec_toUCom_cnot` for CNOT. `uRVec_toUCom_CCX/_CX/_X` are the per-gate leaves (CCX = 7T/2H/6CNOT/15 gates).
- `comRVec_t_eq_comTGateCount` (line ~660) — no-drift literal-T consistency.
- `RVec.sum_t/_s/_h/_x/_cnot/_oneQ/_gates/_meas` + `RVec.sum_ambientWidth_le` — Finset.sum field projections (for folds over `range M` in the exponentiation loop).
- Well-typedness transport: `FormalRV/Resource/ShiftWellTyped.lean` — `wellTyped_shiftUCom`, `baseComWellTyped_shiftCom`.
- `HasResourceCount` typeclass (`FormalRV/Resource/Interface.lean`) if you need the unified cnot/gates/qubits interface.

CainXu2026 ledger template to MIRROR:
- `FormalRV/Audit/CainXu2026/PhysCoreFieldLedger.lean:740` `cainxu_compiled_unconditional_ledger` — the 14-ish-conjunct tuple (SUCCESS + FACTOR + physical RVec identity + BaseComWellTyped + per-field E-T/E-CNOT/E-H/E-X/E-S/E-MEAS/E-ONEQ/E-GATES closed formulas + support-width + ambient-width). Copy its SHAPE.
- Measured-adder core closed form to reuse as a worked example of the induction: `comRVec_gidneyAdderMeasuredPhys` and its per-field corollaries `comRVec_gidneyAdderMeasuredPhys_{t,s,h,x,idc,cnot,oneQ,gates,meas}` (in `PhysMeasuredAdderCount.lean`, sections 5-6). These show the exact `comRVec_useq` + `uRVec_toUCom` + induction pattern you will mimic on the coherent oracle's cascade.

## TARGET OBJECT AND ITS IR LEVEL (state this in the scoping report)

Target: `ehCoherentModexpOracle2` at `FormalRV/Shor/CFS/CombineExpBridgeCapstone.lean:110`, IR level = **Gate** (pure reversible, no measurements). To enter the `comRVec` fold it is lifted to `BaseCom` as `Com.embedU (Gate.toUCom dim ehCoherentModexpOracle2)`; the RVec is then `comRVec (Com.embedU (Gate.toUCom dim ehCoherentModexpOracle2)) = uRVec (Gate.toUCom dim ehCoherentModexpOracle2)`. Because it is measurement-free, `.meas = 0` and depth is Gate-level sequential (`Resource.depth` on the Gate). Its structure is `Gate.seq (ehResidueStage ...) (loop4Routed ...)` where `ehResidueStage` = 5 `Gate.seq` layers (combineExp; gatherExp; coherentResidueVec; gatherExp; uncombineExp).

## THE 8-STEP MIRROR (do these in order, one file, incremental `#verify_clean`)

1. **Build/name the Com object.** Define (NEW circuit def is allowed) the lifted `BaseCom` object `ehCoherentModexpOracle2Com dim ... := Com.embedU (Gate.toUCom dim (ehCoherentModexpOracle2 ...))`. This is the SAME object the seed bridge speaks about (weld via `Gate.toUCom` applied to the identical `ehCoherentModexpOracle2`).
2. **Prove `BaseComWellTyped`** of that object (mirror `baseComWellTyped_gidneyAdderMeasuredPhys`; `embedU` of a well-typed UCom is well-typed; use `wellTyped_shiftUCom` if the layout shifts sub-wires).
3. **Compute `comRVec`** via `comRVec_embedU` -> `uRVec (Gate.toUCom dim ...)`.
4. **Decompose** the Gate `Gate.seq A B` through `uRVec_toUCom_*` field lemmas: each field of `uRVec (Gate.toUCom dim (Gate.seq A B))` splits additively (use the seq compositional lemmas `countT_seq`, `countCNOT_seq`, etc., under the `uRVec_toUCom` bridge, or the existing `uRVec_toUCom_*` field extractors composed with Gate `count*_seq`).
5. **Close each sub-gadget's Gate-level count** (combineExp, gatherExp, coherentResidueVec, uncombineExp, loop4Routed) as a closed form in the params, by induction where a gadget is itself a fold. REUSE any existing closed form; only prove new ones for gadgets that lack them.
6. **Combine** the sub-gadget closed forms field-by-field to a single `RVec` record equality (the headline `comRVec_ehCoherentModexpOracle2Com`).
7. **Extract per-field corollaries** `..._t`, `..._toffoli` (= `.t / 7` via `countT_eq_seven_countToffoli`), `..._cnot`, `..._meas` (= 0), `..._gates`, `..._ambientWidth`.
8. **Assemble the ledger tuple** mirroring `cainxu_compiled_unconditional_ledger`: conjoin the SUCCESS fact (seed bridge, or the Claim-1 capstone per Addendum 4), the `comRVec` physical identity (via `comRVec_comEraseId_eq_physical`), `BaseComWellTyped`, and the per-field closed formulas, ALL about the one named object. Discharge any well-typedness hypothesis internally (mirror CainXu's line ~974 internal discharge).

## HONEST STOPS (STOP and NAME the sub-goal; do not fake, do not define a private counter)

**AUDITOR ADDENDUM 2 (the exact honest-stop form).** If an axis is NOT closable by the mirror pattern, do NOT leave a `sorry`, a `native_decide`, or a fabricated numeral, and do NOT spin up a private counter. The correct honest-stop form — the one this repo used for `EHWiringPhiCharSum` before it was proven — is: state the open axis as a `def <AxisName>Obligation ... : Prop` (the precise residual sub-goal), CARRY it as a hypothesis of the ledger tuple, and commit a non-vacuity witness that its type is inhabitable. That keeps the whole ledger `#verify_clean` and honest, with the open axis explicitly a NAMED CARRIED ASSUMPTION rather than a hidden hole. Write the exact residual into the scoping report too. The known-hard axes:

- **Exact coherent windowed-multiply CX and CCX closed form.** The exponentiation is a fold of `coherentMulStep = controlGate (windowedModNMulInPlace ...)`. Its exact T-count needs the SEPARATE CX and CCX counts of the windowed multiply (`controlTcount = 7*#CX + 21*#CCX`). GAP2ResourceCount only has a LOWER BOUND (`coherentMulStep_tcount_lower`). If your target's count reduces to this, STOP: name the sub-goal "exact CX/CCX split closed form for `windowedModNMulInPlace`" — do not invent it. (Note: your primary target `ehCoherentModexpOracle2`'s residue-stage may be closable even if the full dlog exponentiation loop is not — determine this in scoping. If the residue-stage gadgets have exact Gate counts, close those; stop only at the multiply-fold if it appears.)
- **Depth.** There IS a Gate-level `Resource.depth` (sequential). If there is NO parallelism/par notion for the coherent oracle, report depth as the shared `Resource.depth` value (or a closed form of it) and note it is sequential depth, not a scheduled/parallel depth. If a parallel depth is required and no shared par-depth counter exists, STOP and name it — do NOT invent a depth counter.
- **Qubit count.** Use the shared width: `RVec.ambientWidth`, `widthU`/`comSupportWidth` for touched span. If the object's width is `dim` by construction, report `ambientWidth = dim` (mirror CainXu conjunct G) and `comSupportWidth <= dim` (conjunct F). If NO shared width counter fits the object, STOP and name it — do NOT define a private width function.

Being able to write "we close T/CNOT/gates/meas/qubit/depth on the residue-stage but STOP at the multiply-fold CX/CCX split, named as sub-goal X" is a SUCCESSFUL outcome. Faking a closed numeral is a FAILED outcome.

## ANTI-CHEAT GATES (all mandatory)

- **Reuse-not-redefine:** zero new resource-count functions, zero new resource vector types. Grep your new file for any `def count`, `structure .*Vec`, `def .*Count` before finishing — there must be none except reuses/imports.
- **Committed non-vacuity witness (AUDITOR ADDENDUM 1 — CORRECTION).** `ehCoherentModexpOracle2` is **noncomputable** (its `truncSteps` is noncomputable), so `by decide`/`rfl`/`norm_num` on the raw `comRVec ehCoherentModexpOracle2Com` will NOT reduce. Do the witness on the PROVEN CLOSED FORM instead: after proving `comRVec_ehCoherentModexpOracle2Com = { t := f(params), cnot := g(params), ... }`, commit `example : f(<small params>) = <numeral> := by norm_num` (and similarly for the other closed fields), plus an existence witness that the ledger's hypotheses (including any carried open-axis Prop from Addendum 2) are jointly satisfiable at concrete params. A closed-form theorem with no witness is not accepted; a witness that tries to `decide` the noncomputable object will not compile.
- **`#verify_clean`:** gate every headline theorem with `#verify_clean` (axioms subset of {propext, Classical.choice, Quot.sound}); no `sorry`, no `admit`, no `native_decide` in load-bearing proofs. Use `mcp__lean-lsp__lean_verify` on the fully-qualified headline name to confirm (the file must be ASCII for the tool to read it — see next gate).
- **ASCII only:** match the ASCII/style conventions of `FormalRV/Shor/CFS/EHWiringPhiCharSumClose.lean` (open that file first and follow its header/comment/identifier style — it is 0 non-ASCII lines). No non-ASCII anywhere in the file; non-ASCII bytes break `lean_verify` on this Windows setup (the charmap 0x90 crash).
- **Cross-tree from-source aggregate build (AUDITOR ADDENDUM 3 — explicit targets).** The authoritative gate is BOTH aggregate roots, from source, serialized: delete your edited files' oleans first, then `LAKE_JOBS=1 lake build FormalRV.Shor.CFS` and `LAKE_JOBS=1 lake build FormalRV.Audit.Gidney2025`, then confirm strict up-to-date with `lake --rehash --no-build build FormalRV.Shor.CFS` (rc=0) and the same for `FormalRV.Audit.Gidney2025`. A module-target build hides co-import collisions — the aggregate is the real gate. Kill stray workers with `Get-Process lake,lean | Stop-Process -Force` before building; do NOT run two builds at once. (The additional working dir `C:\Users\yezhu\Documents\LeanQEC\verifier-ml\lib` is in scope if a dependency lives there.)
- **No git commit without authorization:** do NOT `git commit`, `git push`, or create a PR. You are on branch `audit/ge2021-eh-oracle-m1`; leave commits to the user. If work merits committing, say so and stop.
- **Record in memory:** when done (or honestly stopped), append the detail to the topic file `C:\Users\yezhu\.claude\projects\c--Users-yezhu-Documents-FormalRV\memory\gidney2025-gap-map.md` (this is the canonical per-layer gap map; the "R" / resource layer is exactly what you touched) and add ONE short (<200 char) index line to `MEMORY.md`. MEMORY.md is already over its size budget, so keep the index line to one line and do NOT bloat it.

## FINAL DELIVERABLE (in your last message, as text — no `.md` files)

1. The read-only scoping report (axis classification + go/no-go + target-object evidence).
2. Absolute paths of any `.lean` file you created/edited.
3. The headline theorem name(s) and their `#verify_clean` status (confirmed via `lean_verify`).
4. For each of the six axes: CLOSED (with the closed form) or STOPPED (with the exact named `def ... : Prop` sub-goal carried as a ledger hypothesis).
5. The non-vacuity witness value(s), computed on the closed form (not the noncomputable object).
6. Confirmation the file builds from source in BOTH aggregate closures (`FormalRV.Shor.CFS` and `FormalRV.Audit.Gidney2025`) with `LAKE_JOBS=1`, `--rehash --no-build` rc=0, and that no new counter/type was defined.
7. Which SUCCESS conjunct you achieved: the seed-bridge value equality (minimum) or the welded Claim-1 capstone `ge2021_ekeraHastad_expectedShots_endToEnd` (reach goal, Addendum 4).

## GROUNDING FILES TO OPEN IN STEP 0 (verify names/lines before trusting)
- `FormalRV/Shor/CFS/CombineExpBridgeCapstone.lean` (target `ehCoherentModexpOracle2` :110; seed bridge `ehCoherentModexpOracle2_seed_bridge` :121; `ehResidueStage` :100)
- `FormalRV/Shor/CFS/SelectTruncEHModexp.lean` (Object 1 `selectTruncEHModexpOf` :74) — for the value bridge only, NOT to count
- `FormalRV/Shor/CFS/EHPeriodFinding.lean` (`ehPeriodFindingCircuitBR` :75) — the BaseUCom wrapper
- `FormalRV/Shor/CFS/EHDlogOracleWeld.lean` (Object 3 `ehCoherentDlogModexpOracle` :85; `hstageDlog` open) — do NOT pick this
- `FormalRV/Resource/BaseComResourceVector.lean` (RVec :89, uRVec :349, comRVec :398, comEraseId :1017, bridges :409-950)
- `FormalRV/Resource/GateCount.lean`, `UComCount.lean`, `BaseComTCount.lean`, `Interface.lean`, `ShiftWellTyped.lean`
- `FormalRV/Audit/CainXu2026/PhysCoreFieldLedger.lean` (`cainxu_compiled_unconditional_ledger` :740) — the template
- `FormalRV/Audit/CainXu2026/PhysMeasuredAdderCount.lean` (`comRVec_gidneyAdderMeasuredPhys` + per-field corollaries, sections 5-6) — the worked induction example
- `FormalRV/Audit/Gidney2025/ToffoliReproduction.lean` and `GAP2ResourceCount.lean` — the WRONG-object precedents (read to avoid repeating; `coherentMulStep_tcount_lower` :90, `dlogLoop1_tcount_paperPrime` :101)
- `FormalRV/Audit/Gidney2025/EHWeldedExpectedShotsEndToEnd.lean` (`ge2021_ekeraHastad_expectedShots_endToEnd` :53) — the Claim-1 success capstone, for the Addendum-4 reach-goal weld
- `FormalRV/Shor/CFS/EHWiringPhiCharSumClose.lean` — ASCII/style reference (0 non-ASCII)
- `FormalRV/Shor/CFS/GIDNEY25_GAP_MAP.md` — the canonical gap map (R layer = your axis)
