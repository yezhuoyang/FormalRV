# HANDOFF — GE2021 composite value semantics (plan Steps 4–12)

## ⚠★★★★★ OPEN DEFECT — the LIVE measured adder repeats the QROM's Z-basis release (2026-07-30)

Found by a survey workflow, then **verified by hand against the sources** before being recorded.

`gidneyMeasLastRev` / `gidneyMeasInteriorRev` / `gidneyMeasFirstRev` (`GidneyPrograms.lean` ~:110,
:117, :120) each end their carry release with `Circ.mz <carry>` = `measure q q ⨾ cif q (X q)`
(`GateLang.lean:209`) — a COMPUTATIONAL-basis measure-and-reset, no Hadamard.  `gidneyAddMeasured` is
LIVE at ~12 sites in `Gidney2025Paper.lean` (:181, :182, :215, :260-264, :295-298, …).

**The repo already states the correct physics in its own words.**
`Arithmetic/MeasuredAdder/MeasuredAdderDef.lean:32-45`: the measured carry holds `read i ∧ ¬(target i)`
at fire time, so the faithful channel is the NEGATED-input `MeasuredANDNUncompute.measANDNUncompute`
(X-basis measure, fixup `X t; CZ r t; X t`), and *"in the Boolean `EGate` model the net effect of that
channel is `EGate.mz`"*.  The frozen program ships the Boolean model.

**★ Root cause, and why the QROM read could be corrected and this one could not.**
`MeasuredANDUncompute` has the full ∀-superposition ladder (`measAND_branch0`/`branch1` over a
`Finset ι`, `measANDUncompute_perfect`).  `MeasuredANDNUncompute` has FOUR declarations and tops out at
the two-branch `measANDNUncompute_outer` (:183) — **no Finset-family theorem exists for the
negated-input channel at all.**  `unaryQROMSegCoh` rests on `measANDUncompute_perfect`; there is
nothing for the adder to rest on.

**Unblocking increment, in order:** (1) the missing `Finset`-family ladder; (2) prove the carry is
genuinely data-dependent at the `mz` point (the analogue of `ReleaseDefect.release_hypothesis_fails`) —
`MeasuredAdderDef` says so in prose, which is not a proof; (3) only then ship a corrected twin.  Do not
repoint any call site before the twin has a channel theorem.

### ✅ STEP (1) IS DONE — `MeasuredANDNUncompute.lean`, 4 theorems, `#verify_clean`, first build

| theorem | what it gives |
|---|---|
| `measANDN_branch1` | the `Finset`-family lift of `measANDN_branch1_basis` — **the only rung that was actually missing** |
| `measANDNUncompute_perfect` | the negated-input counterpart of `measANDUncompute_perfect`: perfect uncompute on any computed superposition |
| `measANDNUncompute_coherent` | **stronger than the plain file's headline** — two INDEPENDENT families over different index types, no agreement required anywhere, off-diagonal preserved |
| `andn_constraint_differs_from_and` | ⚠ control: at `r = 1, t = 0` the ANDN constraint forces the ancilla `true` where the plain AND forces `false`, so the plain channel cannot be substituted at a carry site |

Branch 0 needed nothing — `measAND_branch0` is generic in the state family and says nothing about the
fixup, so it is reused verbatim; and the diagonal plumbing was already subsumed by
`measANDNUncompute_pure_step₂` at `ψ₁ = ψ₂`.  The only real difference from the plain proof is depth:
the negated fixup is a four-layer walk (`X t; CZ r t; X t; X c`) versus two, so the sum and scalar
distributions run six deep instead of four.

**⚠ Steps (2) and (3) remain open.**  Nothing about the adder itself has been changed, and no call site
has been repointed.

## ★★★★★ MILESTONE — MEASUREMENT DEFERRAL IS A THEOREM (2026-07-30)

`GE2021/Unlookup/Deferral.lean` (13 gates, default heartbeats, three checkers 0).  The shipped
`ge2021Unlookup` emits its measured uncompute in the DEFERRED form — measure every output bit, then
correct, then reset — while every coherence theorem in the repo is stated about the INTERLEAVED
`measBitUncompute`.  `MeasuredRelease.unlk_stages_are_measBitUncompute_deferred` named that gap and
did not close it.  It is closed per bit now:

    deferred_single_wire :  H p ⨾ meas p ⨾ cif p U ⨾ cif p (X p)  ⩮  measBitUncompute dim p U

on the single hypothesis that `uc_eval U` commutes with the projectors at `p`, and
`shipped_unlookup_wire_defers` instantiates it at the gadget's OWN `unlkPos`-derived wire — the index
`MeasuredRelease`'s two `foldl` bodies emit, not a lookalike.

| object | role |
|---|---|
| `LeafBridge.uc_eval_proj_comm` | a gate that does not WRITE the measured wire commutes with its projector — supplies the hypothesis from `Gate.applyNat` |
| `LeafBridge.c_equiv_measure_comm` | hence the measurement defers past it |
| `Deferral.proj_comm` | projectors at ANY two wires commute — **no `p ≠ q` needed** |
| `Deferral.deferred_single_wire` | ★★★★★ the rule |
| `Deferral.shipped_unlookup_wire_defers` | ★ the rule at the program's own wire |
| `Deferral.cifU_comm`, `measBlock_cifU_comm` | the cross-wire bricks |
| `Deferral.uc_eval_app1_proj_comm` | the HADAMARD half — `Gate.applyNat` cannot reach it (H is not basis-preserving); support disjointness can |
| `frame_fails_for_X`, `proj_comm_fails_for_X` | ⚠ negative controls: the frame hypothesis is falsifiable classically AND at the matrix level, so the rule is not vacuous |

### ★★★★★ …AND THE SWEEP-LEVEL LIFT, SAME DAY

`Unlookup/SweepDeferral.shipped_sweep_defers`:

    (∏ₖ H pₖ ⨾ meas pₖ) ⨾ (∏ₖ cif pₖ (U k)) ⨾ (∏ₖ cif pₖ (X pₖ))  ⩮  ∏ₖ measBitUncompute dim pₖ (U k)

at the shipped gadget's own wires, with distinctness DERIVED from the layout parameters rather than
assumed.  Three new modules:

| module | contents |
|---|---|
| `Unlookup/PosDistinct.lean` (6 gates) | `segPos_inj` / `segPos_inj_flat` / `unlkPos_inj` — the layout injectivity, **general at last**: the repo had only `CoherentReader.posSeg_flat_distinct`, a `by decide` at one fixed set of numerals. Two arms, genuinely non-redundant: the segmented arm needs `posStride * segLen ≤ segStride`, which the FLAT reader (`segStride = 0`) violates. Plus a negative control exhibiting an actual wire collision when that hypothesis is dropped. |
| `Unlookup/FoldAlgebra.lean` (5 gates) | `blockProd`, `foldl_acc`, `blockProd_comm`, and `three_sweeps_fuse` — the generic assembly. Reusable at every `Circ.forRange` in the repo, since `toBaseCom` lowers all of them to this same left-nested `foldl`. |
| `Unlookup/SweepDeferral.lean` (7 gates) | `sweep_defers` + `shipped_sweep_defers`, two `rfl` anchors to the frozen gadget's lowered stages, and a JOINT WITNESS that the remaining hypothesis class is inhabited by a non-trivial correction. |

**⚠ WHAT REMAINS, and it is no longer about the deferral rule:** three obligations on the CORRECTION
family — that `maskedPhaseFlips` is supported off the output register.  They cannot even be stated
concretely until `Circ.instantiate` expands the gadget's `call` factors, because `toBaseCom`'s `.call`
arm is `none`.  Everything else (per-bit fusion, all cross-bit commutations, `Nodup`, the fold
assembly, the layout injectivity) is proved.

## ★★★★★ MILESTONE — the value ladder reaches ONE MULTIPLY-ADD PASS (2026-07-30)

`GE2021/Fold/PassValue.ldOnePass_accumulates` — `#verify_clean`, no `sorry`, in the build closure.

    mulAddFold (.lit 2) (windowBody (qromXE ...) ...) , at the LOADED layout, on `Circ.denote`
    ⇒ contiguousDecode of the accumulator AFTER = contiguousDecode BEFORE + Sum_{k<2} word k

New this round, all built:
| object | file | role |
|---|---|---|
| `accumulates_foldRun_mem` | `Contract/Transfer.lean` | the *bounded* accumulation rule; the invariant column had `invariant_foldRun_mem`, the value column did not — that asymmetry was the blocker |
| `mulAddFold_accumulates_inv_lt` | `Fold/Functional.lean` | bounded window-fold accumulation |
| `onePass_accumulates_of_windowInv_lt` | `Fold/TwoPass.lean` | bounded pass rule, running window `m := 0+k` |
| `ldWindow_adds` | `Fold/PassValue.lean` | ★ the per-window value step = `hstep` |
| `ldOnePass_accumulates` | `Fold/PassValue.lean` | ★★★★★ the pass |
| `ldOnePass_trip_count` | `Fold/PassValue.lean` | the fold runs 2x — not the vacuous empty fold |

Why the *bounded* rules were forced: `ld_ctrl_frame_fails_at_window_71` shows `WindowGeom` is FALSE at
window 71 (the sub-tree control IS that window's high power-product base), so the pre-existing forall-k
rules are uninstantiable at the shipped layout regardless of `numWin = 2`.

### ⚠★★★★★ CORRECTION 2026-07-30 — an adversarial audit refuted the headline framing

The entry above originally said the value ladder "reaches ONE MULTIPLY-ADD PASS" with
`ldWindow_adds` as `hstep`.  **That was wrong**, and the audit's two findings are now Lean, not prose:

1. **`ldWindow_adds` is not `hstep` and is applied nowhere.**  Its increment is `c.word % 2^c.W`, which
   reads the state through `c.addr`; `hstep` needs a function of `k` alone.  Its seven hypotheses
   (`hcfg, hs, HL, hready, hno, haug_lt, haug_ne`) are not implied by `hstep`'s single `WindowInv`.
   And `LaPre` has no supplier: `LaPre_of_WindowInv` needs `CfgGeom`/`CfgAt`, which have ZERO
   inhabitants anywhere in the repo.
2. **`hstep` as stated is not satisfiable at a generic nonzero increment.**  `WindowInv` constrains the
   control, addresses, ancillas, ADDEND positions and carry-ins — nothing bounds the accumulator's
   augend.  New in `Fold/Witness` §7:
   * `windowInv_admits_a_full_accumulator` — all nine fields hold at a state with `segReg 3 0 = 15`;
   * `full_accumulator_breaks_the_adder_precondition` — there `segReg + a < 2^4` fails for every `a ≥ 1`;
   * `windowInv_does_not_determine_the_accumulator`.
   The repo already had both halves of the diagnosis: `Preservation.no_overflow_is_implied` (the
   entry-state field is contentless) and `Preservation.postReadNoOverflow_is_refutable` (the real bound
   is refutable at exactly `gSep = 3, pc = 2`).

⇒ **The next obligation is analytic, not clerical:** the fold-level invariant needs the paper's
carry-runway deviation bound at the post-read state.  Until it does, `ldOnePass_accumulates` is a
sound FOLD-COMPOSITION rule, not an arithmetic result.

Other confirmed findings, all now recorded in the module prose: `word` is a free `Nat → Nat` and the
statement mentions no table; the milestone's term substitutes BOTH the loop bound (`.lit 2` for
`.var "numWin"`) and the body; `numWin = 2` has no `.eval shipEnv` anchor anywhere in the repo;
`ldOnePass_trip_count` controls the `.var`-vs-`.lit` hazard and nothing else.

### ★★★★★ NEW, and NOT affected by the correction — `Fold/PassValueLoaded.lean` (14 gates)

The LOAD/ACT/UNLOAD layer, built and clean:

* ⚠★★★★★ `frozen_loadUnload_denotes_as_identity` + `value_on_the_frozen_body_forces_zero` —
  `Circ.denote` sends `.call` to the identity, so the FROZEN five-call `gLaRwAtLoaded` body denotes as
  `id` and any "the frozen body adds `v`" theorem forces `v = 0`.  This is why a `denote` value theorem
  must be about the expansion — and the identification of the adapter term with
  `expand ge2021Gadgets fuel (call "gLaRunwayAt" …)` is NOT proved anywhere (`unaryQROMSeg` recurses,
  so `expand` runs out of fuel; it needs `expandAt`).
* `loadUnload_accumulates` — a value theorem crosses the palindrome given two ∀-state accumulator
  frames; `ldLoadExp_frames`/`ldLoadMul_frames` DISCHARGE those at the shipped layout (accumulator
  `< segBase 3 2 = 18`, address zone `≥ 40`).
* `LoadedWindowStep` (4 named fields) + `loadedPass_accumulates` — the pass over the five-factor body.
  Two fields discharged, two carried: `loads_establish` and `inner_adds`.
* `ldLoad_is_program_anchored` — the numeralized destination IS `loadedAddrE` at `fullEnvG`, at
  `j < 2`.  ⚠ ∀-`j` is NOT provable by `rfl`/`simp`/`norm_num` (measured); the `List.find?` stays
  stuck under a symbolic multiplier.

### ★★★ NEW — `Fold/Witness.lean` §6 (non-vacuity of the OUTER quantifier)

`ldOnePass_hypothesis_class_is_inhabited`, `ldOnePass_witness_accumulator_is_zero` (entry decode
`= 0`), and `ldOnePass_at_the_witness` — the milestone instantiated at a concrete state, concluding
the bare sum.  This is real and survives the correction; it is about the ∀-`s` quantifier only.

### ★★★★★ THE REPAIR — `Fold/RunwayHeadroom.lean` (4 gates) + `Fold/Witness` §8 (3 gates)

The defect above named an accumulator bound as the missing condition.  It is **one bit per segment**:

* `RunwayClear gSep pc f` — the TOP bit of each segment's augend register (the runway,
  `cuccaroAdder.augendIdx (segBase gSep m) gSep`) is clear.
* `postReadNoOverflow_of_runwayClear` — that alone DISCHARGES `PostReadNoOverflow`, i.e. the whole
  `hno` slot of `gRunwayAdd_accumulates`, **at every parameter**.  Two halves: a clear top bit drops
  the augend to `< 2^gSep` (`decodeReg_succ_of_top_false`), and the addend digit is `gSep` bits
  (`decodeReg_lt`).  No analysis, no bound on the word, no bound on the window count.

Attributable controls, in `Witness` §8:

| theorem | content |
|---|---|
| `shipped_WindowInv_and_RunwayClear` | the strengthened bundle is JOINTLY satisfiable at `wState` |
| `runwayClear_rejects_the_full_accumulator` | ★ the new field FAILS at exactly §7's counterexample (segment 0's runway is wire 7, which that state sets) |
| `shipped_PostReadNoOverflow` | the adder's precondition DELIVERED at the witness, from the field rather than assumed |

⚠★★★★★ **And the honest limit, proved:** `one_add_can_consume_the_runway` — a segment at
`2^gSep - 1` plus an addend of `1` gives `2^gSep`, whose bit `gSep` is SET.  So `RunwayClear` is
**not inductive** and cannot become a tenth `WindowInv` field.  Bounding the deviation ACCUMULATED
over the whole fold is Gidney–Ekerå's own approximate-adder analysis and is still open.
`the_consuming_add_does_not_overflow_the_segment` records that the consuming add is still in range —
the runway absorbs the carry once, which is why deviation accumulates instead of failing immediately.

⇒ Net effect: the gap moved from *an unstated hole in an obligation bundle* to *one named field about
one wire per segment, whose consequence is discharged and whose non-inductiveness is proved*.

### ★★★★★ AUDIT FINDING #2 CLOSED — `LaPre` NOW HAS A SUPPLIER (`PassValue` §4, 6 gates)

The audit found `CfgGeom` and `CfgAt` had **zero inhabitants anywhere in the repo**, so
`TwoPass.LaPre_of_WindowInv` — the theorem relating the fold-level and window-level obligation layers
— could not be applied at all.  Both are now witnessed at the loaded configuration, ∀-window:

* `ldCfgGeom` — all thirteen layout fields.  ★ The one that is not a "far above" interval argument is
  `ctrl_anc`: `900 = 43 + 12k + i` forces `12k + i = 857`, and `857 % 12 = 5`, which `i < 3` cannot
  reach — the control misses every window's ancilla block by a MODULAR accident, not by a margin.
* `ldCfgAt` — six `rfl`s and the bounded `pos_eq`, via `shipPos_at`.
* `ldLaPre` — `WindowInv` ⊕ `CfgGeom` ⊕ `CfgAt` ⇒ `LaPre`, at every window the fold visits.

⚠ Two Lean traps recorded in the process: `decide` refuses a goal that syntactically mentions
`aenv`/`tOff`/`k`/`st` even when they cannot affect the value (hence `ldCfg_pos`/`ldPos_le` as
separate closed lemmas), and `interval_cases` needs the bound as a NUMERAL, not `(ldCfg …).W`.

⇒ Of the three obstructions between §2 and `hstep`, this closes one.  Still open: the increment is
`c.word % 2 ^ c.W` (state-dependent) and `hno` is at the post-read state.

### ★★★★★ `hstep` REDUCED TO ONE OBLIGATION — `PassValue` §2b/§2c/§3b (7 more gates)

All three obstructions the audit named between §2 and `hstep` are now closed:

| obstruction | closed by |
|---|---|
| `LaPre` unsuppliable | §4 `ldLaPre` (`CfgGeom`/`CfgAt` witnesses) |
| increment reads the state | §2b `ldCfg_word_is_window_determined`: `c.word % 2^c.W = ldWordOf aenv tOff addrVal k`, via `cfg_addr_is_window_determined` + `ldCfgAt` + `WindowInv.addr_pinned` |
| `hready`, `haug_lt`, `haug_ne` | `WindowInv.iter_ready` was a field all along; §2c `ldHaugLt` (interval) and `ldHaugNe` (parity — the augend wires `{1,3,5,7}∪{10,12,14,16}` INTERLEAVE the word positions `{2,4,6,11,13}`, so it is exhaustion over 2×4×5 triples, not an interval bound) |

★★★★★ **`ldOnePass_accumulates_of_hno`** — the two-window fold at the loaded layout raises the
accumulator by `Σ_{k<2} T[tOff + decodeReg id 3 (addrVal k)] % 2^5`, i.e. the PROGRAM'S OWN TABLE at
the pinned addresses, carrying **only** `hno`.  The increment is no longer a free `Nat → Nat`, which
was the audit's finding #9/#17.

⚠ The single residual is the post-read carry-runway deviation bound.  `RunwayHeadroom` reduces it to
`RunwayClear` at that state and proves `RunwayClear` is not inductive — so it is Gidney–Ekerå's
approximate-adder analysis, and nothing clerical is left in this rung.

⚠ Still open above this rung, unchanged: the load/unload wrapper's `loads_establish`; the
`expand`-identification of the adapter term with `call "gLaRunwayAt"`; `numWin = 2` has no
`.eval shipEnv` anchor; two passes → a multiplication; multiplications → the modexp.

### ★★★★★ THE LOADED LAYER: `loads_establish` REDUCED TO ONE FIELD (`PassValueLoaded` §7, 3 gates)

Same move as `PassValue` §2c, one layer up.  The two `copyWindowTo` loads drive exactly three wires,
`{40+12j, 41+12j, 42+12j}`; every other `WindowInv` field names a wire below `18` or the control at
`900`.  So:

* `ldLoads_frame` — the pair frames every wire outside those three, ∀-state.
* `ldLoads_preserve_all_but_addr_pinned` — EIGHT of nine fields transport.
* `shipped_loads_establish` — the `LoadedWindowStep.loads_establish` field, from `addr_pinned` alone.

⚠ One instructive failure recorded in the module: `no_overflow` canNOT be transported by a pointwise
frame, because it reads the accumulator at `fun i => t.1 (i + q)` for EVERY `i`, and a frame above the
address zone is false.  It is derived from `Preservation.no_overflow_is_implied` instead — sound
precisely because that lemma proves the field contentless.

⇒ `LoadedWindowStep` at the shipped layout now needs exactly two things: `hpin` (the loads write
window `n`'s address register — the content of `TwoPass.copyBody_loads`) and the inner value step.

### ★★★ AUDIT FINDING #14 CLOSED — the trip count is anchored (`PassValue` §3c)

`ldTripCount_is_program_anchored`: `(.lit 2).eval … = (.var "numWin").eval shipEnv []`, with
`ldTripCount_anchor_catches_a_change` shadowing `numWin := 4` to show the anchor is live.  Every other
shipped numeral was `.eval shipEnv`-derived; the trip count was the one hand-typed hole.

### ⚠★★★★★ QROM READ DEFECT — FOUND, PROVED, GADGET FIXED, MIGRATION SCOPED (2026-07-30)

**The defect.** `unaryQROMSeg` released its AND ancilla with `Circ.mz` — a COMPUTATIONAL-basis
measure-and-reset — on a wire holding `ctrl ∧ addr_{d-1}`. That measures the address and collapses the
superposition windowed arithmetic exists to carry. **Ours, not Gidney's**: `EGate.mz` is
`Function.update f q false`, a faithful model of the CLASSICAL action only, and the frozen program
encoded the model because `EGate` = `{base, mz, seq}` has no `H` and no `CZ`. Every basis-state rail
here (`applyNat`, `EGate.applyNat`, `denote`) agrees with it EXACTLY, so no check could see it.
GE2021 delegates the read to Babbush §3A and cites `gidney2018addition` for the measured AND.

**Proved** (`ProgramAdapters/GE2021/QROM/ReleaseDefect.lean`): `release_hypothesis_fails`,
`any_two_selected_branches_with_different_addr_decohere`, `andUncompute_preserves_the_branches`.

**Fixed** (`Shor/Program/GidneyPrograms.lean`): `unaryQROMSegCoh`, same parameter list, release =
`H c ⨾ measure c c ⨾ cif c (H addr ⨾ CX ctrl addr ⨾ H addr ⨾ X c)`. Clifford only — Toffoli/T
unchanged. ★ The correction is spelled as the framework's OWN `CZ` (`QuantumGate.lean:171`), NOT as
`Circ.CZ = ctrl (Rz 0)`, which would lower to a five-gate `controlled_Rz(-π)` and leave an unproved
`uc_eval` identity. The residual was removed by choosing the gadget better.

**Both tripwires built** — neither a body edit nor a repoint can now diverge silently:
| tripwire | fires on | file |
|---|---|---|
| `qromLive_eflat_eq_progLive` | `unaryQROMSeg` BODY edit | `QROM/LibraryTripwire.lean` |
| `progLive_is_the_reader_gLaRunwayAt_calls` | REPOINT of `gLaRunwayAt` | same |

⚠ The second closed a real hole: `qromSegBody_is_library` is advertised as the column's anchor but
`qromSegBody` is consumed by NOTHING, while `qromX` — the term ~110 uses depend on — was tied to the
library by nothing at all.

**Leaf chain CLOSED** (`Unlookup/MeasuredRelease.lean`):
`unaryQROMSegCoh`'s release →(`toBaseCom`) `measStep anc (czBody ctrl addr)`
→(`c_equiv`) `measBitUncompute dim anc (BaseUCom.CZ ctrl addr)` →(`rfl`) `measANDUncompute`
→ `measANDUncompute_perfect`: arbitrary superposition, all coherences intact.

**REMAINING, in order:**
1. **Leaf lemma** — SCOPED 2026-07-30 into three steps, and it is smaller than first estimated because
   two of the three are existing lemmas:
   a. `toGate? (qromLeaf …) = some (foldl (fun a k => Gate.seq a (cell k)) Gate.I (range W))` where
      `cell k = if T[tOff+base].testBit (W-1-k) then Gate.CX ctrl (posSeg … (W-1-k)) else Gate.I`.
      ★ `CircBaseComGateFragment.toGate_forRange_foldl` (`:257`) does the loop; only the `ite` cell
      computation is new.
   b. ★ `CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate` (`:533`) carries it to `BaseCom`:
      for any `straightLine` circuit with `toGate? = some g`, `toBaseCom ≡ embedU (toUCom (gateShift off g))`.
      `straightLine` covers `skip/X/CX/CCX/seq/ite` and all three loops — exactly `qromLeaf`'s
      constructors. **Already proved**; built earlier for the density weld and it fits unchanged.
   c. The only genuinely new work: `uc_eval (toUCom (foldl-with-Gate.I …)) = uc_eval (toUCom
      (cx_gates_from_indices ctrl (wordCnotsAt …)))`. The two differ because the fold pads unset bits
      with `Gate.I` while `cx_gates_from_indices` filters them out; equal as unitaries, not as terms.
      Induction with `uc_eval (toUCom Gate.I) = 1`.
   ⚠ `qromLeaf_eflat` does NOT give this — it is `eflat`-of-`toEGate`, a different function from
   `toGate?`.
2. **Node induction** (mechanical): `qromXCoh` mirroring `unaryQROMSegCoh`; five unitary factors by
   `c_useq_congr`, the sixth by `andRelease_c_equiv_measANDUncompute`. Both recursions are
   line-for-line identical.
3. `QROMPosCtx` at the loaded layout: `aIdx d = addrBase + d`, `cIdx d = ancBase + d`,
   `pos = posSeg 2 9 2 3`.
4. Repoint `gLaRunwayAt` + move the QROM column off `EGate` (must happen together).
5. `Gidney2025Paper.lean` reaches the same defective reader through `unaryQROM` at EIGHT sites; a
   GE2021-only repoint leaves it live there.

### ★★★★★ QROM READ — NODE INDUCTION CLOSED (`QROM/CoherentReader.lean`, 2026-07-30)

`qromXCoh_toBaseCom_c_equiv`: the corrected reader's adapter recursion, pushed through
`Circ.toBaseCom`, is `c_equiv` to `MeasuredBabbushReadChannel.unaryQROMPosCoh` — **at every depth** —
with the LEAF as the single carried hypothesis.

★ Before this, NOTHING in the repo related any `Circ` term to `unaryQROMPosCoh`; every mention in the
program layer was a comment. The hard mathematics was ~90% done and the bridge was 0% done.

Three things it had to survive, two of them traps:
* **Association.** `⨾` is `infixr:25`, so `toBaseCom` emits RIGHT-nested `Com.useq` while
  `unaryQROMPosCoh`'s node is LEFT-nested. `useq6_reassoc` bridges it and is **`rfl`** — `c_eval` of a
  `useq` is composition, so both nestings denote the same map.
* **`0 + n` is not `n`.** `toBaseCom` emits `off + q.eval` at every wire and `Nat.add` recurses on its
  SECOND argument. The statement carries `off` and uses `fun i => off + (addrBase + i)`.
* **The witness cannot be inferred.** `refine ⟨_, ?_, ?_⟩` fails — nothing determines the `BaseCom`
  before the goals elaborate. It must be written out.

⚠★★★★★ **AND A LOOKALIKE DEFECT IN MY OWN WORK, FOUND AND FIXED.** `andRelease_c_equiv_measANDUncompute`
was proved about `measStep anc (czBody ctrl addr)` — LEFT-nested at the top — while the frozen gadget's
release was RIGHT-nested `H ⨾ CX ⨾ H ⨾ X`. Different `Circ`s; `toBaseCom` maps `.seq` to `Com.useq`
verbatim, so they lower differently. The proof was correct and the CLAIM about it was false. Fixed by
parenthesising the gadget, and pinned by `MeasuredRelease.qromSegCohBody_is_library` (`rfl`, the whole
body with its release as `measStep ∘ czBody`) plus `right_nested_release_is_not_measStep`, a permanent
negative control holding the old term.

**REMAINING for the QROM read — ONE lemma, and it needs LESS new mathematics than first estimated.**

★ CORRECTED 2026-07-30 (second pass): I first called the `Gate.I`-padding step "the only genuinely new
work". On inspection it is mostly COMPOSITION — five steps, four of them existing machinery:

| # | step | status |
|---|---|---|
| 1 | `toGate? (qromLeaf …) = some (foldl (fun a k => Gate.seq a (cell k)) Gate.I …)` | `toGate_forRange_foldl` (`CircBaseComGateFragment:257`) does the loop; only the `ite` CELL computation is new |
| 2 | carry to `BaseCom` | `toBaseCom_c_equiv_embedU_toGate` (`:533`) — EXISTS |
| 3 | classical equality of the padded fold and `cx_gates_from_indices` | `EGateFlatten.applyNat_eq_of_eflat_eq` (`:141`); `eflat_quotients_association_and_padding` (`:148`) is exactly the padding fact. ⚠ needs a `toGate?`-vs-`toEGate` step — `qromLeaf_eflat` is about `toEGate` |
| 4 | basis action → matrix equality | `matrix_eq_of_basis_action` (`Core/PadAction/CCXToffoliComplete:315`) + `uc_eval_toUCom_acts_on_basis` + `f_to_vec_eq_basis_padEquiv` — all EXIST |
| 5 | equal matrices → `c_equiv` | `c_equiv_refl` |

★ **STEPS 1 AND 2 ARE NOW DONE** (`QROM/CoherentReader.lean`, 2026-07-30):
* `qromLeaf_toGate` — the leaf loop's `toGate?` is the fold of a cell that is one CNOT at
  `posSeg … (W-1-(0+k))` when that table bit is set and `Gate.I` otherwise. `axioms: [propext]`.
  ⚠ The cell MUST be stated at `W - 1 - (0 + k)`: `toGate_forRange_foldl` binds the loop variable as
  `lo.eval + k` and `0 + k` is not defeq to `k`.
* `qromLeaf_toBaseCom_c_equiv` — carried to `c_eval` by `toBaseCom_c_equiv_embedU_toGate`, PURE
  CITATION (the leaf is `straightLine`; the side condition is `by rfl`, and needs `maxHeartbeats`
  raised). ⚠ `gateShift` lives in `GateLang`, not in the fragment module that consumes it.

⚠★ **AND A SECOND CORRECTION TO MY OWN ESTIMATE.** I said steps 3–5 were "composition over existing
lemmas". Checked: they are not.
* `eflat_quotients_association_and_padding` (`EGateFlatten:148`) is a ONE-INSTANCE `by decide`
  demonstration that `eflat` is non-injective — a comment in theorem form, NOT a reusable padding lemma.
* There is NO `toGate? c = some g → eflat (toEGate env aenv c) = eflat (EGate.base g)` anywhere; I
  grepped for it. So `qromLeaf_eflat` (which is about `toEGate`) cannot be reused for the `toGate?`
  side without first proving that reconciliation.

⇒ The remaining `hleaf` step is ONE NEW INDUCTION, either shape:
  (a) `toGate?`→`toEGate` reconciliation for `straightLine` circuits, then reuse `qromLeaf_eflat`; or
  (b) directly, `Gate.applyNat (foldl-with-Gate.I …) f = Gate.applyNat (cx_gates_from_indices ctrl
      (wordCnotsAt pos W Tv)) f` by induction on `W`, then lift by `uc_eval_toUCom_acts_on_basis` +
      `matrix_eq_of_basis_action` (both EXIST).
(b) is the shorter route. Estimate: 30–60 lines, several build cycles. It is bounded, and it IS new
work — the third time this session an "it already exists" estimate of mine needed correcting downward.

**REMAINING for the QROM read — ONE lemma:
`hleaf`: `toBaseCom` of `qromLeaf`'s loop is a fold whose unset bits contribute `Com.cskip`;
`unaryQROMPosCoh`'s depth-0 arm is one `embedU (Gate.toUCom dim (cx_gates_from_indices …))` over the
FILTERED positions. Route: (a) `toGate_forRange_foldl` gives the loop's `toGate?`; (b)
`toBaseCom_c_equiv_embedU_toGate` carries it to `BaseCom` — both EXIST; (c) drop the `Gate.I` padding
under `uc_eval` — the only new work. Then instantiate `QROMPosCtx` and compose with
`unaryQROMPosCoh_channel`.

⚠ TWO SCOPE LIMITS that cap the eventual claim, recorded now: the frozen-AST anchor is
CONFIGURATION-PINNED (`toBaseCom` refuses `.call`; `Circ.instantiate` is fuel-bounded), and
`unaryQROMPosCoh_channel` covers PURE finite basis-superpositions while the live read sits after
measurements. Neither is bookkeeping.

### ★★★★★ QROM READER — SEMANTIC CORRECTNESS CLOSED (2026-07-30)

`QROM/CoherentReader.shipped_reader_channel`: at the shipped GE2021 window, on an ARBITRARY finite
superposition whose branches are clean on the AND ancillas, the corrected QROM reader's density
channel equals conjugation by its reversible twin — coefficients and every cross-branch coherence
intact. **A measurement-bearing gadget, closed.**

Chain (every link now in the tree):
| link | theorem |
|---|---|
| frozen gadget → release = `measStep ∘ czBody` | `MeasuredRelease.qromSegCohBody_is_library` (`rfl`) |
| release → Gidney's AND-uncompute on `c_eval` | `andRelease_c_equiv_measANDUncompute` |
| adapter recursion → `unaryQROMPosCoh`, ∀ depth | `qromXCoh_channel` (no leaf hypothesis) |
| layout | `shipped_QROMPosCtx` (10 decidable fields) |
| ★ the channel | `shipped_reader_channel` |

Leaf support (`QROM/LeafBridge.lean` + `CoherentReader` §2b–§2c):
`qromLeaf_toGate`, `gflat_foldl_seq` (the `Gate` twin of `eflat_foldl_seq`), `gflat_I` (the padding
ERASES ITSELF), `gateShift_zero`, `leafGate_eflat`, `qromLeaf_hleaf`.

★★ **THE REUSABLE WIN:** `LeafBridge.uc_eval_eq_of_applyNat_eq` — two well-typed gates with the same
CLASSICAL action have the same UNITARY. Five lines from `uc_eval_toUCom_acts_on_basis` +
`basis_vector_eq_f_to_vec_nat` + `matrix_eq_of_basis_action`, none of which had been composed. It
upgrades EVERY `eflat`/`gflat` weld in this repo from classical weight to unitary weight — which is
what any measured gadget needs to reach `c_eval`. Use it; do not re-derive per gadget.

⚠ THREE LIMITS, none dissolved by the above:
1. It is about `qromXCoh`, anchored to `unaryQROMSegCoh`. `gLaRunwayAt` still calls the DEFECTIVE
   `unaryQROMSeg`. The repoint is next; both tripwires exist to make it safe.
2. Inputs are PURE finite basis-superpositions. The live read sits after measurements (mixed state).
   No lemma in the repo bridges that.
3. `Gate.WellTyped` per leaf is carried, not discharged.

### ★★★★★ THE QRAM LAYER IS CLOSED (2026-07-30) — both readers, parametrically

| gadget | theorem |
|---|---|
| `unaryQROMSegCoh` (segmented) | `qromXCoh_channel_parametric` — ∀ layout, ∀ depth, ∀ superposition |
| `unaryQROMCoh` (flat) | same theorem at `segLen := W, segStride := 0`; anchored `unaryQROMCoh_is_library` (`rfl`) |
| GE2021 shipped window | `shipped_reader_channel` (an instance) |

Statement: on an arbitrary finite superposition of AND-ancilla-clean branches, the reader's density
channel = conjugation by its reversible twin, coefficients and every cross-branch coherence intact.
Carried: `QROMPosCtx`, `Gate.WellTyped` — per-configuration interval facts.

★ The flat reader came FREE: `unaryQROM` is `unaryQROMSeg` at `segLen := W, segStride := 0`
(`posSeg_flat`), so no separate proof. Paired with `posSeg_flat_distinct` because `segStride = 0` is
exactly the shape that makes a specialisation theorem true and VACUOUS.

### ★★★★★ THE THIRD-LOWERING GAP: CLOSED, AND THE ADDER LEG WITH IT (`QROM/LeafBridge.lean`)

The gap recorded below was closed the same day. Generic fix, not per-gadget:

| lemma | content |
|---|---|
| `toGate?_eq_some_toGate` | on `straightLine`, `toGate? env [] c = some (toGate env c)` — cheap version |
| ★ `toGate?_eq_some_toGate_of_arrFree` | …at ANY `aenv`, given `c.arrSyms = []` — the version that COMPOSES |
| `toBaseCom_c_equiv_of_toGate` / `_arrFree` | hence any `Circ.toGate`-level weld reaches `BaseCom` |
| `toBaseCom_seq_c_equiv`, `toBaseCom_seq3_c_equiv` | sequential composition on the density rail (3-leg form is RIGHT-nested, matching `⨾`) |

⚠ The `aenv = []` version was written first because it is cheaper (`GExpr.eval`'s default `ArrEnv`
makes the two `eval` spellings the SAME term). It cannot compose with the QROM reader, whose leg
carries the table's `aenv`, and **`toBaseCom` has no `ArrEnv`-irrelevance lemma** — `ArrEnvIrrelevance`
covers `denote` only. Found by asking what the legs would need BEFORE composing, not after.

⇒ **`Adder/Adequacy.progAdder_channel`**: the program's Cuccaro adder as a density channel, ONE LINE
via the above. Two of the lookup-add's three legs are now on `c_eval` at a common `aenv`.

### ⚠ (HISTORICAL, now closed) THE GAP — blocked the ADDER leg of the lookup-add

Composing the reader with the adder on the density rail needs the adder as a `BaseCom` channel.
`CircBaseComGateFragment.straightLine_collapses` (`:708`) gives `∃ g, toGate? = some g ∧ toBaseCom ≡
embedU (toUCom (gateShift off g))` — but only SOME `g`. To identify `g` with
`cuccaro_n_bit_adder_full` we have `Equiv.adder_toGate` (`:423`), which is about the TOTAL
`Circ.toGate env c` — a DIFFERENT function from `Circ.toGate? env aenv c` (`GateLang.lean:284` vs
`:989`; the total one takes no `ArrEnv`).

**No lemma reconciles them.** Grepped: no `toGate? c = some (Circ.toGate env c)` anywhere.

⇒ Needed: `toGate?_eq_some_toGate` for `straightLine`, array-free circuits. ~30 lines, an induction
mirroring `straightLine_translates` (`:370`); the `ite` arm must handle `p.eval env aenv` vs
`p.eval env` and the loop arms need fold congruence. Once it exists, the adder leg is:
`straightLine_collapses` + that + `Adder.sumCorrect` — and the two-leg composition (read ⨾ add) is
`c_useq_congr`.

⚠ This is the SAME shape as the leaf's `toGate?`-vs-`toEGate` mismatch: the repo has three gate
lowerings (`toGate`, `toGate?`, `toEGate`) and reconciliations between them are systematically absent.
Worth fixing once, generically, rather than per gadget.

### ★★★★ THE UNLOOKUP, AS THE SPEC WRITES IT (`Unlookup/MeasuredRelease` §5, 2026-07-30)

⚠★ **METHOD CORRECTION FIRST, because it cost a stall.** An audit found a real ancilla-profile
deviation in `ge2021Unlookup`. That is an AUDIT finding, recorded on the gadget. **It is not a reason
to decline to prove.** The frozen program IS the spec; a proof about it is a proof about the spec,
whatever a paper says. I had filed the gadget as "blocked on a paper-faithfulness question" — it was
never blocked. One turn after dropping that conflation the shape was pinned and both provable stages
were lowered.

| theorem | content |
|---|---|
| `ge2021Unlookup_shape` | the SEVEN-factor body, `rfl`, first factor `unlkMeasureAll`, last `unlkResetAll` |
| `unlk_middle_needs_expansion` | the three `call` factors lower to `none` — why only the outer two are provable as written |
| `unlkMeasureAll_toBaseCom` | X-basis sweep: `embedU (H p) ⨾ meas p` per iteration |
| `unlkResetAll_toBaseCom` | reset: `meas p (embedU (X p)) cskip` per iteration |
| ★ `unlk_stages_are_measBitUncompute_deferred` | **the two stages ARE `measBitUncompute` pulled apart** |

New generic infrastructure it needed (`QROM/LeafBridge` §6): `toBaseCom_forRange_foldl` and
`toBaseCom_forRangeDown_foldl` — the `toBaseCom` twins of `toGate_forRange_foldl`. Required because
these loops contain `measure`/`cif` and so do NOT lower through `toGate?` AT ALL.

### ⚠ THE ONE SUBSTANTIVE STEP LEFT FOR THIS GADGET — and where its template is

The shipped unlookup is the DEFERRED form: measure-all, correct, reset-all. `measBitUncompute` is the
INTERLEAVED form. Identifying them is a COMMUTATION argument — the corrections are diagonal on
registers the remaining measurements do not touch.

★ **The template exists**: `QFT/SemiClassical/SemiClassicalQFT.measure_then_controlled_Rz` (`:246`)
and `crz_measure_comm` (`:336`, private) are exactly this deferral for a controlled-`Rz`, resting on
`controlled_Rz_mul_projTrue`/`_projFalse`. The unlookup needs the same shape for `maskedPhaseFlips`.

⇒ The general lemma worth writing instead of a bespoke one: **a gate whose support avoids the
measured wire commutes with that measurement**, i.e. `uc_eval U * proj p b = proj p b * uc_eval U`
under a support hypothesis, hence `c_equiv (useq (measure p) (embedU U)) (useq (embedU U) (measure p))`.
That is genuinely new matrix work — the FIRST thing in this whole arc that is.

### Exactly what is and is not proved
* **IS**: the window fold of the INLINED `gLaRunwayAt` core accumulates its per-window table entries.
* **NOT yet**: `gLaRwAtLoaded`, the shipped 5-factor body (core wrapped in two `copyWindowTo` loads +
  two unloads).  Next increment = `TwoPass.loadUnload_reduces_to_inner` + `copyBody_involutive`.
* **Carried, not discharged**, each for a stated reason: `hstep`'s `LaPre`, `hready`, `haug_lt/ne`
  (mechanical, sec-11c shape at the augend family) and `hno` (the carry-runway deviation bound — the
  paper's own analytic obligation, sited at `Preservation.PostReadNoOverflow`).
* `denote` sends `.H`/`.Rz` to the identity, so none of this touches the QPE/phase arm.
* Two passes -> a multiplication, and multiplications -> the modexp, still have nothing.


## ★★★★★ END-TO-END MAP — where the boundary is, and what is on each side (2026-07-29)

Re-derived from source after being asked to come back to the end-to-end goal. **The architecture the goal
describes — proof separated from the parametric program, one clear boundary — already exists, and the
boundary is TWO FIELDS WIDE.**

```
   PROGRAM  (frozen, parametric)          BOUNDARY                 PROOF (circuit-side)
   ─────────────────────────────    ──────────────────────    ───────────────────────────
   ge2021FullShor                    ProgramSeam:              11 EH* bundles
     GE2021Paper.lean:1114             lowers   : …isSome        + P_phys capstone
     ↓ gModExpRwLoaded                 realizes : dist = Pref    ↓
     ↓ … → cuccaroAdder                                         5 conjuncts
                                    ge2021_program_end_to_end_of_seam
                                      (Seam/EndToEnd.lean:126)
                                    proof = `seam.realizes ▸ capstone`
```

★ **That is the spec-driven shape**: the capstone is not restated or weakened, it is transported along one
equality. `seam_is_object_swap_only` (`:177`) proves the seam changes the object and nothing else, and
`programSeam_satisfiable` (`:189`) proves the obligation is not empty.

### ⚠⚠⚠⚠⚠ CORRECTION TO THE MAP ABOVE — I DROPPED THE MODULE'S OWN OBSTRUCTIONS

An audit of this map (3 lenses, 21 agents) found the diagram is structurally right and **my reading of it
was an overclaim**, and the source of the correction is the seam module's OWN HEADER, three lines below
the part I quoted. `Seam/EndToEnd.lean:18-20, 40-50` says, verbatim:

> "It does NOT prove the frozen program is correct." … "**`P_phys` is about a DIFFERENT circuit from the
> frozen program.** `EHResourceRealCircuitPhys.lean:57-69` builds it from `liftedTwoRegQFT` — the COHERENT
> two-register QFT on a REVERSIBLE oracle. The frozen program is a MEASURED oracle plus a semi-classical
> IQFT. These are not the same object, and **`realizes` as stated would be false for the paper-faithful
> reading**" … "**The frozen program has no composite semantics at all.**"

**I read that module, extracted the two-field structure, and presented it as the finished architecture
while dropping the three obstructions it lists.** The module was scrupulous; the summary was not. Verified
by re-reading, not taken from the agent.

**Corrected map.** The two-field boundary is real and `lowers` is genuine progress. But:

* **`realizes` is currently pointed at the wrong target.** `P_phys` is a coherent-QFT/reversible-oracle
  object; the shipped program is semi-classical/measured. The module says choosing which capstone to
  anchor to "**is a decision, not a proof**". So `realizes` is not hard-but-open — as stated it is
  anchored to a circuit the program is not.
* The paper-faithful alternative anchor named there,
  `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count`, has **zero instantiations and no joint
  non-vacuity witness**.

### ⚠⚠⚠⚠ AND ONE FINDING THE MODULE DOES *NOT* DISCLOSE: `rho` IS A FREE BINDER

Verified from source myself: `EndToEnd.lean:136` binds `(rho : DensityMat dim)` universally, and
`DensityMat` is `Square dim` with the explicit comment "we don't enforce the physical constraints in the
type" (`Core/DensitySem.lean:17-20`) — not PSD, not trace-1, not a prep state.

⇒ At a FIXED external `Pref`, a free `rho` collapses `realizes` into "**∃ an input density whose marginal
is `P_phys`**". Concretely (construction checked against the definitions, not compiled): `Circ.skip`
lowers to `some Com.cskip` (`GateLangLower.lean:66`), `c_eval Com.cskip = id`, and `progOutcomeDist` reads
only diagonal real parts — so at `dim := S.ℓ+S.m` and `rho` diagonal with entries `P_phys x`, the WHOLE
seam is satisfied by the EMPTY program.

★ **The fix already exists in the sibling module**: `CircProgramSeam.lean:232` pins
`rho0 := pureDensity (ourInputPrep …)` for the Gidney2025 instantiation. Pinning `rho` the same way here,
plus a negative control that `Circ.skip` FAILS the seam once `rho` is pinned, closes it.

⚠ **Not done here**: that edits the statement of a `#verify_clean`-gated theorem I did not write, in a
module that has an unresolved duplicate (`CircProgramSeam.lean`, an orphan). It is an owner-facing change,
so it is named with its fix rather than made unilaterally.

### ⚠⚠⚠⚠ TWO MORE CORRECTIONS TO MY OWN STATEMENTS, both verified from source

**C-a. `lowers` is NOT consumed by the transport.** `ge2021_program_end_to_end_of_seam`'s proof is
`pseam.realizes` and nothing else (`EndToEnd.lean:157`). I called `lowers` "one of the two fields the
transport needs" across several increments while building its supplier.

★ The accurate statement — and it is still a reason the work matters, just a different one: `realizes` is
stated through `progOutcomeDist`, which uses `.getD Com.cskip`. Without `lowers`, `realizes` can be a
claim about the IDENTITY channel. So **`lowers` is a well-formedness condition on what `realizes` MEANS,
not a premise of the derivation.** Load-bearing for meaning, not for proof. ⚠ And per the free-`rho`
finding above, even WITH `lowers` the empty program satisfies both fields — so `lowers` does not rescue
the meaning either, until `rho` is pinned.

**C-b. `CircProgramSeam.lean` is NOT an orphan duplicate.** I reported it two entries ago as "not in the
build closure … an orphan duplicate of the seam". It is imported at `EndToEnd.lean:62` and `export`ed at
`:104` — it is the **canonical definition site**, and `EndToEnd.lean` is the re-export shim (its own
`:91-104` says so). My error was concluding absence from a single negative grep of `ProgramAdapters.lean`.
The earlier entry is wrong on this point and is superseded here.

### ✅ WHAT THE AUDIT CONFIRMED AS SOUND — the good news, and it is the load-bearing kind

* **The circuit-side capstone is NON-VACUOUS**: a genuine, non-degenerate joint witness exists for all
  eleven `EH*` bundles. This was my main worry — if that hypothesis class were empty, everything fed into
  the seam would transport nothing. It is not empty.
* `EHNoWrap` is a **hypothesis, not an axiom** — proved at the witness, carried at RSA scale.
* The **strict-positivity conjunct is genuine** — not a floor of 0, not an empty-range existential.
* The seam, the capstone, and all five of the last two days' modules **ARE in the build closure of the
  default root** (`FormalRV.lean:115` → `ProgramAdapters` → `Seam/EndToEnd`), so their gates do run.

### ⚠ REPO-LEVEL FINDINGS worth an owner's attention (outside GE2021 scope, recorded not acted on)

* **202 `#verify_clean` gates in 39 modules sit OUTSIDE the build closure and are never run by CI.**
* **Neither `check_closure.py` nor `check_layering.py` can flag a staged-but-unimported module** — so that
  202 is invisible to the existing guards.
* Only **2 of the 5** transported conjuncts mention the circuit at all; the other 3 are true of every
  circuit (audit's claim — plausible from the conjunct shapes, NOT independently verified by me).

★ Also confirmed by the audit and worth keeping: `realizes` compares two DIFFERENT observables —
`progOutcomeDist` is the (ℓ+m) marginal (summing over the ℓ-bit partner register) while `P_phys` is `0`
off `goodOutcomes` and, on good `x`, the joint probability at ONE canonical partner `pairIdx x`
(`EHResourceRealCircuitPhys.lean:63-91`, verified). ⚠ The audit's further normalisation argument (that
this makes `realizes` outright false at a normalized input) is DERIVED and was not machine-checked — I am
recording it as an argument to check, not as a fact.

**What Steps 4–11 have actually been building, seen from here:**

| seam field | status |
|---|---|
| **`lowers`** | ✅ **SUPPLIER NOW EXISTS** — `CircBaseComBridge.lowerReady` + `lowerReady_sound` (below). Decidable guard, sound by theorem |
| **`realizes`** | ◐ the hard field. Needs the density weld: the gate-fragment collapse (done, through all three loop forms), the `Gate.WellTyped` side condition (named), and **R-2 `RecycledPhiTwinMarginal`** (genuinely new mathematics) |

⚠ **The honest reading of Steps 4–10.** They are all on `Circ.denote`, which cannot see a phase — so they
do **not** feed `realizes` directly. What they are is the *value/frame* column: the invariant that makes
the arithmetic correct, witnessed at the shipped layout, at both passes. Necessary, and not sufficient;
`realizes` is a statement about a distribution and lives on the density rail alone.

### ✅✅✅✅✅ `lowerReady` — the `lowers` field's supplier, and a recorded defect repaired

`comReady` was the intended totality guard and this module already proved it **unsound**
(`comReady_not_sound`): it says `true` on `ctrl _ (H _)` while `toBaseCom` says `none`, and `toBaseCom!`
turns that into `Com.cskip`. So `ProgramSeam.lowers` — one of only two boundary fields — **had no
supplier at all.**

* **`lowerReady : Circ → Bool`** — decidable, so a caller discharges it with `rfl`/`decide`.
* **`lowerReady_sound`** — ★★★★★ `lowerReady c = true → (c.toBaseCom aenv dim env off).isSome = true`, at
  every environment and offset. 18-constructor induction; `seq`/`forRange` reuse §1c–§1d, the two other
  loop forms use the migrated `foldr`/`foldl` lemmas, `cif` gets `cif_toBaseCom_isSome`.
* **`lowerReady_rejects_comReady_witness`** — ⚠ it is not a rename: `comReady` says `true` and
  `lowerReady` says `false` on exactly the §2 witness.
* **`lowerReady_accepts_the_phase_layer`** — ★ and it accepts `H`, `Rz`, `measure`, `cif`, `cphaseC`,
  `mzRecord`, `CZ`. **The totality guard and the reversible fragment are different predicates with
  different jobs** — conflating them is how `comReady` went wrong.

⚠ Conservative at `ctrl` on purpose: only `ctrl _ (.Rz _ _)` is accepted (the arm with its own case in the
lowering), which under-approximates and is therefore sound. GE2021's only `ctrl` is `ctrl _ (Circ.Z _)` =
`ctrl _ (.Rz _ 0)`, so it suffices; widening is strictly local.

★ **Migration triggered, as planned**: `toBaseCom_forRangeDown_foldl` / `toBaseCom_forRangeH_foldr` moved
from `CircBaseComGateFragment` into `CircBaseComBridge` §1c' beside their `forRange` sibling — the note in
the fragment module said "migrate on a second consumer", and `lowerReady_sound` is that consumer.

### ✅✅✅✅ §1f — INLINING PRESERVES LOWERABILITY, so `lowers` has a STRUCTURAL route

Evaluating `lowerReady` on a large instantiated term is the wrong instrument (kernel cost, and it pins the
result to one instance — the standing no-`decide` rule). §1f gives the structural route instead.

| new | |
|---|---|
| `lowerReadyUC` | `lowerReady` **except a `call` is permitted** |
| `lowerReadyUC_substE` | ★★ invariant under substitution — it reads constructors only, and `substE` is constructor-preserving on every arm |
| **`lowerReadyUC_expand1`** | ★★★★★ **one inlining step preserves it**, given every gadget body in the library is `lowerReadyUC`. ★ That hypothesis is a per-LIBRARY fact independent of the program — checked once for `ge2021Gadgets ++ gidneyGadgets`, then true of every program over them |
| **`lowerReady_of_lowerReadyUC`** | ★★★★★ at the fixpoint (`hasCall = false`) the two predicates agree |
| `lowerReadyUC_is_weaker` | ⚠ they are genuinely different, so the `hasCall` hypothesis is load-bearing |
| `ctrlRz_substE`, `ctrlRz_expand1` | the `ctrl` arm survives both operations |

⇒ **The route to `ProgramSeam.lowers`:** library is `lowerReadyUC` (once) → inline to a call-free term →
`lowerReady_of_lowerReadyUC` → `lowerReady_sound`. Each step is a theorem; none is a `decide` on the whole
program.

⚠⚠ **What §1f does NOT supply, and the language itself says why.** `Circ.expand`'s docstring
(`GateLang.lean:428-433`) records that the library is **not** non-recursive: `unaryQROM` recurses on its
address width, `expand1` does not fold `ite`, so `expand` runs out of fuel **leaving calls behind**.
Reaching `hasCall = false` for GE2021 needs `expandAt`/`instantiate` (which do fold the parameter branch).
**§1f gives preservation and the fixpoint step; the termination argument for the recursive gadget is a
separate obligation and is not supplied here.** That is the one remaining gap on `lowers`, and it is a
statement about the gadget library's recursion, not about the density rail.

### ⚠⚠⚠⚠⚠ §1f' — I CHECKED THE LIBRARY HYPOTHESIS. IT IS FALSE, and it corrects a claim of mine

Before building on `lowerReadyUC_expand1`'s hypothesis (`∀ d ∈ genv, lowerReadyUC d.body = true`), I
checked whether `ge2021Gadgets ++ gidneyGadgets` satisfies it. **It does not:**

| gadget | why it fails | reachable from `ge2021FullShor`? |
|---|---|---|
| `cosetPrep` (`GidneyPrograms.lean:405-411`) | its `ctrl` body is a `forRange`, not an `.Rz` | **NO** — grep for `"cosetPrep"` finds only its own definition and the comment above it |
| the dlog row-loop at `GidneyPrograms.lean:1133,1136` | uses `Circ.inv`, which `lowerReadyUC` rejects | **NO** — `dlogBase`/`addBase` params; Gidney-2025's loop3 arm |

⇒ **The route survives, but only over a REACHABLE-restricted `genv`** — a consumer must pass the gadgets
actually called from `ge2021FullShor`, not the library. That is legitimate (`expand1` leaves a call to an
absent gadget as a `.call`, which `lowerReadyUC` permits) but it makes **computing the LIVE gadget set a
prerequisite nobody had written down** — the gadget-level instance of the recorded
`live-vs-legacy-split` lesson.

Gated as `ctrl_of_loop_fails_lowerReadyUC` (∀-argument, so it cannot rot if the library is reordered) and
`inv_fails_lowerReadyUC`.

**⚠⚠ AND IT CORRECTS ME, from the same source as before.** §1e's note said "the GE2021 gadget closure's
only `ctrl` is `ctrl _ (Circ.Z _)`" — inherited from the same survey as the `forRangeH`/`forRangeDown`
error and **again not checked**. There are two: `maskedPhaseFlips` (`:340`, the `CZ`, reachable) and
`cosetPrep` (`:409`, unreachable). True of the reachable set, false of the library, and I said "the
closure" without saying which. **Second instance of the same failure from the same source in one session** —
which is exactly why the standing rule is now *verify the claims that flatter you*, and why I checked this
hypothesis before using it rather than after.

★ One useful nuance: `cosetPrep` **does** lower — its `ctrl` body is `toGate?`-able and `Gate.ctrlBy`
accepts a fold of `X`/`I` — so `lowerReady` is strictly under-approximating there, not detecting a real
failure. Widening the `ctrl` arm to "`toGate?`-able and `ctrlBy`-able" would admit it. Local change, not
needed for the reachable set, recorded so the conservatism is not mistaken for a finding about the program.

### ✅✅✅✅✅ §1f'' — THE LIVE SET, MEASURED. The hypothesis HOLDS, and the last obligation is ONE GADGET

Computed the transitive closure from `ge2021FullShor` (`GE2021Paper.lean:1083-1127`) over
`gc "…"`/`Circ.call "…"`, ignoring commented-out lines:

| | |
|---|---|
| gadgets DEFINED in `GE2021Paper` + `GidneyPrograms` | **123** |
| REACHABLE from `ge2021FullShor` | **32** |
| reachable with `Circ.inv` or `Circ.prim` | **0** |
| reachable with a `ctrl` | **1** — `maskedPhaseFlips`, body `ctrl _ (Circ.Z _)`, which `lowerReadyUC` **ACCEPTS** |

⇒ **★★★★★ `lowerReadyUC` holds on every gadget reachable from `ge2021FullShor`.** So §1f's route is not
blocked by the library after all: the seven hazardous gadgets (`cosetPrep`, `gModExpLoaded`, `inner`,
`perPrimeBody`, `prefixAndStep`, `rowLoop2`, `wordCnotsRev`) are ALL unreachable — the gadget-level
live-versus-legacy split, measured rather than assumed. Gated: `ctrl_of_Rz_passes_lowerReadyUC`,
`ctrl_of_Z_passes_lowerReadyUC`.

★★ **And the live call graph has exactly ONE cycle: `unaryQROMSeg` calls itself**
(`GidneyPrograms.lean:158`, `:164`). Two things follow, both sharpening:
* `Circ.expand`'s docstring names `unaryQROM` as the recursive gadget; the LIVE one is the **segmented**
  variant. Minor, but the docstring would send a reader to the wrong gadget.
* Its recursion is **structural and guarded** — `ite (nz (v "d"))`, recursive calls at `d - 1`, bottoming
  out at `d = 0`. So `Circ.instantiate` terminates (it folds the `ite` on the now-literal `d`; `expand`
  does not, which is exactly why `expand` diverges) and a consumer supplies fuel linear in the address
  depth.

⇒ **The last obligation on `lowers`, exactly: fuel for one self-recursive gadget whose recursion is
structural in one parameter.** Not "the library is recursive".

⚠ Method: those four counts are a read-only static analysis, **not** a Lean proof. They tell a prover what
to prove; the two shape facts they turn on are gated. Stated so the status is unambiguous.

### ⚠ INCIDENTAL — an orphan duplicate of the seam, found while staging

`FormalRV/Shor/ProgramAdapters/CircProgramSeam.lean` (126 lines, tagged "M5 — THE PROGRAM↔SEMANTICS SEAM,
PAPER-AGNOSTIC") defines its OWN `progOutcomeDist` and `ProgramSeam`, plus `seam_is_object_swap_only`,
`programSeam_satisfiable`, `lowers_is_load_bearing`, `comReady_does_not_imply_lowers` — the same four
theorems as `GE2021/Seam/EndToEnd.lean`, paper-agnostically.

⚠ **It is NOT in the build closure** (`ProgramAdapters.lean` does not import it), so it is neither compiled
nor gated by CI. It was already staged before this session; I have not touched it beyond what
`git add` on the directory did to its line endings.

★ Relevant because `lowerReady_sound` supplies the `lowers` field of **both** copies. Someone owns a
decision here — the paper-agnostic module is presumably the intended home — but it is not mine to make
unilaterally, so it is recorded rather than merged.

### ✅✅✅✅✅ §1g — `instantiate` PRESERVES LOWERABILITY. The `lowers` chain is COMPLETE.

§1f was stated for `Circ.expand1`, which is **not** the function a consumer uses: it does not fold `ite`,
so it diverges on the live recursive gadget. `Circ.instantiate` is the one that terminates — it evaluates
call arguments to literals, folds the parameter branch, and UNROLLS loops into `Circ.seq` chains — so the
preservation lemma had to be re-proved for it, with a different shape: **induction on FUEL** with `c` and
`env` generalised, plus fold lemmas because the loop arms emit `foldl`/`foldr` of `seq` rather than a loop
constructor.

| new | |
|---|---|
| `lowerReadyUC_foldl_seq`, `lowerReadyUC_foldr_seq` | the two unrolled-loop shapes |
| `ctrlRz_instantiate` | the `ctrl` guard survives — an `.Rz` body stays an `.Rz` |
| **`lowerReadyUC_instantiate`** | ★★★★★ instantiating a `lowerReadyUC` program yields one, at every fuel |
| **`instantiated_program_lowers`** | ★★★★★ **the complete chain**: library `lowerReadyUC` + program `lowerReadyUC` + enough fuel ⇒ the instantiated program's `toBaseCom` is `some` |

⇒ **`ProgramSeam.lowers` now has an end-to-end proof chain**, with exactly one hypothesis left:
`(instantiate … c).hasCall = false`, i.e. *the fuel sufficed*. §1f'' reduces that to a single
self-recursive gadget (`unaryQROMSeg`, structural in its address depth `d`), so it is a fuel bound rather
than an open problem — but it is a **hypothesis in the theorem, not a theorem**, and is stated as such.

★ Method note worth keeping: the ~120-line fuel induction over 18 constructors went in **without a single
elaboration failure**. That is the compounding return on the earlier discipline — match-free folds first,
helper lemmas factored (`lowerReadyUC_substE`, `ctrlRz_inv`, the `isSome` column), and the positive branch
first in `first`. Four designs died on the analogous loop proof three increments ago; this one did not.

You are continuing a refactor of the **Gidney–Ekerå 2021** (arXiv:1905.09749) proof onto the repo's
`FormalRV/Contract/` obligation hierarchy. Work **only** on GE2021. Gidney-2025 is out of scope.

---

## 0. THE THREE PRINCIPLES. These override any instinct you have.

### P1 — Reuse existing code and proofs. Almost nothing here is new mathematics.

This repo has ~1600 modules and 649 `#verify_clean` gates in `ProgramAdapters/` alone. Essentially
every proof you need **already exists somewhere**, stated at a slightly different configuration or
on a slightly different rail. Your job is to **transplant**, not to invent.

Concretely, before you write ANY new `def` or `theorem`:

- **Grep for the CONCEPT, not the name.** Search three or four different spellings, different
  namespaces, and the `Audit/` / `Arithmetic/` / `Shor/` trees separately. Search orphaned modules
  too (`grep -r` the whole tree, not just the build closure) — orphaned modules contain usable
  proofs.
- Treat *"this needs new mathematics"*, *"X does not exist"*, *"X is impossible"* as **claims
  requiring evidence**. State what you searched. This applies to your own conclusions and to
  anything a subagent tells you.

**This session produced three duplicates and one phantom blocker. Do not add a fifth:**

| Mistake | What actually existed |
|---|---|
| Wrote `toffoli_eq_of_eflat_eq` | `CircEGateRail.lean:432` already had it, via `numCCX` |
| Draft wrote `regWidthE` | `Readout/Bodies.lean:41` `readoutWidth`, character-for-character |
| Draft wrote `pieceCountE` | `Runway/Base.lean:87` `rwHiE`, at exactly the call sites used |
| Reported "`aug0` zero-accumulator blocks pass-1→pass-2" | Wrong object; `gRunwayAdd_accumulates` (`Runway/ValueFold.lean:129`) already had no zero hypothesis |

### P2 — Scalable structure: obligations separated, boundaries clear, hierarchy respected.

- **One obligation per module. Never mix.** `FunctionalCorrect` in `*/Functional.lean`;
  `RestoresBorrowed`/`ResetSafe` in `*/Workspace.lean`; ASTs and library anchors in `*/Bodies.lean`;
  layout in `*/Layout.lean`; cost in `*/Cost.lean`; cross-boundary identities in `*/Anchor.lean`.
- **Tier is derived from the FILENAME** by `scripts/check_layering.py`. Order:
  `OBLIGATION < TRANSFER < SYNTAX < SEMANTICS < TRANSLATION < CERTIFICATE < COMPOSITION`.
  - **R10**: no upward imports.
  - **R11**: a SYNTAX module may import ONLY `FormalRV.Shor.Program.*` and
    `FormalRV.Verifier.ProofGate` from outside `ProgramAdapters/`. **So SYNTAX cannot see
    `FormalRV.Arithmetic.*` or `FormalRV.Contract.*`.**
  - A fact needing both a ProgramAdapters name and an `Arithmetic` name is a **cross-boundary
    CERTIFICATE** (`Anchor.lean`), never a `Layout.lean`. This bit twice this session.
  - A cost transported *across a lowering* is a certificate, not syntax — the table already carries
    `*.QROM.Live.*` and `*.QROM.Forall.*` entries for exactly that.
- **Gadget by gadget. Easy obligations before hard ones.** Prove well-typedness / layout / cost
  BEFORE semantics, in separate modules, and let the semantics module consume them. The QROM column
  is the worked example: `mzFragment` and the library anchor are proved in `Forall/Lowering.lean`
  and *then* `Forall/Functional.lean` is a one-line application.
- **Anchor every gadget body to the shipped program by `rfl`.** An anchor that passes with
  `axioms: []` is what distinguishes a verified gadget from a verified lookalike.

### P3 — No cheating. The proof must be NON-VACUOUS on the fixed parametric Shor program.

`#verify_clean` **cannot see vacuity**. It gates axioms, not content. Five ways this repo has been
fooled before, all of which you must actively defend against:

1. **Unsatisfiable hypotheses.** A capstone here once proved `False` kernel-cleanly from jointly
   contradictory hypotheses. Pair every claim with a **non-degeneracy fact** plus a **concrete
   numeric witness at the shipped parameters** (`fullEnvG`: `w=3, bits=6, gSep=3, pieceLen=4,
   qStart=0`).
2. **Degenerate parameters.** `pieceLen = 1` makes every payload register zero bits wide, so both
   sides of a value theorem are `0`. Check your witness is not the degenerate point.
3. **The `.call` trap.** `Circ.wires` has no `.call` arm and `Circ.costN? .call = none`, so a
   resource or footprint theorem about an un-expanded `Circ.call` is a true theorem about the
   identity circuit. `gLaRunwayAt`'s body is three calls in a row and emits nothing.
   **Prove the trap, don't warn about it** (see `RunwayChain/Bodies.lean` §4).
4. **The phase layer is invisible to value rails.** `Circ.denote` and `Circ.applyNat` send
   `.H _ => id` and `.Rz _ _ => id`. `gExpWindowPrep` is therefore the **identity on every basis
   rail** — so a naive `gModExpRwLoaded` value theorem is silently a theorem about exponent 0.
   State multiplication-level theorems ∀ basis value of the exponent window wires; put phase content
   on `Circ.toBaseCom` (the only H-faithful rail) and nowhere else.
5. **Negative controls.** For every layout/index identity, exhibit parameters where it **fails**.
   If you cannot make it fail, you have probably proved something vacuous.

**Reporting honesty.** A `#guard` is an evaluator check, not a proof. A build containing `sorry` is
not a pass. Do **not** describe this work as an end-to-end Shor correctness proof.

---

## 1. Environment and workflow

```
LEAN_NUM_THREADS=2 lake build FormalRV.Shor.ProgramAdapters     # ~9065 jobs, ~20s incremental
```

- **Never run two builds at once** — ~8 GB/worker; this machine has OOM'd twice.
- Iterate with `lake env lean <file>` on a single file, or the Lean LSP
  (`mcp__lean-lsp__lean_goal`, `lean_multi_attempt`). **Do not full-build to check a local edit.**
  ⚠ `lake env lean` does NOT write oleans — after editing a dependency you must `lake build` it
  before a dependent file sees the change.
- **Measure before proving**: `#eval` the quantity first. Half the plan rows this session were
  refuted by measurement.
- Before claiming anything done: `python scripts/check_layering.py`, `check_closure.py`,
  `check_claims.py` — **all three must exit 0** — and `grep -rn "sorry"` your new files.
- **`git add` every new file. Do NOT commit.**
- Use `Write`/`Edit` for multi-line edits, not shell heredocs.

⚠ `lake build FormalRV` (the full default root) is **currently red for reasons unrelated to this
work** — see §5. Build `FormalRV.Shor.ProgramAdapters`, which is green.

---

## 2. The two object families — never conflate them

| | |
|---|---|
| **(P)** the frozen `Circ` program | `Shor/Program/GE2021Paper.lean`, `GidneyPrograms.lean` |
| **(C)** the repo's circuit corpus | `Audit/GidneyEkera2021/**`, `Gate`/`EGate`/`BaseCom` |

Four semantic rails, and the choice matters:

| rail | covers | use for |
|---|---|---|
| `Circ.applyNat` | qubits only, no `ArrEnv`, no classical reg | the adders |
| `Circ.denote` | qubits × classical bits | composites, `measure`/`cif` |
| `Circ.toGate` / `toEGate` | `Gate`/`EGate` | the QROM, cost |
| `Circ.toBaseCom` | density channel | **the only H-faithful rail** — all phase/Born content |

---

## 3. WHAT IS ALREADY DONE — do not redo any of this

All ∀-parameter, all green, 649 gates in `ProgramAdapters/`.

**QROM column, at every address depth** (`GE2021/QROM/Forall/`, 20 gates).
`LowersToReader` was `by decide` at `d = 3`; GE2021 runs at `w ≈ 10`.
- `Lowering.lean` — `qromSegBody_is_library` (axioms `[]`), `qromLeaf_eflat`, `qromX_eflat`
  (the node induction), `qromX_mzFragment`, `qromX_lowersToReader`.
- `Functional.lean` — `qromX_functionalCorrect`. `Workspace.lean` — `qromX_restoresBorrowed`,
  `qromX_resetSafe`. `Cost.lean` — `7·(2^d−1)` T, `2^d−1` Toffoli.
- **Design trick worth copying**: `Circ.instantiate` unrolls `forRange` and evaluates `ite`s, so the
  shipped gadget is a literal `seq` chain with nothing to induct over. The fix is NOT a fuel lemma —
  `LowersToReader` and all four consumers take `prog` as a **parameter**, so a structurally
  recursive `qromX` anchored to the library body by `rfl` is a legitimate `prog`.

**Rail bridge** (`ArrEnvIrrelevance.lean`, 6 gates). `denote_congr` (18 arms) +
`denote_eq_applyNat_of_applyNatDefined`. The old bridge was pinned to `aenv = []`; the real
condition is `arrSyms c = []` (*this subprogram* reads no table), which `applyNatDefined` already
demands. **This is what makes `applyNat` theorems about `rwAdder` usable inside composites running
at `aenv = arrs`.** Verified applicable: `rwAdder.applyNatDefined = true`.

**F1, the index identity** (`GE2021/LookupAdd/Anchor.lean`, 5 gates).
`posSeg (q+2) (2·pieceLen+1) 2 (pieceLen−1) j = cuccaroAdder.addendIdx (q + segBase … ) …` —
**the QROM writes exactly onto the runway adder's addend wires**, iff `gSep = pieceLen − 1`.
Without this the three stages of `gLaRunwayAt` merely share a wire budget. Negative control included.

**Runway-chain schemas** (`GE2021/RunwayChain/Bodies.lean`, 7 gates). `gLaRunwayAt` and `gLaRwAt`
anchored by `rfl` with **axioms `[]`**, plus the `.call`-trap proofs.

**Layout column** (`GE2021/RunwayChain/Layout.lean`, 5 gates). `SegLayoutOK` ∀-parameter (was
`decide`d in `QROM/Live/Config.lean`), and `pos_lt_addrBase` — the word lies strictly below the
address zone, which is the content of `anc_out`/`addr_out`/`ctrl_out` at this layout.

**Reusable infrastructure added**: `mzFragment_seq_of` (`CircEGateBridge`),
`eflat_tcount` / `tcount_eq_of_eflat_eq` (`EGateFlatten`), `gexpr_eval_congr` / `gpred_eval_congr`,
`toEGate_forRange_fixed` / `toBaseCom_forRange_fixed` / `CircIR.preservesInvariant_forRange`.

**Steps 4 and 5 — DONE 2026-07-28** (38 gates, all ∀-parameter, all `axioms: [propext, …]`).

- `GE2021/LookupAdd/Lowering.lean` (18 gates) — Step 4. `laPrefix_mzFragment` (the prefix IS in the
  measured fragment, ∀ depth), the F2 refutation on the EXPANDED unlookup with **three independent
  reasons** (`basisDefined` / `ctrlFree` / `mzOnly` each fail on their own), and
  `laPrefix_eflat_reassoc` — which discharges the fact that `qrom ⨾ add` is a REASSOCIATION of the
  shipped `qrom ⨾ (add ⨾ unlookup)` rather than a subterm of it.
- `GE2021/LookupAdd/Functional.lean` (20 gates) — Step 5. `lookupAdd_value`: the accumulator's
  contiguous decode goes up by `T[tOff+base+addr] % 2^W`, plus `lookupAdd_value_is_inhabited`, a
  JOINT witness discharging every hypothesis at one shipped state (see §6.3).
- New in `CircEGateBridge`: `mzFragment_seq_false_of_left/_right` (the refutation side of `seq` —
  route negatives through `basisDefined`, the one flag with no peephole escape) and
  `eflat_toEGate_seq_assoc`.
- `unlkAt` + the stage ASTs + `unlkAt_is_expansion` MOVED from `Unlookup/Cost.lean` to
  `Unlookup/Bodies.lean` — a third column needed the AST and must not import the cost certificate.

⚠ **Two anti-vacuity traps found by measurement and now pinned as theorems**
(`LookupAdd/Lowering.lean` §6): with an unbound `"T"` the QROM's `ite` predicate reads `0` and every
word CNOT vanishes (43 atoms → 28, all payload); with `env = []` the adder's piece loop is empty and
it emits NOTHING. Any witness taken at `[]`/`[]` would have been green and meaningless.

**Step 6 — DONE 2026-07-28** (21 gates: 15 in `GE2021/Unlookup/Workspace.lean`, 6 in
`Contract/Instances/CircIR.lean`).

★★★ **The reusable win is `Contract.CircIR.denote_frame`** — a GENERIC semantic frame:
*a wire the circuit does not touch is unchanged by `Circ.denote`*, on both components, proved once
by structural induction over all eighteen constructors. The repo had no way to state this:
`confinedTo`/`confinedIn` are containment facts about the emitted TERM and carry, by their own
charter, "no `Interp`, no state space, no `applyNat`/`denote`". `denote_frame_of_confinedIn` turns
every existing footprint certificate into a semantic frame. **Steps 7–11 all need this; use it.**

⚠ **`denote_frame` needs an `embedFree` guard and the reason is a real asymmetry, not caution.**
`Circ.embed o b` shifts QUBIT indices by `o` but passes the CLASSICAL register through UNSHIFTED,
while `Circ.wires`'s `.embed` arm shifts everything it finds — so for a `b` containing `measure q c`
the hypothesis is about slot `o+c` while `denote` writes slot `c`. The classical frame is
**false** without it; `denote_frame_classical_needs_embedFree` exhibits the failure at
`embed 100 (measure 0 5)`. Also: `Circ.writeWires` is the WRONG key here — its `.measure q _ ⇒ [q]`
arm names the qubit while `denote` writes only the slot. Use `Circ.wires`.

In `Unlookup/Workspace.lean`, ∀-parameter:
- `flipStage_denote` — ★★ **stage (3) is literally the identity on `denote`**. `Circ.Z q = .Rz q 0`,
  `Circ.CZ a b = .ctrl a (.Rz b 0)`, and `denote` sends `.Rz _ _ ⇒ s`. This is not an optimisation:
  stage (3)'s `cif` guard IS the word wire, so a `wires`-keyed frame provably *cannot* cover it, and
  the identity route is the only one. It is also the precise sense in which the phase is invisible
  here — which is why no phase claim is permitted on this rail.
- `measStage_records` — stage (1) is a pure RECORD; `denote`'s `.measure` arm returns `(s.1, …)`, so
  the qubit register is untouched. **No injectivity needed**: a repeated write stores the same value.
- `resetStage_clears` — stage (5) drives the wire to `false`. Injectivity IS needed here (the slot
  still holds the entry value, so a second `cif` on the same wire would flip it back).
- `unlkAt_clears_word` — the composite, i.e. `word_clean` re-established for window `k+1`.

⚠ **The one named residual.** `unlkAt_clears_word` takes the two power-product stages' footprints as
four explicit `∉ wires` hypotheses. `Unlookup/Layout.lean` already proves exactly the right
containment (`ppBody_confinedIn`, `relBody_confinedIn`, ∀ width) — but at the BARE parameter names
`ppBody (.var "k") (.var "addrBase") (.var "ppBase")`, while `unlkAt` applies the same bodies at
COMPOUND arguments (`kLE wE = .div wE (.lit 2)`, `hiAddrE wE addrBaseE`). Different Lean terms;
`confinedIn_seq` unifies syntactically. Generalising to `GExpr` arguments needs the
evaluation-stability side conditions `eval_var_skip` currently supplies only for `.var` — mechanical
but real. **Meanwhile the four hypotheses are DISCHARGED at the shipped window-0 configuration**
(`shipped_unlkAt_clears_word`), so Step 6 fires on the frozen program's own numbers: word positions
`{2,4,6,11,13}`, power-product blocks `[25,31)`.

---

## 4. FOUR STRUCTURAL FACTS that determine the remaining work

Measured, not assumed. Read these before planning anything.

**F1 — the QROM writes onto the adder's addend wires.** PROVED (§3). Use it.

**F2 — `gLaRwAt` is NOT in the measured fragment; its prefix IS.**
`ge2021Unlookup` contains `Circ.H`, `CZ`/`Z`, a `Circ.ctrl`, and a `measure`/`cif` pair too far
apart for `mzPeep?` to fire. So `basisDefined = false`, and `denote_eq_toEGate` / `simulatesVia_toEGate`
**do not apply to `gLaRwAt`**. But `unaryQROMSeg ⨾ gRunwayAdd` *is* in the fragment:
`qromX_mzFragment` + `rwAdder`'s flags + `mzFragment_seq_of`.

**F3 — on `Circ.denote`, the unlookup CLEARS the word register.**
Step (1) records each word wire into the classical slot indexed by that wire; steps (2)–(4) touch
only address and power-product blocks; step (5) is `cif pos_i (X pos_i)`. Net effect on the qubit
component: every word wire returns to `false` — which is exactly what re-establishes window `k+1`'s
`SegPre.word_clean`. **The phase content is erased by this rail and must never be claimed here.**

**F4 — `gExpWindowPrep` is the identity on every basis rail.** See P3(4).

---

## 5. THE REMAINING WORK

### ~~Step 4~~ ✅ DONE 2026-07-28 — `GE2021/LookupAdd/Lowering.lean`, 18 gates. See §3.

### ~~Step 5~~ ✅ DONE 2026-07-28 — `GE2021/LookupAdd/Functional.lean`, 20 gates. See §3.

The centre of gravity turned out to be **transplant, not invention**: `Anchor.posSeg_eq_addendIdx`'s
right-hand side is `RunwayLayout.runwayAddendIdx` *definitionally*, and that one `rfl`
(`posSeg_eq_runwayAddendIdx`) hands the GE2021 program layer the whole `RunwayMulCorrect` toolbox —
`contiguousAddend_reassembly` (the base-`2^gSep` digit reconstruction), `contiguousDecode_augend_congr`
and `segOffset_ne_runwayAddendIdx`. The only genuinely new content was the `W < pc·gSep` width-gap
case split and the assembly. **Check for that shape before starting Steps 6–11.**

### ~~Step 6~~ ✅ DONE 2026-07-28 — `GE2021/Unlookup/Workspace.lean` (15 gates) + the generic
`Contract.CircIR.denote_frame` (6 gates). See §3, including the one named residual (the `GExpr`
generalisation of `Unlookup/Layout.lean`'s footprint column) and the `embedFree` trap.

### ~~Step 7~~ ✅ DONE 2026-07-28 — both halves, ∀-parameter.

Split by obligation, as P2 requires:
- **value** — `laWindow_value` @ `GE2021/LookupAdd/Functional.lean`. One whole window
  `unaryQROMSeg ⨾ gRunwayAdd ⨾ ge2021Unlookup` takes the accumulator's contiguous decode up by
  `T[tOff+base+addr] % 2^W`. The release is invisible to the accumulator's VALUE for a structural
  reason: `contiguousDecode` reads only the segments' AUGEND registers (odd within-segment offsets),
  while the unlookup touches only the word/ADDEND (even offsets) and the power-product blocks
  (above the whole accumulator). Uses `unlkAt_frame`.
- **workspace** — `laWindow_word_clean` @ `GE2021/LookupAdd/Workspace.lean` (5 gates), plus a
  discharged shipped instance. Nearly immediate from `unlkAt_clears_word`, whose hypotheses are all
  about the ENVIRONMENT, not the state, so they survive the read and the add untouched.

★ New reusable: `unlkAt_frame` (`Unlookup/Workspace.lean`) — a qubit off the word register and
outside both power-product blocks is returned untouched by the ENTIRE unlookup. Stages (1) and (3)
contribute no hypothesis (one moves no bits, the other is the identity).

★ `wAt_eq_posSeg` (`LookupAdd/Workspace.lean` §1) is the non-free content: the QROM's output map is
built from `Nat` layout parameters and the unlookup's from `GExpr`s, and **nothing before this said
those two maps agree**. If they disagreed the window would read one register and release another,
and every theorem would still be true — about the wrong wires.

⚠ **A footprint trap, avoided deliberately and worth remembering.** `Circ.wires`'s `.ite` arm
EVALUATES its predicate, and `flipStage`'s leaf tests `idx "Tbar" …`. At an unbound `"Tbar"` the
array read is `0`, every leaf takes the `skip` branch, and **`flipStage`'s footprint collapses to
`[]`** — so any frame routed through the whole of `unlkAt` would be trivially satisfiable at
`aenv = []`. Nothing in Steps 6–7 frames through stage (3); it is always discharged by
`flipStage_denote` (it is the identity on `denote` at every `aenv`).

### ~~Step 8~~ ⬛ PARTIAL 2026-07-28 — the two fold RULES are proved; the instantiation is not.

**Done** (6 gates), both ∀-parameter and both reusable:
- `mulAddFold_accumulates` @ `GE2021/Fold/Functional.lean` (new module). ★★★ The existing loop rule
  `mulAddFold_preserves` crosses a `forRange` with an INVARIANT, and the fold's value is not of that
  shape — each window CHANGES the accumulator. This is the missing ACCUMULATION rule: if every
  window adds `word k` to the contiguous decode, the fold adds `Σ_{k<numWin} word k`. Stated over an
  opaque `word : Nat → Nat`, so both multiplication passes and the modexp fold reuse it.
  Its `hstep` is exactly `laWindow_value` at window `k` — which pays the ∀-state price because its
  conclusion relates OUTPUT decode to INPUT decode rather than to a fixed entry state.
- `mulAddFold_word_clean` @ `GE2021/Fold/Workspace.lean`. `word_clean` is destroyed and
  re-established *within* each window, so the fold rule is what turns "each window re-establishes it"
  into "the fold does". `hstep` is `laWindow_word_clean`, which holds from an arbitrary entry state.

⚠ **The `.call` trap now has a VALUE-column instance too.** `shipped_fold_accumulates_zero` proves
the rule holds at `word = fun _ => 0` for the SHIPPED (un-inlined) body — a true, empty theorem,
since `Circ.denote` sends `.call` to the identity. Any non-vacuous instantiation must expand the
body to `laWindow` first. Paired with `accumulates_fires_on_a_real_body`.

**NOT done — the instantiation.** Feeding `laWindow` to these rules requires its region arguments to
be the `k`-DEPENDENT expressions (`rwAddrBaseE`, `rwPpLowE`, `rwPpHighE` @ `RunwayChain/Bodies.lean`),
and then Step 7's `∉ wires` hypotheses must be discharged **∀ k** rather than at one window. That is
the same `GExpr`-general footprint residual named under Step 6 — it is now blocking in two places,
which makes it the highest-value next piece of work.

⚠ Step 8 also INHERITS `gSep = pieceLen − 1` through `LaPre` (see §6.3). It is a carried hypothesis,
not a blocker — but the folded result excludes the paper's padded RSA parameters exactly as the
single-window result does.

### Step 9 — two-pass multiplication  ◐ **THE REGISTER TRADE IS PROVED** (`Fold/TwoPass.lean`, 7 gates)

★★★ The trade is an ARITHMETIC fact about the index expressions, not a structural mystery.
`GE2021Paper.lean:361` selects each pass's registers by the PARITY of `m + pass`:

```
source = pBase + ((m + pass)     % 2)·(wBase − pBase)
target = pBase + ((m + pass + 1) % 2)·(wBase − pBase)
```

so `two_pass_trades_registers` proves both directions at every `m` and every layout:

* `pass1_src_is_pass0_tgt` — `rfl`; the two expressions are literally the same parity.
* `pass1_tgt_is_pass0_src` — needs `(m+2) % 2 = m % 2`, which is why the trade is a theorem and not a
  reduction.

⇒ **`pass1_target_holds_the_running_product`: pass 1's TARGET is pass 0's SOURCE.** Pass 0 reads that
register — it holds the incoming product `p` — so requiring it zero on entry to pass 1 is requiring the
multiplication's input to be zero. That is the handoff's "a zero-accumulator statement is
UNINSTANTIABLE there", now derived rather than asserted, and it is why the accumulation must be stated
on the INCREMENT. `Contract.CircIR.denote_two_pass_accumulates` is the generic composition;
`two_pass_zero_accumulator_is_contradictory` the generic impossibility.

★ This is the **second** time in this development that an absolute-value accumulation hypothesis turned
out to be satisfiable only where the value happened to hold — the first was
`mulAddFold_accumulates`, fixed by `mulAddFold_accumulates_inv`. Worth treating as a rule: **a fold or
multi-pass accumulation must be stated on the increment.**

**Non-vacuity:** `shipped_registers_distinct` (`pBase = 0`, `wBase = 20`, distinct),
`shipped_trade_swaps` (the swap is real at both parities of `m`), and
`trade_is_vacuous_at_equal_bases` — the negative control recording that at `pBase = wBase` every §2
statement holds trivially, which nothing in `srcBase`/`tgtBase`'s types rules out.

### ✅✅✅✅✅ §4 — ONE PASS ACCUMULATES, and the invariant half is DISCHARGED

One pass of `gMultiplyAddRwLoaded` is `forRange "k" 0 numWin (…)` — i.e. `mulAddFold` over the source's
`numWin` inner windows. So the governing rule is `mulAddFold_accumulates_inv`, whose two obligations are
`hpres` (every window re-establishes the invariant) and `hstep` (every window raises the decode by
`word k`).

★★★ **`hpres` is now `windowBody_preserves_WindowInv`.** `onePass_accumulates_of_windowInv` discharges
it. That rule has existed since early in this development and **could not be instantiated at the GE2021
invariant**, because no theorem took a `WindowInv`. §21 supplied one, D4's `henv` weakening put the two
columns at the same environment, and this is where both cash out — the first time the fold rule is used
with the real invariant rather than `inv = True` (which `accumulates_is_the_trivial_invariant` shows
forces `word ≡ 0`).

### ✅✅✅✅✅ §5 — WHY `addr_pinned` EXISTS, finally proved

`Fold/Invariant.lean`'s header has opened, since the bundle was written, with the justification for
carrying an invariant at all:

> `mulAddFold_accumulates_inv` needs its per-window increment to be a function of the WINDOW INDEX
> alone. The increment is `T[tOff + base + addr]`, and `addr` is read out of the STATE. So the fold must
> carry, as an invariant, everything that makes the read produce the same number at window `n` no
> matter which windows ran before it.

**That sentence was never proved.** §5 proves it, and the content is one citation:
`decodeReg_congr` (`Arithmetic/Adder/ContiguousTransport.lean:149`) — **`decodeReg` depends only on the
read-out VALUES.**

* `addr_is_window_determined` — `addr_pinned` makes `SegCfg.addr` equal to a number computed from
  `addrVal n` with **no reference to the state**.
* `increment_is_window_determined` — hence the whole increment `T[tOff + base + addr]` is a function of
  `n`, which is exactly what `hstep`'s `word : Nat → Nat` demands.
* `increment_needs_addr_pinned` — the negative control: two states differing on the address register
  give different increments, so the field is load-bearing and not hygiene.

⇒ **This closes the conceptual loop of Steps 8–9.** The invariant is not hygiene and not a frame for its
own sake: it exists so a state-dependent quantity becomes state-independent. That is now a theorem
rather than a paragraph in a header.

### ✅✅✅✅✅ §6 — THE LAYER BRIDGE: `LaPre` = LAYOUT ⊕ STATE

`hstep` needs `LaPre c bits gSep q` at every state the fold visits. `LaPre`'s nineteen fields (eleven
plus `SegPre`'s eight) split cleanly in two:

| kind | fields | count |
|---|---|---|
| **LAYOUT** — no `c.st` occurs | `gSep_pos`, `SegPre.{layout, anc_out, anc_addr, addr_out, ctrl_out, ctrl_anc}`, `pos_base`, `seg_stride`, `pos_stride`, `seg_len`, `w_le`, `anc_out_acc` | 15 |
| **STATE** — reads `c.st` | `SegPre.anc_clean`, `SegPre.word_clean`, `ctrl_set`, `high_clean` | 4 |

★★★ **`WindowInv` supplies exactly the four state fields** — as `anc_clean`, `word_clean`, `ctrl_high`,
`high_clean`. That is not a coincidence: the fold invariant exists precisely to carry the window
gadget's state preconditions across windows, and `LaPre_of_WindowInv` is the theorem that says so.

⇒ **The boundary between the two obligation layers is a PARTITION of `LaPre`'s fields.** That is a much
sharper statement than "the fold needs the window's preconditions", and it is the payoff of having built
both layers as named-field bundles rather than conjunctions: the partition is *visible*.

New: `CfgGeom` (the 15 layout fields, ∀-state), `CfgAt` (the 7 identifications tying a window-`m`
config to the invariant's parameters), `LaPre_of_WindowInv`.

⚠ **`hstep` remains a NAMED hypothesis** — it is `windowE_value_at` at the fold's environment, and
threading its own obligation list (`hcfg`, `LaPre`, `hno`, `haug_lt`, `haug_ne`) ∀-`k` is a separate
bundle. **The invariant half is discharged; the value half is one named obligation.** Which is which is
now visible in the signature rather than in prose.

#### original note

`gMultiplicationRwLoaded` = pass 0 ⨾ pass 1, and the two passes **TRADE REGISTERS** (main.tex:519-521's
`swap(w,p)` compiled to a static circuit). **Pass 1's target holds `p`, which is non-zero — a
zero-accumulator statement is UNINSTANTIABLE there.** Generalise the statement; do **not** insert a
zeroing stage (that would edit the frozen program, forbidden). Precedent to copy, same circuit,
already kernel-clean: `loop4Inv` / `loop4BodyWiredRT_preserves` / `rowLoop4WiredRT_vtilde`
(`Audit/Gidney2025/Modexp/Loop4/RealModexpLoop4.lean:905,962,1050`) and `accumulating_fold_bridge`
(`…/Fold/RealModexpFold.lean:94`).

### ✅✅✅✅✅ §8 — THE SHIPPED PASS BODY, ANCHORED: a LOAD/ACT/UNLOAD PALINDROME

F2 said `windowBody` (3 factors) is not the shipped pass body `gLaRwAtLoaded` (5). §8 names the shipped
one and anchors it by `rfl`.

★★★ **Its shape is a palindrome:** `c₁ ⨾ c₂ ⨾ inner ⨾ c₂ ⨾ c₁`. The two `copyWindowTo` calls that LOAD
the exponent window and the multiplier window into the address zone are **the same terms** that UNLOAD
them afterwards — compute/uncompute around the lookup-add. That is why `windowBody`'s three-factor
theorems were not wrong, only incomplete: they cover `inner`, and the wrapper is structurally
self-inverse.

★★★ **And it supplies the link F2 said was absent.** `inner`'s tenth argument — `gLaRunwayAt`'s
accumulator base `q` — is **`.var "tgtBase"`**, the pass TARGET. So the accumulator the window theorems
frame and the register §2 proves the passes trade are the **same wire**. That is the `q ↔ tgtBase` tie,
now read off an `rfl` anchor rather than off the source.

★ A side benefit of the palindrome: each factor is transcribed **once**, not twice, which halves the
transcription surface — and `rfl` is what makes the anchor a check rather than a reading.
`loadedAddrE` names the address expression the program spells out **seven** times.

⚠ Scope: §8 says the body has this shape and that the inner accumulator is the target. It says nothing
about the four copies' SEMANTICS — that the address zone is loaded and restored is a value theorem
nobody has written. `loaded_wrapper_is_not_skip` records that the wrapper is four real calls, so the
schema is not satisfied vacuously by `skip ⨾ skip ⨾ inner ⨾ skip ⨾ skip`.

### ✅✅ §8b — THE FRAME LIFT: Step 8's whole frame column, on the SHIPPED body

`Contract.CircIR.denote_frame_loadUnload` (generic, gated in `Workspace/Witness.lean`): **a wire framed
by each of the three factors is framed by the shipped five-factor body.** So every frame theorem of
Step 8 — which was about `inner` — lifts, given two cheap wrapper frames.

★ That is what makes the palindrome useful rather than merely pretty. The wrapper's structural
self-inverseness means **the frame column does not have to be redone**, only extended by two facts about
`copyWindowTo`. `denote_loadUnload_reduces_to_inner` does the same for the value column, reducing it to
`inner` at the loaded state.

⚠★ **The lift needs the wrapper frames ∀-STATE, and that is not free.**
`loadUnload_visits_four_intermediate_states` (proved `rfl`) exhibits the four intermediate states the
wrapper runs at, so a `copyWindowTo` frame keyed to one entry state could not be applied at all four.
Recorded because the ∀-state requirement is exactly what made `iterReady_after_read` unusable one layer
down — it is the property to check FIRST when the `copyWindowTo` frames get written, not after.

⇒ Step 9's remaining value work is now **two `copyWindowTo` facts**, both ∀-state: a frame (which wires
it drives) and a load/restore value theorem. Everything else transports.

### ✅✅✅ §9 — the wrapper's FRAME, and it is ∀-state for free

`copyWindowTo` (`GidneyPrograms.lean:67-71`) is a **CX cascade**:
`forRange "i" 0 w (CX (yBase + j·w + i) (addrBase + i))`. So its write set is the `w` address wires and
nothing else — **the source window is read as a CX CONTROL and never driven.**

★ That is the `writeWires`-vs-`wires` distinction in a **third** place, and it is load-bearing again:
`copyBody_does_not_drive_its_source` proves wire `0` is in `wires` and **not** in `writeWires`. A
`wires`-keyed frame would contain the very registers the cascade copies from.

★★ And `copyBody_denote_frame` comes out **∀-STATE for free**, because
`denote_frame_qubit_of_writeWires` is ∀-state. That is precisely what §8b said the lift requires — so the
∀-state-ness is a property of the TRANSFER, not something to re-establish per gadget. Building the
`writeWires` column paid off here without any new work.

New: `copyBody` + `copyBody_is_library` (`rfl` anchor to the frozen gadget),
`copyBody_writeWires_notMem`, `copyBody_denote_frame`, and two controls
(`copyBody_really_writes`, `copyBody_does_not_drive_its_source`).

⇒ **Step 9's remaining value work is now ONE fact**: `copyWindowTo`'s load/restore value theorem (the
address zone holds the window after the loads and is clean again after the unloads). The frame is done.

### ✅✅✅✅✅ §10 — Step 9's LAST value obligation was already proved, on the `Gate` rail

A reuse search found the load/restore theorems complete, for a `Gate`-level `copyWindowTo` with an
arbitrary target-index function (`Audit/Gidney2025/Modexp/Assembly/RealModexpPerWindow.lean`):

| lemma | line |
|---|---|
| `copyWindowTo_frame` | `:79` |
| `copyWindowTo_at` | `:88` |
| **`copyWindowTo_loads`** — on a CLEAN target, writes the source verbatim | `:100` |
| **`copyWindowTo_involutive`** — re-applying UNCOPIES (the palindrome's restore) | `:130` |

**`copyBody_toGate`** is the bridge: GE2021's `Circ` gadget lowers to that exact `Gate`. Both are a left
fold of `Gate.CX (yBase + j·w + i) (addr i)` over `List.range w` — **the same cascade, written once per
paper** — so the bridge is a `foldl` congruence plus the `0 + k` trap from the register, not a
re-derivation. `copyBody_is_the_same_cascade` states it ∀ width.

★★★ **Sixth time this session** a piece I would have called remaining work was an existing lemma nobody
had connected — after `CallInv`, the `rwEnvOf` pin, `runwayAddendIdx_pair`, `decodeReg_congr`, and
`windowBody_word_clean_at`. Stable enough to be a rule: **in a repo this size, "needs a proof" should be
the conclusion of a search, never its premise.** Every one of those six cost me less than an hour to
find and would have cost days to rebuild.

### ✅✅✅✅✅ §10b — THE TRANSPORT: Step 9's last value obligation is DISCHARGED

`copyBody_represents` (via `CircGateBridge.applyNat_eq_of_toGate_eq` and `copyBody_toGate`) moves both
`Gate` theorems onto the shipped `Circ` gadget. The bridge's three side conditions
(`basisDefined`, `classicalFree`, `ctrlFree`) are all **`rfl`** for a CX cascade — a copy has no `H`, no
measurement and no quantum control, which is exactly why this was the cheap gadget to transport.

* **`copyBody_loads`** — on a clean address zone, the shipped copy writes the source window verbatim.
* **`copyBody_involutive`** — applying it TWICE is the identity, so **the wrapper's two unloads undo its
  two loads exactly**. The palindrome closes.
* `shipped_copy_disjointness` — the two disjointness conditions at the loaded layout (`addrZone = 40`
  above both registers, so `hctrl` is an interval fact; `haddr` is injectivity of `+`).

⇒ **Step 9's value column is complete.** What remains is assembly: ∀-`k` `WindowArgs`/`WindowGeom` at the
loaded numbers, then `hstep`.

### ✅✅✅✅✅ §11 — D3 RESOLVED: the LOADED layout works at BOTH passes

D3 found Step 8's witnesses sit at `q = 0, addrBase = 19` (the `gLaRwAt` family) and **cannot** move to the
other pass: at `q = wBase = 20`, `WindowGeom.iter_lt` would demand `20 < 19`. It concluded ∀-`k` witnesses
at the loaded numbers were needed and absent.

★★★ **They are needed — and they are constructible**, which the objection left open. The loaded chain
gives the address zone its OWN parameter `addrZone = 40`, and `GE2021Paper.lean:334-337` says why:
*"the accumulators alternate between passes, and address registers must not move when they do."* §11
verifies exactly that property:

| fact | |
|---|---|
| `ldLayout_numerals` | stride `12`, `addrBase k = 40 + 12k`, `ancBase 0 = 43`, `ppLow 0 = 46`, `ppHigh 0 = 48` |
| `ldLayout_works_at_both_passes` | both accumulators (`[0,18)` and `[20,38)`) sit below every window's address AND ancilla block, and below `ctrl` |
| **`ldLayout_iter_lt_holds_at_both_passes`** | **the very obligation D3 showed fails at `19` holds at `40`, at `q = 0` and `q = 20`** |
| `ldLayout_regions_tile` | `ppTop k = addrBase (k+1)` — adjacent, no wire unaccounted for, as in §0 |

⚠★★ **And it is TIGHT at the second pass** — `ldLayout_second_pass_slack_is_two`: `accTop = 38` against
`addrBase 0 = 40`, **two wires**. The same theorem records that the `gLaRwAt` family's `19` has NEGATIVE
slack there, so D3's objection was right about *that* family and the resolution is that the loaded chain
is a different, deliberately-chosen layout — not that the objection was wrong.

⇒ Step 9's remaining work is the ∀-`k` `WindowArgs`/`WindowGeom` witnesses AT these numbers (the geometry
is now verified, so they are transcription plus whatever dictionary entries the assembly surfaces), then
`hstep`.

### ✅✅✅✅✅ §11b–§11e — **STEP 9 IS CLOSED**: `hstep` holds at EVERY window of the loaded chain

The four sections that finish it, and the shape is the payoff of Step 8's factoring:

| § | what | gates |
|---|---|---|
| **§11b** | `ldWindowArgs` — the ARGUMENT conditions ∀-`k`, at `GExpr`s that mention `.var "k"` | 2 |
| **§11c** | `ldWireFramed_addr` / `_anc` / `_ctrl` — the three wire families, ∀-window | 10 |
| **§11d** | `ldWindowGeom` — all seventeen geometry fields at a SYMBOLIC window index | 4 |
| **§11e** | **`ldWindowBody_preserves_WindowInv`** — `WindowInv` in, `WindowInv` out, ∀ window | 2 |

★★★ **Two of the three bundles needed loaded versions; the third was reused verbatim.**
`shipped_WindowDict` (§18) transfers unchanged because it is about the WORD and the ACCUMULATOR, which the
loaded chain does not move — only the address zone goes `19 → 40`. That is the bundle boundary doing its
job: relayouting the circuit invalidated exactly the two bundles that mention the layout it changed.
Concretely it also killed a definition — an `ldPos` copy of `shipPos` was written and then deleted, because
a second word family would have forced a second dictionary witness for a definitionally identical function.

★★★ **And §11c is where the real finding is: two of the three wire families are ∀-window with NO bound.**

| family | ∀-window? | why |
|---|---|---|
| addresses `ldAddrBase n + i` | ✓ **unconditional**, every `n` AND every running `j` | `ldPpTop_abuts_next`: window `j`'s workspace ends exactly at `ldAddrBase (j+1)`, so the release's two routes cover `n ≤ j` and `n > j` with nothing between |
| other windows' ancillas | ✓ unconditional, given `n ≠ j` | `n = j` is where the read CLEARS, so §17's value route owns it — `ld_own_ancilla_is_not_framed` proves the frame is unavailable there, so the side condition is not slack |
| the sub-tree control `900` | ✗ **needs `ppTop j ≤ 900`** | see below |

⚠★★★★★ **`ld_ctrl_frame_fails_at_window_71`.** At `j = 71`, `ldPpHigh 71 = 46 + 852 + 2 = 900` — **the
control wire IS window 71's high power-product base**, so the release writes it and neither `off_release`
route survives (the wire is above `ppLow` and below `ppTop`). The tree has room for about `900 / 12`
windows before the control stops being outside a window's workspace. `ldWireFramed_ctrl` therefore takes
the inequality as a HYPOTHESIS rather than assuming `j < numWin`, and `ld_ctrl_bound_holds_at_shipped`
discharges it at the shipped `numWin = 2` — so the bound is stated where it is needed and satisfied where
the program runs.

**This is R1's pattern found a third time, and it is now a habit worth naming:** the control wire's
position is the one layout fact in this development that is neither derivable nor bounded, and each of the
three times it has come up (`ctrl_below` false at every configuration; `ctrl_off_pp`'s lower disjunct dead;
now `off_release` failing at `j = 71`) it was found by *constructing the witness and watching which field
refused*, never by reading the definition.

★★ **Three Lean lessons, all of which cost a build:**

1. **`omega` cannot unfold, but `rfl` can.** `(GExpr.var "k").eval (("k", j) :: E) []` is an opaque atom to
   `omega` — but a `rfl` equation (`ldAddrBaseE_at`) plus `rw` puts a numeral-shaped term in front of it.
   Adding the lookup lemma to a `simp only` set does *not* work; naming it as a rewrite does. An earlier
   attempt deleted the bridge lemma as unprovable; it was one `rfl`.
2. **A bridge lemma must mention only what it depends on.** The bridges were first stated at
   `rwEnvOf 6 3 4 0`; `WindowGeom` builds `rwEnvOf bits gSep (gSep + 1) q`, so the tail arrives as
   `rwEnvOf 6 3 (3 + 1) 0` — defeq, **not syntactically equal**, and every `rw`/`simp only` silently failed
   to fire. Generalising the tail to a variable `E` fixed all of them at once. Third time `gSep + 1` vs `4`
   has cost a build in this development.
3. **`0 + k` is not `k`.** `Nat.add` recurses on its second argument, so `0 + k` is not defeq to `k` and a
   witness stated at `WindowArgs (0 + k)` will not instantiate a theorem expecting `WindowArgs j`.

**Honest scope of §11e.** It is the INDUCTIVE STEP of the window fold on the `Circ.denote` rail, at the
loaded layout, for every window index satisfying the control bound. It is not the fold (that is
`mulAddFold_accumulates_inv`'s composition), and `Circ.denote` sends `.H`/`.Rz` to the identity, so nothing
in Steps 4–9 sees a phase. **Step 11's `toBaseCom` weld remains untouched by all of it.**

### ✅✅✅✅✅ §11f–§11g — THE WINDOW LAYER CLOSES: the FOLD preserves the invariant, on a witness

Three additions, and the first one was a vacuity hole I put there myself one round earlier.

**§11f — `Fold/Witness.loaded_WindowInv`. §11e was at risk of being about nothing.** The repo's only
`WindowInv` witness is `shipped_WindowInv`, at the `gLaRwAt` family's `addrBase n = 19 + 12n`,
`ancBase n = 22 + 12n`, `ppTop = 31`. §11e is stated at the LOADED `40`/`43`/`64`. **A preservation
theorem whose hypothesis class is empty is a theorem about nothing, and `#verify_clean` cannot tell** —
which is verbatim the failure mode `Fold/Witness.lean`'s own opening paragraph was written to record,
recurring in the same file one round later. `loaded_WindowInv` discharges all nine fields at the loaded
numbers, and §4c composes it with §11e so the antecedent is CONSTRUCTED rather than assumed.

★★ Two of the nine transfer by direct citation: `iter_ready` and `no_overflow` mention only `gSep`, `q`,
`pcg` and the state — never the address zone — so `shipped_WindowInv`'s proofs *are* the loaded proofs.
The same layout/state split that let §18's dictionary be reused verbatim.

**§11g — the FOLD, and a missing LIBRARY rule was the only obstacle.** `Fold/Workspace.mulAddFold_preserves`
demands `hstep` at **every** `k : Nat`. §11e's step needs `ppTop j ≤ 900`, so it is available below a bound
and nowhere else — and the unbounded rule cannot accept it *even though the loop runs twice*.

★★★ **The engine for the bounded rule already existed and only the spelling was missing.**
`Contract.CircIR.foldl_invariant_mem` (`:240`) is the membership-restricted fold induction, added earlier
for the frame column. The bounded loop rules are five lines on top of it:

| new | file | role |
|---|---|---|
| `denote_forRange_invariant_lt` | `Contract/Instances/CircIR.lean` | `hstep` only at `k < hi − lo` |
| `denote_forRangeH_invariant_lt` | same | same fold, so the same proof |
| `denote_forRange_invariant_of_forall` | same | recovers the unbounded rule, so nothing is lost by preferring the bounded one |
| `mulAddFold_preserves_lt` | `GE2021/Fold/Workspace.lean` | the GE2021 spelling |

**Seventh time** a piece I would have called remaining work was an existing lemma nobody had connected —
after `CallInv`, the `rwEnvOf` pin, `runwayAddendIdx_pair`, `decodeReg_congr`, `windowBody_word_clean_at`,
and `copyWindowTo_loads`. This one is the sharpest instance of the rule, because the gap was **in the
spelling, not the mathematics**: the bounded fold rule was present and the bounded loop rule was absent, so
a caller holding a bounded step had nothing to call and would reasonably conclude the rule did not exist.

⚠★★ **`numWin` is `.lit 2`, not `.var "numWin"`, and that is load-bearing.** F3's
`rwEnvOf_leaves_numWin_unbound` shows `rwEnvOf` does not bind `"numWin"`, so `GExpr.eval`'s `.getD 0`
makes the trip count ZERO and §11g would hold for the EMPTY fold. `ldFold_really_runs_twice` pins both
halves (`.lit 2` evaluates to `2`; `.var "numWin"` evaluates to `0`) so the vacuity cannot be read back in.

**The strongest statement the window layer now supports** is `Fold/Witness.loaded_fold_preserves_the_witness`:
axiom-free, antecedent DISCHARGED, on `Circ.denote`, naming the concrete two-window fold the loaded chain
builds at the program's own control wire, with the trip count pinned. It still says nothing about a phase.

Also: `ldWindowBodyC` / `LdInv` name the ten-argument body and the nine-argument invariant once, which
shortened four statements; and `Fold/Witness.lean`'s header Scope paragraph — which claimed
`windowE_preserves_WindowInv` "still does not exist" — was **stale in both halves** and is corrected.

### ⚠⚠⚠ AUDIT PASS ON §11b–§11e (31 read-only agents) — one confirmed defect, and four "refuted" findings that were REAL

Four skeptic lenses (vacuity, claims, controls, reuse), each finding adversarially verified by an
independent refuter told to default to *refuted*. Result: **1 confirmed, 23 refuted.** ★★★ **Then I
checked the refuted bucket myself, and five of them were correct.** A refuter instructed to default to
refute will discard true findings; **"survived adversarial verification" is a filter, not a verdict**, and
the cheap check is to re-derive the specific claims rather than trust the aggregate.

**A1 — CONFIRMED, and it was the R5 failure mode live in my own new code.** `ldAddrBase_is_program_anchored`
anchors `addrZone = 40` and **nothing else**. The stride `12` and the address width `3` were hand-typed,
and reachable from the program only through `shipW = (var "w").eval shipEnv []` — but **the loaded family
has no parameter `"w"` at all** (`GE2021Paper.lean:327-328`). Its width is `wExp + wMul`, its stride
`2(wExp+wMul) + 2^⌊·/2⌋ + 2^⌈·/2⌉`, and `fullEnvG` binds `w = 3` INDEPENDENTLY of `wExp = 2, wMul = 1`
(`:1129`). The numbers agreed **by coincidence of arithmetic**, and `ldLayout_numerals` proved
`ldStride = 12` by `decide` from the `def` — a tautology with zero program contact.

Fixed: `ldWidthE` / `ldStrideE` (the program's own expressions), `loadedAddrE_eval` (`rfl` — so
`ldStrideE` IS the subexpression `loadedAddrE` multiplies `k` by, and `loadedAddrE` is already `rfl`-tied
to the frozen body), `ldLayout_is_program_anchored`, `ldAddrBase_is_the_program_expression`, and
`ldStride` is now the plain numeral `12` with the formula living in the anchor. The control that was
missing is `ldLayout_anchor_catches_a_width_change`: at `wMul = 2` the program's stride is `16` and the
anchor FAILS. ★ `wMul` is evaluated **nowhere else in the repo**, so nothing would have caught it — and
width `4` is the layout `Preservation.lean:1627` records as internally BROKEN (`kL = kH = 2`, overlapping
power-product blocks). Without the control the certificate would have stayed green about a circuit that
is both not the program's and incoherent.

**A2 — the prose defect was worse than reported, and made a hypothesis too strong.** I wrote that "the
tree has room for only about `900/12` windows before that stops being true". **False.** The frame fails at
**exactly one** index: below `71` the workspace top clears the control (`ppTop ≤ 892`); above `71` the
workspace BASE has passed it (`ppLow ≥ 910`) so the release's LOWER route applies again. Only at `j = 71`
is the control strictly inside `[ppLow, ppTop)`.

So `ldWireFramed_ctrl`'s hypothesis `40 + j·12 + 12 ≤ 900` (i.e. `j ≤ 70`) was **stronger than the truth**,
and had propagated into `ldWindowGeom`, §11e and §11g. All four now take `j ≠ 71`, with
`ld_ctrl_frame_holds_everywhere_else` proving the accurate statement and `ld_ctrl_both_routes_are_live`
showing the disjunction is not one route in disguise (`j = 70` takes only the upper, `j = 72` only the
lower). ★ The shape of this error is the recurring one: **the arithmetic was right and the
GENERALISATION from it was invented.**

**A3 — four duplicates, all in the "refuted" bucket, all real.** Every one is now a citation:

| mine | what already existed |
|---|---|
| `ld_word_lt_addrZone` (`interval_cases`) | `RunwayChain/Layout.pos_lt_addrBase` — ∀-parameter, `decide`-free, at the sharper bound `< 19` |
| `ld_acc_span` | `Preservation.shipped_adder_bound`'s first conjunct |
| `ld_addend_idx` | `Preservation.shipped_high_clean_wire`'s first conjunct — **the fourth** statement of `runwayAddendIdx 3 0 5 = 15` |
| `ld_seg_lt_addrZone` | `ldLayout_iter_lt_holds_at_both_passes`'s first conjunct, **340 lines up in the same file** |

The `pos_lt_addrBase` reuse pays twice: it also removes the `w = 3` coincidence, since its hypotheses are
about `gSep`/`pieceLen`, which the loaded family does carry.

### ✅✅✅ A4 — THE TABLE OFFSET: `.lit 0` was the wrong instance, and the fix cost nothing

The remaining audit finding, and it was the sharpest of the lot. §11b–§11e ran the read at
`tOffE = .lit 0` and `aenv = []`. The frozen program's offset is `((2m + pass)·numWin + k)·tSize`
(`GE2021Paper.lean:362-363`) — **the one argument of the shipped read that genuinely moves with the
window**. So the ∀-`k` object shared ONE table slice across every window, and the empty `ArrEnv` erased
the lookup table entirely. Neither makes a theorem false; both make it a theorem about a circuit the
program does not build — R5 again, in the two argument slots nobody had looked at.

★★★ **The repair costs nothing, and that is the finding.** `tOffE` is **inert in the entire geometry**:
`WireFramed` never mentions it, and `WindowArgs`'s only condition on it is `jt : "j" ∉ tOffE.freeVars []`.
Every layout argument is a `.lit`, so every `eval` is `aenv`-independent. §11c–§11g are now stated
∀ `aenv` and ∀ `tOffE` satisfying that one condition — **strictly more general** than the `.lit 0`/`[]`
version, at the cost of threading two parameters.

| new | what it gives |
|---|---|
| `ldTOffE` | the program's offset, named |
| **`ldTOffE_is_the_program_offset`** | **`rfl`** — so `ldTOffE` is not a transcription of the program's expression, it IS the subterm (§7's anchor, with the offset named) |
| `ldTOffE_is_window_dependent` | `"k" ∈ freeVars` — the slice really moves |
| `lit_zero_offset_is_window_independent` | ⚠ `.lit 0` satisfies `jt` too and moves with nothing, so **`jt` alone never distinguished the program's offset from the degenerate one** — which is why the fix is generality plus a control, not a stronger field |
| `ldWindowBody_preserves_WindowInv_at_program_offset` | §11e at `ldTOffE` |

`Fold/Witness.loaded_fold_preserves_the_witness` is now: axiom-free, antecedent discharged, on
`Circ.denote`, at the program's own control wire AND its own table offset, ∀ `ArrEnv`, trip count pinned.

★ Worth naming as a rule, because three of the four audit findings had this shape:
> **A witness slot nobody looked at defaults to the degenerate value.** `.lit 0`, `[]`, `w` instead of
> `wExp + wMul` — each was a slot where the obligation imposed no condition, so nothing forced the
> program's value, and `#verify_clean` was green either way. **The question to ask of every argument in a
> witness is not "is this allowed?" but "is this the program's?"**

### ✅✅✅✅✅ §11h — THE SECOND PASS. The audit list is now EMPTY.

The last item: §11b–§11g were at `q = 0`, and the loaded chain runs `gMultiplyAddRwLoaded` at both
passes, pass 1 accumulating at `wBase = 20`. §11's `ldLayout_works_at_both_passes` covered the LAYOUT
there; nothing covered the preservation column.

★★★ **The layout/state split paid a fourth time, and this is the cleanest instance of it.** Of
`WindowGeom`'s seventeen fields, only those comparing a wire to the ACCUMULATOR are `q`-dependent; the
address-zone ones are not. So §11c's three `WireFramed` families are now stated **∀ `q ≤ 20`** — one
hypothesis, discharged by `omega` — and are cited *unchanged* at both passes. What is genuinely per-pass
is only the word family (`q + 2`, so `{22,24,26,31,33}`), the addend index, and the dictionary.

| new | |
|---|---|
| `ld_word_lt_addrZone_at` | ∀-`q`, and **`pos_lt_addrBase` already covered both passes** — the reuse from A3 paid again immediately |
| `ldWindowDict20` | `pos_eq` is **`rfl`**, because `ldPos20` is defined as the read's own `runwayAddendIdx 3 20` rather than a transcribed list |
| `ld_seg_lt_addrZone20` | `ldLayout_iter_lt_holds_at_both_passes`'s SECOND conjunct — proved rounds ago for exactly this |
| `ldAddendFramed20`, `ldWindowGeom20` | the per-pass geometry |
| `ldWindowBody20_preserves_WindowInv`, `ldMulAddFold20_preserves_WindowInv` | step and fold at pass 1 |
| `Fold/Witness.loaded_WindowInv20`, `loaded_fold20_preserves_the_witness` | the witness, and the fold run on it |

★ **The state is the SAME `wState`.** The loaded chain moves which wires the arithmetic uses, not which
wires are set, and `wState` sets exactly one — the control. So the sparsest witness serves both passes.

⚠ `q ≤ 20` is not decoration: `ld_second_pass_bound_is_tight` shows the accumulator ends at `38` against
the address zone's `40` — two wires — and at `q = 23` it would end at `41` and `off_acc` would be FALSE
for every address wire.

**★★ Two findings the compiler produced, not me.**
1. **`tOffE` needs no hypothesis in the geometry.** A draft threaded `"j" ∉ tOffE.freeVars []` through
   `ldWindowGeom`; Lean reported it unused in all seventeen fields. So the table offset is inert in the
   geometry *as a theorem*, not as my reading of the definitions — a better form of the same claim, and
   the reason A4's generalisation was free. The hypothesis is dropped.
2. **`ldWindowArgs`'s `leH` pinned the environment tail to `q = 0`** via a `show` at the reduced form,
   and had to be rewritten through the §11c bridges when pass 1 arrived. Same lesson as the bridges
   themselves, one level up: **name only what you depend on.** The four `*_at` bridges also moved into
   §11b, since §11b now needs them — and are now ∀ tail AND ∀ `ArrEnv`.

⇒ **Every item the 31-agent audit raised is closed.** The window layer is: ∀-window, ∀-`ArrEnv`, at the
program's own control wire, stride, address width, and table offset, at BOTH accumulators, with a
constructed witness at each and both trip counts pinned. On `Circ.denote`, which cannot see a phase.

### ⚠⚠⚠ SKEPTIC PASS ON `Fold/TwoPass.lean` — one FALSITY and four scope defects, all mine, all fixed

Two skeptics on the same day's work. Findings, in severity order:

| # | defect | fix |
|---|---|---|
| **F1** | **`CfgAt.pos_eq : c.pos = pos` is UNSATISFIABLE at the shipped configuration.** `CfgGeom` forces `c.pos j ≥ q+2 ≥ 2` at every `j`, while the repo's only `WindowInv` instance uses a five-element list whose out-of-range default is `0` (`wPos 5 = 0`). **The R1 pattern again** — true in the abstract (`pos := c.pos` makes it `rfl`), false at every shipped configuration. | bounded to `∀ j, j < W → c.pos j = pos j`, as `WindowDict.pos_eq` already was, for the same reason |
| **F2** | **§4 is about the WRONG OBJECT.** `windowBody` is 3 factors (inlined `gLaRunwayAt`); the shipped pass body `gLaRwAtLoaded` is **5** — two `copyWindowTo` loads and two unloads around it, and they are the ONLY place `srcBase` occurs. So §1–§3 (the trade, living in `gLaRwAtLoaded`'s argument list) and §4 are about **different terms**. | §4 rescoped to the unloaded chain, with the five-factor body and the missing `q`↔`tgtBase` link written out |
| **F3** | **Empty-range vacuity.** `rwEnvOf` binds only `bits/gSep/pieceLen/q`; `numWin`, `W`, `ctrl` are unbound and `GExpr.eval`'s `.getD 0` makes them `0`. At the program's own `.var "numWin"` the fold runs **zero times** and the conclusion collapses to `dec = dec + 0`. | §4b: `rwEnvOf_leaves_numWin_unbound` + `rwEnvOf_binds_its_four` |
| **F4** | **The shipped witnesses don't fit §4.** They are at `q = 0, addrBase = 19` (the `gLaRwAt` family); the loaded chain uses `addrZone = 40`, `q ∈ {0,20}`, and at `q = 20` `WindowGeom.iter_lt` would demand `20 < 19`. | recorded in §4's scope note; ∀-`k` witnesses at the loaded numbers remain open |
| **F5** | **§5 never reached `SegCfg`.** Its theorems were about a re-typed `decodeReg …`; the `CfgAt` identification existed and was **never applied**. | `cfg_addr_is_window_determined` — the corollary that actually reaches `SegCfg.addr` |
| **F6** | `laPre_state_fields_are_four : (4:Nat) = 4 ∧ (15:Nat) = 6 + 9` — **a tautology over literals**, mentioning none of `LaPre`/`SegPre`/`WindowInv`, so unable to fail when a field moves. Its number was also wrong (13 layout leaves, not 15; `LaPre` has 10 fields, not 11). | **deleted**; counts corrected. `LaPre_of_WindowInv` is the only regression test worth having |

★ Also caught by the compiler, not the skeptics: I wrote `both_encodings_agree_on_parity : (2m)%2 = (m+0)%2`, which is `0 = m%2` — **false at every odd `m`**. `omega` refused it. Replaced by
`encodings_do_not_agree_pointwise`, which records that the two families' pass encodings are **not**
known to correspond. The "same up to reindexing" claim is exactly the kind that reads as bookkeeping and
is not.

**★★★ The pattern, now with enough instances to state plainly.** Every defect in the last three passes
has been one of three things: a **prose claim** stronger than its theorem, a **witness or control at
parameters the program never uses**, or a **dictionary entry that lived in my head**. Not one has been a
wrong proof. The proofs that compile are right; **what I say about them is where the errors are** — so a
claim of mine is worth exactly as much as the theorem it names, and tallies, counts and "X is subsumed"
judgements should be assumed wrong until derived.

### Step 10 — modexp fold, ∀ exponent — ✅ **DONE, and the instruction became a THEOREM**
State ∀ basis value of the exponent window wires (F4). Do **not** fold the exponent across `m` on a
basis rail.

**`GE2021/Fold/ModExp.lean`, 17 gates.** The instruction is now a fact rather than a convention:

> **`gExpWindowPrep` is the IDENTITY under `Circ.denote`** — `expPrep_denote_id`, every parameter tuple,
> every environment, every state.

Its body is `cif`, `Rz` and `H` and nothing else (`cphaseC c q k = cif c (Rz q k)` by definition,
`GateLang.lean:206`), `denote` sends `.H`/`.Rz` to the identity (`:936-937`), and a `cif` whose body is
the identity is the identity in both branches (`:940`). **So on the basis rail there is no per-`m`
exponent contribution to fold** — a basis-rail fold across `m` would not be weak, it would be empty.
`exponent_register_untouched_by_prep` says it wire by wire: no `denote`-level statement can tell the real
circuit from one that never prepares an exponent.

⚠ That is the same finding as `Unlookup/Workspace.flipStage_denote` one level down, from the same two
`denote` equations. The standing rule *"the phase layer is invisible to value guards"* now has instances
at the release, at the exponent arm, and at every gadget between.

**What IS available here**, all `rfl`-anchored to the frozen program:

| | |
|---|---|
| `gModExpRwLoaded_is_modExpFold` | the fold shape, `rfl` — `forRange m (prep ⨾ mult ⨾ meas)` |
| `expPrepBody_is_library`, `expMeasBody_is_library` | the two exponent stages, `rfl` |
| `modexp_reads_one_exponent_group` | ⚠ **`eWin` is hard-wired to `.lit 0`**, so every multiplication reads the SAME exponent wires; `m` reaches the arithmetic only as table slice and register parity. Paired with `modexp_window_index_would_matter` — at `eWin = .var "m"` the copy really does move, so this is a fact about the shipped `0`, not a triviality |
| `expMeas_denote_acts` + `expMeas_loop_is_nonempty` | ★ the measure stage **is** visible (it writes the record wire and clears the qubit) — an invisibility result needs a visible sibling, or §1 is a statement about a stage that does nothing |
| `modExpFold_preserves_lt` | the bounded loop rule one level up |
| `modExpFold_denote_drops_prep` | ★★★★ the consequence: on `Circ.denote`, `gModExpRwLoaded` **is** `forRange m (mult ⨾ meas)` |

So the exponent arm splits exactly in two, and the visible half is the half carrying no quantum content:
the recorded outcome bits. **Everything the paper's QPE depends on is in the invisible half** — which is
the sharpest available statement of why Step 11 is not optional and cannot be a transcription of Steps
4–10 onto another rail.

Three small notes: `denote_seq_H_of_id` was factored out because a `show` naming the whole body would not
elaborate; `foldl_congr_step` is kept LOCAL rather than added beside `CircIR.foldl_invariant_mem` (one
caller today, and `CircIR` is imported by most of `ProgramAdapters`) — recorded so the decision is
visible; and `expMeas_loop_is_nonempty` is stated POINTWISE because equality of two `DState`s is equality
of functions and not `Decidable`.

### Step 11 — ◐ STARTED: the totality half, and the CONTRAST that makes the step necessary

**`ModExp.lean` §6 (8 gates) + `CircBaseComBridge.lean` §1d (2 gates).**

★★★ **The rail is in much better shape than the plan suggests, and a reuse search is why.**
`CircBaseComBridge.lean` already carried `toBaseCom_seq`, `toBaseCom_forRange_foldl`,
`toBaseCom_forRange_fixed` (∀-parameter!), `cphaseC_toBaseCom`, `mzRecord_toBaseCom` and
`toBaseCom_keeps_H` — and `cphaseC` is *exactly* the exponent arm's gadget. So the first increment was
assembly, not theory.

**What was missing was the TOTALITY column.** The existing loop rules are VALUE-level: each needs an
explicit `cell` for the body. That is right for a weld and wrong for the question a weld must answer
first — *does this program lower at all?* `toBaseCom!` is `.getD Com.cskip`, so a `none` anywhere makes
every claim through it a claim about the identity (that is `comReady_not_sound`, already gated). Two new
generic rules close it: `toBaseCom_seq_isSome` and `toBaseCom_forRange_isSome_of_body` — the second
recovers a `cell` via `Option.get` so callers don't have to invent one.

**On top of them, the GE2021 facts:**

| | |
|---|---|
| `expPrepBody_toBaseCom_isSome` | ★★★★★ the stage `denote` ERASES lowers, ∀ width, ∀ env, ∀ offset |
| `expMeasBody_toBaseCom_isSome` | the measure stage too, via `mzRecord`'s two-branch channel |
| `modExpFold_toBaseCom_isSome` | ★★★★ the whole modexp fold lowers given its three factors do |
| **`expPrep_erased_on_denote_but_lowers_on_density`** | ★★★★★ **the pair, in one theorem** |
| `expPrep_density_is_not_the_identity` | ⚠ `isSome` alone would admit a lowering that emitted nothing; the image has a `Com.useq` head |

⇒ **`expPrep_erased_on_denote_but_lowers_on_density` is the theorem that justifies Step 11's existence.**
Same term, same parameters: the identity on `Circ.denote`, a real channel on `Circ.toBaseCom`. So Step
10's §1 is a fact about the RAIL, not about the exponent arm — and Step 11 is not a transcription of
Steps 4–10 onto another rail but the first work on the only rail that can see the program's phase content.

**⚠ THE NEXT OBLIGATION, named and gated: INSTANTIATION.** `modexp_call_factors_do_not_lower` proves
`toBaseCom` is `none` on the shipped factors, because they are un-inlined `Circ.call`s. So
`modExpFold_toBaseCom_isSome`'s hypotheses are **not** satisfied by `gModExpRwLoaded` as written. The next
increment is `Circ.instantiate` at `ge2021Gadgets` and then the three `isSome`s on the inlined bodies —
for which §6 already supplies the prep and measure halves, leaving **only the multiplication subtree**.

⚠ Scope: `isSome` says the term lowers, not that the lowered channel is correct. **No amplitude is
computed anywhere, and the QPE interference argument is untouched.** The totality half simply has to come
first, because a `none` makes everything downstream a statement about `Com.cskip`.

### ⚠⚠⚠⚠⚠ SURVEY PASS ON STEP 11 (4 read-only agents) — and it corrected the paragraph above

Three lenses plus a synthesis instructed to re-check the load-bearing citations itself. It found one
overclaim, and it was **mine, in §6, written the same hour.**

**★★★★★ D-1 — the exponent corrections fire BEFORE the `H`, on a `|0⟩`-supported wire.** I verified it
from source rather than taking the report: in `expPrepBody` the correction fold's target and the `H`'s
target are the **same expression** `expWire + i`, and the fold is the FIRST factor of the `seq`
(`expPrep_corrections_target_the_pre_H_wire`, `rfl`). That wire is `|0⟩` when the corrections fire —
fresh at `m = 0`, reset by the previous group's `mzRecord` at `m > 0`, which is exactly what
`CircRecordChannel.mzRecord_ctrl_reset:73` proves. An `Rz θ` on a computational-basis-supported wire is a
global phase, so **as a channel every correction is the identity — on the density rail too.**

⇒ **The exponent arm is dead as shipped, for a different reason on each rail**: on `denote` because
`.Rz` lowers to the identity, on `toBaseCom` because the target is an `Rz` eigenstate when they fire.
So §1 is true but not the whole story, and **the density rail does not rescue this arm.** My §6 prose
said the density rail "really is carrying structure the basis rail dropped" — true of the emitted TERM
(`isSome`, `Com.useq` head), false of the channel's ACTION. Corrected in place, with the two levels now
kept explicitly apart. This is the sharper form of the plan's own note C-1, and it is *plan Step 12* —
an owner decision, recorded and **not repaired**.

**★★★ D-2 — `ProgramAdapters/CircRecordChannel.lean` already identifies both of this arm's leaves**, by
`rfl`, with the objects the repo's density theory is stated about: `cphaseC_toBaseCom_scCPhase` (`:106`)
and `mzRecord_toBaseCom_record` (`:55`), plus `mzRecord_ctrl_reset` (`:73`) and `cphaseC_c_eval` (`:116`).
So §6's per-stage `isSome` results are **weaker than what already existed at the leaves**; what they add
is the ∀-parameter composition over the two folds. Eighth instance of the reuse rule. Pointer added.

**★★★★ D-3 — the weld cannot be a term equality at all, and nothing had said so.**
`interleavedPerWindowRecycledFF`'s multiply factor is a *single* `Com.embedU (Gate.toUCom …)`, whereas
`toBaseCom` on the multiply subtree emits a `Com.useq` chain of per-gate `embedU`s. So the target lemma
must be a `c_equiv`/`c_eval` statement, not `= some …`, and the missing object is:

> **`toBaseCom_gateFragment_c_equiv_embedU`** — for a `Circ` in the `{skip,X,CX,CCX,seq}` fragment with
> `c.toGate? env aenv = some g`, `c_equiv ((c.toBaseCom …).getD cskip) (embedU (Gate.toUCom dim (gateShift off g)))`.

**This is the single highest-leverage missing object on the whole rail** — it is what would let Steps
4–9's `Gate`-rail arithmetic enter the density rail at all — and it is ~30 lines, generic, and gates
cleanly. Named here so it is not rediscovered.

**Also worth recording from the survey**, each verified against source:
* `toBaseCom` DISCARDS `.measure`'s classical slot (the arm is `.measure q _`), so programs must write
  `measure q q`; and `.cif` shifts the classical index by `off` while `Circ.denote` does **not**. A
  denote↔density bridge has to reconcile that.
* `forRangeH`/`forRangeDown` have no `toBaseCom` rules — but the GE2021 gadget closure uses neither, so
  they are **not on Step 11's path**. Nor is `ctrl`: the only one in the closure is `ctrl _ (Circ.Z _)`,
  which the repaired `.ctrl (.Rz)` arm accepts.
* No theorem anywhere states `c_eval (… .toBaseCom …) ρ = …`; the only composition of `c_eval` with
  `toBaseCom` in the repo is the *definition* `progOutcomeDist` (`Seam/EndToEnd.lean:95-98`).
* A second, smaller missing bridge: nothing turns the syntactic `Com.useq` fold into the state fold that
  `Contract.invariant_foldRun` consumes, so ~9 call sites re-run the same three-line induction inline.

⇒ **Step 11 is assembly plus two small new lemmas plus one program-level blocker**, and the blocker
(D-1) is Step 12's, not Step 11's.

### ✅✅✅✅ D-3 IS CLOSED — `CircBaseComGateFragment.lean`, 6 gates

The object the survey named highest-leverage, written and proved.

> **`toBaseCom_c_equiv_embedU_toGate`** — for a `Circ` in the straight-line reversible fragment with
> `c.toGate? env aenv = some g`,
> `c_equiv ((c.toBaseCom aenv dim env off).getD cskip) (embedU (Gate.toUCom dim (gateShift off g)))`.

The four leaves are `c_equiv_refl` — `toBaseCom`'s emitted `BaseUCom` and `Gate.toUCom (gateShift off ·)`
are the **same term** at `X`/`CX`/`CCX`. All the content is in `seq`, and it is two moves: `c_useq_congr`
then the repo's own merge identity `c_equiv_useq_embedU_embedU`. Supporting: `cskip_c_equiv_embedU_ID`
(the one leaf identity the repo lacked — it had `ID` inside a `useq` but not bare),
`straightLine_lowers` (the fragment's totality fact, which is what `comReady` provably cannot supply),
and `toGate_seq_split` (factored because both inductions need it).

⚠ `hd : 0 < dim` is load-bearing and only for `skip`, where `Gate.I ↦ BaseUCom.ID 0`.

**⚠⚠⚠ AND THE HONEST LIMIT, gated as `ge2021_arithmetic_is_not_yet_covered`.** Every GE2021 arithmetic
gadget is built from `Circ.forRange`, which the straight-line fragment REJECTS. **So this is the leaf
case of the eventual induction and not yet a tool the program can use** — recorded as a theorem
precisely so "the collapse lemma exists" cannot be read as "the arithmetic is on the density rail".

⇒ **The immediate next increment is the `forRange` arm, and it is bounded.** `toBaseCom`'s loop fold
(`GateLangLower.lean:126-132`) and `toGate?`'s (`GateLang.lean:1009-1014`) are the same accumulate shape
over the same range, seeded at `Com.cskip` and `Gate.I`; the step is the same two moves §3's `seq` case
makes, under a `List.foldl` induction over two `Option`-valued folds, and `cskip_c_equiv_embedU_ID` is
already the seed case.

Two Lean notes: `match h : e with` **generalizes the goal** over `e`, so inside a branch the match
equation is `rfl` and passing `h` is a type error (that is how it was found); and the impossible-branch
arms of an 18-constructor induction are cheapest as
`intro hfrag; exact absurd hfrag (by simp [straightLine])`.

### ✅✅✅✅✅ …AND THE `forRange` ARM IS CLOSED — the fragment now reaches GE2021's arithmetic

`straightLine` accepts `forRange`, and the collapse holds through it. **That is the difference between a
lemma about nothing and a usable one**: every GE2021 arithmetic gadget is a loop, and the previous
increment's own `ge2021_arithmetic_is_not_yet_covered` recorded exactly that gap. It is now replaced by
`straightLine_accepts_a_loop` + `collapse_fires_on_a_loop` — the latter being **the first statement on
this repo's density rail that is neither an `isSome` nor at a numeral**: a ∀-parameter CX cascade's
lowering is channel-equal to one embedded `Gate`.

New: `toGate_forRange_foldl` (the `Option`-eliminating twin of `toBaseCom_forRange_foldl`),
`foldl_pair_some`, `straightLine_translates` (the fragment always translates — needed because at a loop
the per-`k` someness cannot be read off the whole fold's hypothesis without inverting the fold; getting
it *upward* from the fragment is easier and stronger), and `straightLine_still_excludes` keeping the
boundary machine-checked.

**⚠⚠★★★ The Lean trap that shaped the module, and it cost four designs.**

> **Every `match` compiles to its own auxiliary constant.** Two syntactically identical matches in
> different declarations are different terms and do not unify — and it surfaces as a type mismatch whose
> two sides differ *only in bound-variable names*, which is maximally confusing.

Failed: (1) an inline `match` step inside a generic fold lemma; (2) abstracting over the step FUNCTION —
fixes the lemma, not the call site, since the caller must still name the program's match; (3) stating the
fold facts locally — same problem one declaration further in. What works: **eliminate the match on BOTH
sides first.** `toBaseCom_forRange_foldl` already did it for the density side; `toGate_forRange_foldl`
does it for the `Gate` side; with both match-free the collapse is a three-line induction.

★ Stated as a rule, because it will recur on every cross-rail loop proof in this language:
**convert both loop arms to match-free folds before attempting the induction.** Any other order fights
the elaborator. Also worth noting: `CircGateBridge.toGate_forRange_fixed` does *not* serve here — it is
about the TOTAL `Circ.toGate`, which cannot express "the body translates", so it has no `Option` to
eliminate. A reuse search found it and it was the wrong object.

⇒ Of the survey's three residuals, **D-3 is now closed for the shape GE2021 uses.** What remains on Step
11 is R-2 (`RecycledPhiTwinMarginal` — genuinely new mathematics: phase transfer plus a record-band
reindexing) and, above it, the seam re-anchoring. D-1 remains Step 12's.

### ✅✅✅✅✅ …AND THE DOOR IS OPEN ON A GE2021 GADGET — `ModExp.lean` §7

The usable form of the collapse, plus the first application:

* **`CircBaseComGateFragment.straightLine_collapses`** — for any `Circ` in the fragment: it translates,
  AND its density image collapses to one embedded `Gate`. No hypothesis but a `rfl`. §3 takes
  `toGate? = some g` because an inductive proof needs it; a CALLER has a program and a `rfl`, so
  packaging §2b'' with §3 removes the only awkward hypothesis.
* **`ModExp.copyBody_toBaseCom_collapses`** — **the first density-rail fact about a GE2021 gadget in this
  repo.** `copyBody` is the address copy (`forRange "i" 0 w (CX …)`), `rfl`-anchored to the frozen
  `copyWindowTo` by `copyBody_is_library`; membership of the fragment is `rfl`
  (`copyBody_is_in_the_fragment`), so the collapse is an application.
* **`ModExp.exponent_arm_is_outside_the_fragment`** — ⚠ and the partition is machine-checked, not
  asserted: both exponent stages are `false` for `straightLine`. So §6 and §7 split the modexp fold's
  factors by rail-visibility — the arithmetic collapses to a `Gate`, the exponent arm cannot and needs
  the channel theory.

⚠ Scope: `copyBody_toBaseCom_collapses` says the lowered CHANNEL is the embedded `Gate`'s channel. It
does **not** say what that channel computes — the `Gate`-level content is `copyWindowTo_loads` /
`copyWindowTo_involutive` (§10b), and connecting those two is the next step.

★ The pattern now generalises mechanically to every arithmetic gadget in the chain: `straightLine` is
decidable, so membership is a `rfl` and the collapse is one application.

### ✅✅✅✅✅ §7b — WHICH `Gate`, and therefore the PROVED CONTENT

`copyBody_toBaseCom_collapses` binds the `Gate` existentially, which is enough to say "the density image
is one embedding" and **not** enough to use it. §7b names it:

* **`copyBody_toGate_option`** — `copyBody.toGate? env aenv = some (copyWindowTo w yBase j (· + addrBase))`.
  ⚠ Not a restatement of §10's `copyBody_toGate`: that one is about `Circ.toGate`, which is lossy-total
  and takes no `ArrEnv`; this is the honest partial `toGate?`, which is what the collapse consumes.
  Proof = `toGate_forRange_foldl` + the same fold comparison §10 makes.
* **`copyBody_density_is_the_proved_gate`** — ★★★★★ the density image of GE2021's address copy IS the
  embedding of the exact `Gate` whose load/unload behaviour is already proved.

⇒ **`copyWindowTo_loads` and `copyWindowTo_involutive` are now one `rw` from the H-faithful rail.** That
is what "Steps 4–9's arithmetic can enter the density rail" means concretely, on one gadget, at every
width/base/window/environment/offset.

⚠ Scope: this identifies the CHANNEL with an embedded unitary. Turning a `Gate.applyNat` fact into a
`c_eval` fact needs one more link — and **⚠ I wrote that the link was "the next thing to look for" and
guessed the wrong file. It already exists:**

> **`Arithmetic/Correctness.uc_eval_toUCom_acts_on_basis` (`:229`)** —
> `uc_eval (Gate.toUCom dim g) * f_to_vec dim f = f_to_vec dim (Gate.applyNat g f)`, given
> `Gate.WellTyped dim g`. Proved by induction over all five `Gate` constructors.

**Ninth instance of the reuse rule**, and the most embarrassing kind: I named a missing object and
pointed at `Arithmetic/GateToUCom.lean`, which holds only the *optimizer* bridges; the generic
basis-faithfulness theorem is in `Correctness.lean` and is cited by name in two other modules already
(`BabbushQROMResource.lean:238`, `PowerProductLookup/MultiTargetWrite.lean:94`). **A one-line grep for
the concept, not the filename, would have found it — the same failure the rule exists to prevent.**

⇒ So the chain from the program to the proved Boolean content is complete in principle:

| link | status |
|---|---|
| `copyBody`'s density image ⩮ `embedU (toUCom (gateShift off copyWindowTo …))` | ✅ `copyBody_density_is_the_proved_gate` |
| `uc_eval (toUCom dim g)` on a basis vector = the `Gate.applyNat` result | ✅ `uc_eval_toUCom_acts_on_basis` |
| what that `Gate` computes | ✅ `copyWindowTo_loads` / `_involutive` |

**The real residual is the side condition, not the bridge**: `Gate.WellTyped dim (gateShift off (copyWindowTo …))`
— every wire index in range. That is a layout obligation of exactly the kind Steps 8–9 discharge by the
dozen, so it is assembly; but it is not yet discharged and must not be assumed.

### ⚠⚠⚠⚠⚠ ADVERSARIAL PASS ON THE DENSITY WORK (28 agents) — and the headline scope claim was FALSE

Four lenses, verifiers calibrated **not** to default either way (the previous run's "default to refute"
discarded five correct findings). ~15 confirmed, 4 refuted. The two that matter I verified from source
myself before acting.

**★★★★★ E-1 — `forRangeH` and `forRangeDown` ARE on the shipped GE2021 path, and I claimed they were
not.** Verified by reading the program:

    ge2021FullShor → gModExpRwLoaded → gMultiplicationRwLoaded → gMultiplyAddRwLoaded
      → gLaRwAtLoaded → gLaRunwayAt → gRunwayAdd → cuccaroAdder
        → cuccaroMajChain    = forRangeH     (GidneyPrograms.lean:466)
        → cuccaroUmaChainRev = forRangeDown  (:476)

plus a second, independent `forRangeDown` at `powerProductRelease` (`:321`) via `ge2021Unlookup`. So
**the fragment does not reach GE2021's carry-runway Cuccaro adder — the paper's title gadget — nor the
power-product release.** `straightLine_still_excludes` proves both are out, so the module was
simultaneously proving the exclusion and claiming it didn't matter.

⚠ **The provenance matters more than the error.** This claim came from the *previous* Step-11 survey,
which asserted the closure used neither. **I copied it into a module header and a `-- ★` comment without
checking, and it propagated into three files and two handoff entries.** The standing rule says an agent's
"X does not exist" is a claim requiring evidence — I applied that rule to findings against my work and
not to findings that flattered it. Corrected in the header, in `straightLine_still_excludes`'s docstring,
and in `ModExp` §7, each with the derivation written out.

⇒ **What the fragment reaches today: the address copy and gadgets shaped like it. Not the adder.**
Extending it is `forRange` twice more (`forRangeH` = `foldr`; `forRangeDown` = `foldl` over the reversed
range binding `k` directly), and both rails have matching arms — so it is bounded work, not new theory.

### ✅✅✅✅✅ E-1 IS CLOSED — all three loop constructors, and the ADDER is in the fragment

The gap the audit found is fixed rather than only disclosed. `straightLine` now accepts `forRange`,
`forRangeH` and `forRangeDown`, and the collapse holds through all three.

| new | |
|---|---|
| `toGate_forRangeDown_foldl`, `toGate_forRangeH_foldr` | match elimination on the `Gate` side |
| `toBaseCom_forRangeDown_foldl`, `toBaseCom_forRangeH_foldr` | …and on the density side (⚠ these two belong beside `CircBaseComBridge.toBaseCom_forRange_foldl`; kept local to keep the change to one file — migrate on a second consumer) |
| **`foldl_collapse_free`**, **`foldr_collapse_free`** | the two match-free collapses, factored out of the `forRange` case which had them inline. `forRange` and `forRangeDown` share the first; `forRangeH` needs the second because the `useq` is built on the LEFT of the recursion |
| `straightLine_accepts_all_three_loops` | replaces the two `straightLine_still_excludes` entries that recorded the gap |

★ The match-free-folds-first rule held: with the four elimination lemmas in place each collapse is three
lines, and all six new induction arms went in without a single elaboration failure.

**★★★★ `cuccaro_tower_is_in_the_fragment` (ModExp §7c) — the adder, made checkable.**
`cuccaroMAJ = CX ⨾ CX ⨾ CCX` and `cuccaroUMA = CCX ⨾ CX ⨾ CX` (`GidneyPrograms.lean:438`, `:442`) are pure
straight-line; `cuccaroMajChain` wraps the first in a `forRangeH`, `cuccaroUmaChainRev` the second in a
`forRangeDown`, `cuccaroAdder` is their `seq`, and `gRunwayAdd` a `forRange` over that. **Every
constructor in that tower is now in the fragment.**

⚠ **Modulo inlining, and the theorem's last conjunct pins it**: the shipped bodies reach the leaves
through `Circ.call`, which `straightLine` rejects and `toBaseCom` sends to `none`. That is the same
obligation `modexp_call_factors_do_not_lower` already names — shared, not new — so "the adder is in the
fragment" must not be read as "the shipped term is".

⚠ **And `powerProductRelease` stays OUT, correctly** — `power_product_release_is_a_phase_gadget`. Its body
contains `H`, so it belongs with the exponent arm on the channel side, not in the reversible fragment.
The audit listed it as a second `forRangeDown` on the path; adding the loop arm does not bring it in, and
it should not.

**★★★ E-2 — `gateShift_gateShift` already exists** (`Descent/PPMCompile.lean:125`, reused twice in
`Descent/PushEmbed.lean`). My header gave "it needs a lemma that is not `rfl`" as the reason `embed` is
excluded. **Tenth instance of the reuse rule**, and the second time in one session that I named a missing
object that was already proved. `embed` is cheap to add; it is simply not done, and the header now says
that.

**★★★ E-3 — a control I wrote certified the fold SEED, not the body.**
`expPrep_density_is_not_the_identity` claimed the prep stage's lowering "is not `cskip`" because its image
has a `Com.useq` head. The head comes from the seed: `toBaseCom`'s loop arm seeds at `some Com.cskip` and
steps with `Com.useq acc cell`, so **every non-empty loop has that head whatever the body lowers to.**
Recorded failure mode "guard oracle restates its own input". **Deleted rather than replaced** — a
stronger action-level claim is not merely unproved but FALSE at the shipped ordering (§6b), so there is
nothing for a control to certify and inventing one would be worse than saying so.

**★★ E-4 — `collapse_fires_on_a_loop` assumed the witness it exhibited.** It took `toGate? = some g` as a
hypothesis. Now routed through `straightLine_collapses`, which derives it.

### ⚠⚠ E-5 — THE `dim` SIDE CONDITION, and why it is NAMED rather than closed

The audit's remaining substantive item, and it is right without being a falsity. The collapse is ∀-`dim`
and TRUE, but `uc_eval` pads out-of-range wires, so **at any `dim` below the gadget's top wire both sides
degenerate and the statement carries no information.** A consumer instantiates at the real `dim`, so
nothing is wrong — what is missing is the statement that the real `dim` is large enough.

★ That statement is `Gate.WellTyped dim g`, and **it is the same side condition the next link needs** —
`uc_eval_toUCom_acts_on_basis` is gated on it. So one obligation unlocks both, which is the useful part.

★ The route is already built and **must not be rebuilt**: `wellTyped_foldl_seq` exists in **three**
copies (`RealModexpUnloop2Contig.lean:82`, `RealModexpUnloop3Contig.lean:752`,
`ModExpAtLayoutAdapterInstance.lean:382`). Since `copyWindowTo` *is* a `foldl` of `Gate.seq (Gate.CX …)`,
discharging it is that helper plus per-wire bounds from the shipped layout.

⚠ **Deliberately NOT done.** The three copies have no shared home, and giving them one means editing two
Gidney-2025 modules — outside this handoff's stated scope ("work only on GE2021"). Writing a fourth copy
would be the wrong answer to a duplication finding. So the residual is recorded with its route in the
module header: **`Gate.WellTyped dim (gateShift off (copyWindowTo …))` at the shipped layout, whose
owner-facing prerequisite is a home for `wellTyped_foldl_seq`.**

### ⚠ THE THREE REUSE FINDINGS — ASSESSED FROM SOURCE, verdicts recorded in `CircBaseComGateFragment` §0

These criticise my own work, so I read each target rather than accepting or dismissing. The verdicts
differ; recording them prevents the next session re-raising them.

| finding | verdict |
|---|---|
| `toGate_seq_split` inverts `Contract.CompilerIR.toGate?_compilesSeq` (`:277`) | **true as a description, DECLINED as a change.** That is the FORWARD direction; §2b needs the inversion, whose content is the two-`Option` case analysis plus an injection — the forward equation is only its first line. Citing it adds a `CompilerIR` import to a two-import module to save one line. More coupling for one line is not an improvement; written down so a reader can disagree |
| `Descent.foldl_some_bridge` is a third copy of the Option-fold collapse | **REAL, remedy identified, DEFERRED.** Three instantiations at three types (`List Rot`/`++`, `Gate`/`Gate.seq`, `BaseCom`/`Com.useq`). ★ The remedy must abstract over the STEP FUNCTION — a version with the match inline does not unify across declarations, which is plausibly *why* nobody generalised it. Its home is shared and re-pointing `Descent/Parametric.lean` belongs to that arc |
| `circGrammar`/`circGenerated` already walks the 18 constructors once per IR | **REFUTED, with evidence.** `circGenerated` (`CompilerIR.lean:137`) sends `H`, `Rz`, `measure`, `cif`, `prim`, `call`, `inv`, `ctrl` to `Generated.leaf trivial` — leaves with a *trivial* side condition. It is a COVERAGE fact for compiler soundness over all of `Circ`; it cannot express "this fragment excludes `H`" nor carry `toGate? = some g` into a leaf. Routing the inductions through it needs a fragment-indexed grammar — more work than what it would replace |

★ What the grammar *is* good for, kept as a pointer: for the collapse between a DIFFERENT pair of
compilers out of `Circ`, `CompilerRules.sound` is the reusable route. That argues for the grammar, not
against these inductions.

⚠ Note on method: two of three findings survived contact with the source only partially, and one not at
all — but I checked before deciding, which is the point. The one I declined is declined with a reason a
reviewer can overrule, not silently.

### Step 11 (original plan text) — weld to `interleavedPerWindowRecycledFF`
The measured-oracle-as-channel machinery exists: `measuredUnaryPipeline_channel`, the Bennett
measured-density weld, `good_outcome_density_transport`, and `interleavedFF_eq_coh`
(`RecycledEHInterleavedDeferral.lean:1776`) which already proves the semi-classical/feed-forward
circuit equals the coherent one **as channels**. Rail: `toBaseCom` + `Seam/EndToEnd.lean`
(`ProgramSeam`, already built — the one module importing both layers).

### Step 12 — the exponent-arm SOURCE repair
A genuine **program defect**, not a proof gap: the fold happens before `H` onto a `|0⟩` wire, group
`m` reads record slots written later, and the angle index is off by one. Fixing it edits the frozen
program. **Owner decision — do not do it unsolicited.**

---

## 5b. ★★★ THE RESIDUAL IS A TRANSPOSITION, NOT NEW MATHEMATICS (finding, 2026-07-28)

Steps 6, 7 and 8 all end at the same residual: their footprint hypotheses (`∉ wires`) are discharged
at the shipped configuration but not ∀-parameter, because `Unlookup/Layout.lean`'s
`ppBody_confinedIn` / `relBody_confinedIn` are stated at BARE `.var` arguments while `unlkAt`
applies the same bodies at COMPOUND ones.

**A search for existing proof found that the entire theory is already in the repo.** Do not write a
`GExpr`-generalisation of the footprint column — transpose what exists.

**Already proved and directly usable:**
- `FormalRV.Contract.CircIR.eval_subst` / `eval_subst_var` / `eval_subst_pred`
  (`Contract/Instances/CircSyntax.lean:424-455`) — ★ *substitute-then-evaluate = evaluate-in-the-
  extended-environment*, at the `GExpr` level. **LIVE**; its own docstring says it exists so that
  "every leaf certificate transfers to its use site inside a composite".
- `FormalRV/Descent/CallInv.lean` (builds clean; nothing imports it — an orphan holding real proofs)
  carries the whole `Circ`-level theory on the `applyNat` rail:
  `EnvEq` `:459`, `EnvEq.cons` `:464`, `eval_congr` `:474`, `applyNat_congr` `:499`,
  `sigmaEval` `:639`, `envEq_bind` `:679` (★ the environment-REORDERING lemma the `forRange` arm
  needs), `SubstAt` `:720`, the per-constructor rules `R_*` `:725-890`, `substAt` `:861`,
  `beta_call`, `loopBinders` `:934`, `AvoidsB` `:942`, `AvoidsB.mono`/`.filter`,
  `eval_cons_notFree` `:954`, `stable_of_avoids` `:997`, and the proved capture counterexample
  `substE_capture` `:1123`.

**Two structural facts, both VALIDATED by measurement this session:**
1. `ppBody E₁ E₂ E₃ = (ppBody (.var "k") (.var "addrBase") (.var "ppBase")).substE σ` **by `rfl`**,
   and likewise for `relBody`. So applying a body to compound arguments IS a substitution into the
   bare-parameter body — no bridge lemma needed for that step.
2. `AvoidsB` HOLDS for the shipped substitution. Measured:
   `loopBinders (ppBody …) = ["i","S"]`, `loopBinders (relBody …) = ["i","S","i"]`, while the
   shipped σ's free variables are `{w}`, `{addrBase}`, `{ppLow}` (low half) and
   `{w}`, `{addrBase,w}`, `{ppHigh}` (high half) — disjoint from the binders. A negative control
   (σ mentioning `"i"`) correctly fails.

### ✅ DONE 2026-07-28 — `FormalRV/Shor/ProgramAdapters/CircSubst.lean` (9 gates)

The transposition is built, and it imports the existing theory rather than restating any of it:
- `wires_congr` — the `wires` analogue of `applyNat_congr`. Lookup-equal environments give the same
  footprint.
- `wires_substE` — the `wires` analogue of `substAt`:
  `(c.substE σ).wires env aenv = c.wires (sigmaEval σ env ++ env) aenv`, under
  `AvoidsB σ (loopBinders c)`. The three loop arms are `stable_of_avoids` + `envEq_bind` +
  `wires_congr`, exactly the shape `R_ForRange` uses.
- `confinedIn_substE` — ★★ **the transfer rule**: to bound the footprint of a gadget body applied to
  COMPOUND arguments, prove the bound once at the gadget's own parameter names, in the environment
  `sigmaEval σ env ++ env` that binds them to the arguments' values — where the leaf certificate's
  `eval_var_here` hypotheses hold definitionally.

**The `sigmaEval`/`aenv` mismatch did NOT require the 45-site refactor.** It is closed by an
array-freeness hypothesis on the substituted arguments plus `ArrEnvIrrelevance.gexpr_eval_congr`
(*an array-free expression evaluates independently of the array environment*) — already proved
earlier in this refactor for the same kind of reason. The hypothesis is decidable and holds at every
real call site: a gadget argument is built from parameters and literals, never from a table read.

⚠ **Both side conditions are refuted-if-dropped**, not decoration:
- `wires_substE_needs_AvoidsB` — substituting `x := i` into `forRange "i" 0 2 (X x)` gives footprint
  `[0,1]` (the binder captured the argument) against `[0,0]` for the extended-environment reading.
- `wires_substE_needs_arrFree` — substituting a table read `x := T[0]` gives wire `7` against
  `sigmaEval`'s empty-`ArrEnv` reading of `0`.
Plus `wires_substE_fires`, so the rule is not one whose hypotheses nothing satisfies.

### ✅ INSTANTIATED 2026-07-28 — `GE2021/Unlookup/Footprint.lean` (12 gates)

The transfer is done, and it cost one `rfl` plus two decidable side conditions — **no footprint
reasoning was redone**:

- `ppBody_is_substE` / `relBody_is_substE` — ★ applying a body to ANY arguments IS substituting them
  into the bare-parameter body, by `rfl`. (General, not just the shipped tuple: `substE`'s binder
  filter drops an entry only when its name equals the binder, and `"k"`/`"addrBase"`/`"ppBase"` are
  none of `"i"`/`"S"`.)
- `ppBody_confinedIn_at` / `relBody_confinedIn_at` — ★★★ **the footprints at any argument
  expressions**, i.e. exactly the terms `unlkAt` builds. Proved by `confinedIn_substE` on top of
  `Unlookup/Layout`'s existing certificates, whose three `eval_var_here` hypotheses hold
  definitionally at `sigmaEval σ env ++ env` (`eval_k`/`eval_addrBase`/`eval_ppBase`, all `rfl`).
- `ppBody_notMem_wires` / `relBody_notMem_wires` — ★★ the exact shape Steps 6–8 consume: any wire
  strictly below the address zone is outside both blocks and therefore off the footprint.
- `shipped_low_ok` / `shipped_high_ok` — the side conditions discharged at the frozen call site,
  including the compound `hiAddrE w addrBase = addrBase + w/2`.
- `captured_argument_is_rejected` — negative control: an argument mentioning the inner binder `"S"`
  FAILS `AvoidsB`, so the side condition excludes a real substitution rather than every one.

**The improvement is what the hypotheses are ABOUT.** Steps 6–8 previously assumed facts about
`wires` at one configuration. Those are now consequences of two DECIDABLE properties of three
argument expressions (no binder capture, no table read) plus the layout inequality
`pos j < addrBase ≤ ppBase` — which `RunwayChain/Layout.pos_lt_addrBase` already supplies
∀-parameter.

### ✅ REWIRED (unlookup level) 2026-07-28 — `GE2021/Unlookup/WorkspaceAt.lean` (7 gates)

`unlkAt_clears_word_at` and `unlkAt_frame_at` are the ∀-parameter forms: the four opaque `∉ wires`
hypotheses collapse into

* **ONE layout inequality** — the word sits strictly below the address zone, which
  `RunwayChain/Layout.pos_lt_addrBase` already supplies ∀-parameter; and
* **`PPArgsOK`**, a bundle of DECIDABLE conditions on the three argument expressions (no captured
  binder, no table read, non-empty address halves, blocks above their address halves), discharged by
  `decide` at any concrete call site (`shipped_PPArgsOK`).

`pp_stages_off` is the pivot: one inequality in, four `∉ wires` out.

So the obligation moved from *"know which wires this term touches at these numerals"* to *"the
address zone is above the accumulator, and no gadget argument captures a loop binder or reads a
table"* — a layout statement plus a syntactic one, which is where the content belongs.
`shipped_clears_word_at` re-derives the shipped result through the ∀-parameter route rather than
through a `decide`d footprint.

⚠ `unlkAt_frame_at` keeps ONE explicit hypothesis, and that is honest rather than incomplete:
`resetStage` acts ON the word register, so no layout inequality can frame past it. A caller
discharges it by knowing `p` is not one of the `W` output wires — for the accumulator's augend
positions, by parity.

### ✅ REWIRED (window level) 2026-07-29 — both halves

- `GE2021/LookupAdd/WorkspaceAt.lean` (3 gates) — `laWindow_word_clean_at`: the four `∉ wires`
  hypotheses replaced by the single layout inequality plus `PPArgsOK`. `shipped_…_at` re-derives the
  shipped result through the ∀-parameter route.
- `GE2021/LookupAdd/FunctionalAt.lean` (3 gates) — `laWindow_value_at`: **five ∀-quantified
  `∉ wires` families replaced by TWO layout facts.**
  * `haug_lt` — every augend wire is below the address zone (`pos_lt_addrBase`'s territory).
  * `haug_ne` — no augend wire is one of the `W` output wires. This is PARITY: an augend bit sits at
    an ODD within-segment offset (`augendIdx b i = b+2i+1`), every output wire at an EVEN one
    (`addendIdx b i = b+2i+2`) — the fact `RunwayMulCorrect.segOffset_ne_runwayAddendIdx` proves.

  Four of the five come from `pp_stages_off`; the fifth (the RESET stage) cannot come from an
  inequality at all — it acts ON the word register — so it comes from `resetStage_notMem_wires`
  (added to `Unlookup/WorkspaceAt.lean`), whose hypothesis IS `haug_ne`.

  Pinned at the shipped widths: augend wires `{1,3,5,7} ∪ {10,12,14,16}`, word wires
  `{2,4,6,11,13}` — disjoint, and all below `addrBase = 19`.

**Net effect of the whole substitution thread.** Every footprint obligation in Steps 6–7 is now
either a LAYOUT inequality or a DECIDABLE syntactic condition on gadget arguments. Nothing in the
chain reasons about `Circ.wires` at a fixed numeral tuple any more.

### ⬛ STEP 8 INSTANTIATION 2026-07-29 — workspace half DONE, value half BLOCKED (structural)

`GE2021/Fold/WorkspaceAt.lean` (4 gates):
- `foldWindow_word_clean` — ★★★ **the fold preserves `word_clean` with a genuinely `k`-DEPENDENT
  body**, i.e. window `k`'s regions are `rwAddrBaseE`/`rwPpLowE`/`rwPpHighE` at `.var "k"`. Five
  ∀-`k` hypotheses, all LAYOUT facts, none about term footprints.
  `hpos` is the real content: the output layout does NOT depend on `k` — **the windows share one
  output register**, which is exactly why `word_clean` must be an invariant rather than a frame.
- `windowBody_word_clean_at` — the window with its PREFIX ABSTRACT. Sound because
  `unlkAt_clears_word_at` clears from an arbitrary entry state, so the read and the add are
  irrelevant to `word_clean`.
- `window_regions_move` — anti-vacuity for a risk `Fold/Workspace`'s `.call`-trap theorem does NOT
  cover: a body that is EXPANDED but `k`-INDEPENDENT is a real circuit running the same window
  `numWin` times, which is equally wrong. At `w = 3` consecutive windows are 12 wires apart.

⚠ **THE VALUE FOLD IS BLOCKED, and the blocker is structural rather than a missing lemma.**
A fold body is ONE `Circ` term evaluated at `("k", 0+k) :: env`, so anything differing between
windows must be a `GExpr` mentioning `.var "k"`. The unlookup half qualifies (its regions are
`GExpr`s). **`QROM/Forall/Lowering.qromX` does not**: its layout parameters are `Nat`, injected as
`.lit` (`:87-98`). `qromX_is_window_independent` pins it — the same term reads the same address zone
at every window.

`word_clean` sidesteps this by abstracting the prefix; the VALUE fold cannot, because the QROM's
output IS the content being accumulated. So `Fold/Functional.mulAddFold_accumulates` (proved,
∀-parameter) has no faithful instantiation yet.

### ✅ BLOCKER CLEARED 2026-07-29 — `GE2021/QROM/Forall/LoweringE.lean` (6 gates)

`qromXE` is the segmented QROM's expansion with `addrBase`/`ancBase`/`tOff`/`ctrl` as `GExpr`
(`W`, the output layout and the covered base stay `Nat` — they are the same at every window).

★ **It is a TRANSPORT, not a second induction.** `qromXE` and `qromX` differ only in HOW an index is
written — `.add addrBaseE (.lit d)` against `.lit (addrBase + d)` — and `Circ.toEGate` EVALUATES
every index, so the two lower to the same `EGate`. `qromXE_toEGate` proves exactly that, and then:
- `qromXE_eflat` = `qromX_eflat` composed with it — **the node induction is not redone**;
- `qromXE_lowersToReader` follows, so `FunctionalCorrect`, `RestoresBorrowed`, `ResetSafe` and the
  Toffoli/T counts are available at `GExpr` arguments for free, since each already takes `prog` as a
  parameter.

`qromXE_is_window_dependent` is the payoff, and the exact complement of
`Fold/WorkspaceAt.qromX_is_window_independent`: this gadget's footprint MOVES with `"k"`.

⚠ **The `"j"` side conditions are real.** The leaf is a `forRange "j"` and `tOffE`/`ctrlE` are read
INSIDE it, so neither may mention that binder or the loop would capture it — the same capture
`CircSubst.wires_substE_needs_AvoidsB` exhibits on the footprint rail. Stated as `"j" ∉ freeVars`,
`decide`-able at any call site (a table offset is built from the window index and the slice width,
never from the word-bit binder).

### ⬛ VALUE FOLD 2026-07-29 — per-window DONE, the fold needs an ADDRESS-STABILITY frame

`GE2021/Fold/FunctionalAt.lean` (2 gates) + a supporting refactor:
- `LookupAdd/Functional.windowGen_value` — `laWindow_value` GENERALISED over its prefix. Its proof
  never used `qromX` beyond naming it, so this cost nothing and `laWindow_value` is now its
  one-line instance.
- `windowE` / `windowE_value_at` — one `k`-dependent window (read included) adds its table entry,
  via `windowGen_value` at `prog := qromXE`. `windowE_is_window_dependent` pins that the whole
  body's footprint moves with `"k"`.

⚠ **The FOLD does not follow yet, and the reason is real.**
`mulAddFold_accumulates` demands its increment be a function `word : Nat → Nat` of the window index
ALONE — the accumulated sum must be a fixed number. The per-window increment is `c.word % 2^c.W`,
and `c.word = T[tOff + base + addr]` where `addr = decodeReg (fun i => c.addrBase + i) c.d c.st`
depends on the STATE.

That is the windowed multiplier's actual structure, not an artefact: the sum is well defined only
because the address registers are PRE-LOADED and no window writes them — `GE2021Paper.lean:260-266`
records exactly that (address wires appear in `Circ.wires` but NOT in `Circ.writeWires`).

**So the missing step is a FRAME, not a value theorem**: every window leaves every address register
untouched, hence `addr` — and therefore `word n` — is the same at every state the fold visits.
`Fold/Workspace.mulAddFold_frame` is the rule; `Unlookup/WorkspaceAt.unlkAt_frame_at` covers the
release half; what is missing is that `qromXE ⨾ rwAdder` writes no address wire.

⚠ An earlier draft stated the fold with `hstate : ∀ t n, t.1 = (cf n).st`, which forces every state
to agree and is therefore UNSATISFIABLE — a vacuous hypothesis of exactly the kind `#verify_clean`
cannot see. It was caught by compiling and removed rather than shipped.

⚠ Two Lean traps cost real time here and are worth remembering:
`simp` cannot see through `toEGate` applied to a `Circ` constructor (name each atom by `rfl` first —
**on BOTH sides**; naming only the left leaves the right unreduced), and a `simp only [GExpr.eval]`
that normalises a loop binder will desynchronise any `have` still stated in the unnormalised form.

**Placement note (unchanged).** `wires`/`AvoidsB`/`EnvEq` are pure SYNTAX facts and would sit more
naturally in `Contract/Instances/CircSyntax.lean` (where `eval_subst` already lives, and which
CallInv already imports). `CircSubst.lean` sits at CERTIFICATE tier instead, because R11 forbids a
SYNTAX module importing `FormalRV.Descent.*`. Moving `EnvEq`/`AvoidsB`/`loopBinders` DOWN into
CircSyntax would let both rails share one vocabulary and let this module drop to SYNTAX; that is a
tidy-up, not a prerequisite.

---

## 5c. ⚠⚠ STEP 8's RESIDUAL WAS UNDERSTATED — corrected 2026-07-29 by an adversarial pass

§5b's earlier note said the only thing between the per-window value and the fold was an
address-stability FRAME. **That was wrong on two counts, one of them a defect in this session's own
code.**

**(a) `mulAddFold_accumulates` could not be instantiated non-vacuously. ✅ FIXED.**
Its `hstep` was quantified over an ARBITRARY state — right for an invariant, wrong for an
accumulation. At `t.1 = fun _ => false` the sub-tree control is low, so `read_bit_ctrl_low` says the
read writes nothing, the adder moves the decode by `0`, and the ∀-state `hstep` asserts
`X = X + word k` — forcing `word ≡ 0`. That is the `shipped_fold_accumulates_zero` trap reappearing
at the EXPANDED body. Replaced by `mulAddFold_accumulates_inv` (invariant-carrying), with
`accumulates_is_the_trivial_invariant` showing the old rule is the `inv = True` degenerate case.

**(b) The frame is one of SIX missing pieces, not the only one.** The corrected list lives in
`Fold/FunctionalAt.lean`'s header; in brief:
1. the invariant-carrying rule — ✅ done;
2. a **WRITE-set** frame for window `k`'s OWN address — `ppSet` literally contains the address
   block, so `not_ppSet_of_lt` (which needs `p < addrBase`) cannot reach it. The address is read as
   a CCX control and never written, but `Circ.wires` cannot tell a control from a target, so
   `denote_frame` cannot express this. **No control-vs-target notion exists in the tree.**
3. `ctrl_set` — the read's output is `st ctrl && word.testBit j`; `SegPre` constrains the control's
   disjointness but never its VALUE, and no frame for it exists;
4. `anc_clean` across windows — no supplier; `RunwayChain/Layout.lean:24` disowns it;
5. `high_clean` — no supplier anywhere, and `width_gap_is_nonempty` proves its region is non-empty;
6. `hno` — a bound on the running accumulator VALUE, not a footprint fact.

Plus: a standalone frame needs `0 < gSep`, `gSep ≤ pieceLen`, `W ≤ pieceCount·gSep` explicitly — at
`gSep = 5, pieceLen = 4` the QROM's word write lands ON `addrBase(0)`, and `SegLayoutOK` accepts
that regime. (`LaPre` implies all three; a frame stated on its own does not.)

### ✅ RESIDUAL (2) CLOSED 2026-07-29 — the TARGET-ONLY frame

The adversarial pass said "a control-vs-target notion is required and does not exist in the tree."
It does exist: **`Circ.writeWires`** (`.CX _ b => [b]`, `.CCX _ _ c => [c]` — controls dropped).

`Contract.CircIR.denote_frame_qubit_of_writeWires` — *a wire the circuit never DRIVES keeps its
value, even if the circuit reads it.* Strictly stronger than `denote_frame_qubit` on the qubit
component, and it is what an address register consulted as a CCX control needs.

★ The subtlety that makes it work: `writeWires`'s known unsoundness — its `.measure q _ => [q]` arm
names the QUBIT while `denote` writes only the classical slot — is an **over**-approximation of the
qubit writes, i.e. it points the SAFE way for a frame (`p ∉ writeWires` still implies `p` undriven).
The same arm makes the CLASSICAL half FALSE, and `denote_frame_classical_needs_writeWires` exhibits
that at `measure 0 5`. `writeWires_sees_controls` pins the strictness. No `embedFree` guard is
needed here — that was only ever the classical half's problem.

Supporting inversions added to `CircSyntax`: `writeWires_seq`, `writeWires_forRange`,
`mem_writeWires_forRange` / `_forRangeH` / `_forRangeDown`, mirroring the `wires` ones and sharing
`mem_foldl_append`.

### ★★★ THE DESIGN PRINCIPLE THIS ROUND CONFIRMS — obligation bundles

`SegPre`, `LaPre`, `PPArgsOK` and (next) the fold invariant all follow one shape, and it is worth
stating as a rule for the whole refactor:

> **Bundle a gadget's preconditions as a `structure` with ONE FIELD PER OBLIGATION, each
> individually named, individually dischargeable, and documented with WHY it is load-bearing.**

What it bought, concretely:
* the adversarial pass could name `ctrl_set`, `anc_clean`, `high_clean`, `hno` as *four distinct*
  residuals instead of "the precondition doesn't hold" — each with its own supplier question;
* `PPArgsOK`'s eight fields are individually `decide`-able, so a shipped instance is one `decide`
  per field rather than one monolithic proof;
* a field with no supplier anywhere (`high_clean`) is VISIBLE as a named gap rather than buried;
* removing a field is a detectable change, so a hypothesis cannot be silently weakened.

The anti-pattern it replaces is a conjunction inlined into a theorem statement, where a missing
conjunct reads as "the theorem is just conditional" rather than "obligation N has no supplier."

⚠ **One validated caveat.** The rule is proven on BOOLEAN preconditions. `WindowInv.no_overflow` is
a NUMERIC field — a bound on the running accumulator value, which grows as windows accumulate — and
that shape has not yet been exercised. Bundles for accumulating folds probably want a numeric-
invariant slot as a first-class kind, not a Prop field that happens to contain `<`.

### ✅ RESIDUAL (3)–(6) SCAFFOLDED 2026-07-29 — `GE2021/Fold/Invariant.lean`

`WindowInv` is the fold's obligation bundle, written to the rule above: **seven fields, seven
obligations**, each stated at ONE state so each can be discharged — and FAILED — independently.

| field | why load-bearing | supplier |
|---|---|---|
| `ctrl_high` | the read's output is `st ctrl && word.testBit j`; a low control makes the window contribute `0`. `SegPre` constrains only the control's DISJOINTNESS, never its value — which is why this is a separate obligation | frame (target-only) |
| `addr_pinned` | pins the address content to a fixed family — **this is what makes the increment a function of the window index alone** | frame (target-only) ✅ §2 |
| `anc_clean` | `SegPre.anc_clean` hoisted to the fold: a window clears its OWN ancillas, this carries the others' | `unaryQROMAt_anc_cleared` + frame |
| `word_clean` | the shared output register; the ONE field destroyed and re-established INSIDE each window | `laWindow_word_clean_at` ✅ |
| `high_clean` | the addend bits above `W`; needs PRESERVATION, not re-establishment — nothing writes them (read stops at `W`, Cuccaro restores its addend, release clears only `W` positions) | frame |
| `iter_ready` | what `gRunwayAdd_accumulates` asks | `runwayAddKAt_preserves_IterReadyAt` ✅ exists |
| `no_overflow` | ⚠ NOT a footprint fact — bounds the RUNNING VALUE, so no frame supplies it | **open: needs the numeric invariant** |

★ `qromXE_writeWires` (§2) is the crux and the first consumer of the target-only frame: **the
segmented QROM drives only its ancillas and the word — no address wire.** It reads them as CCX
controls, which is exactly the fact `Circ.wires` provably cannot express.

⚠ Note the earlier "high_clean has no supplier anywhere" finding was half right: it has no
RE-ESTABLISHMENT lemma, but it does not need one — it needs preservation, and that is a frame.

**Stage write sets proved (2026-07-29), all in `Fold/Invariant.lean` §2:**

| stage | drives | lemma |
|---|---|---|
| `qromXE` (read) | its ancillas + the word — **no address wire** | `qromXE_writeWires` ✅ |
| `rwAdder` (add) | the accumulator only; does not even READ an address | reuse `Runway/Workspace.rwAdder_frame` (exists) |
| `measStage` (1) | the `W` word positions | `measStage_writeWires_notMem` ✅ |
| `flipStage` (3) | ★ **NOTHING** | `flipStage_writeWires_notMem` ✅ |
| `ppBody`/`relBody` (2,4) | the power-product block | `ppWritesConfined_of_avoids` ✅ |
| **the whole `unlkAt`** | word ∪ the two pp blocks | `unlkAt_writeWires_notMem` ⚠ **lower half only** |

### ⚠⚠ CORRECTION (2026-07-29, same day): the write-set frame is ONE-SIDED

A 12-agent read-only audit refuted the claim that this table closed the address frame. Three
independent agents confirmed the same defect, and it is now recorded in-tree as a theorem
(`Fold/Invariant.no_single_bound_covers_addr_pinned`).

**The claim that failed.** `WritesAbove` is a HALF-SPACE (`ppBase ≤ ·`), so `unlkAt_writeWires_notMem`
demands `p < ppLow ∧ p < ppHigh`. That frames everything BELOW the running window's power-product
zone — accumulator, word register, and every EARLIER window. But `addr_pinned` reads
`∀ n i, n < numWin → …`, and the shipped layout gives **each exponent window its own address block at
`addrBase + 12k`, all simultaneously live** (`RunwayChain/Bodies.lean:77-96`, `windowStride`;
independently re-derived). Window `n > m` sits ABOVE window `m`'s power products. At `numWin = 2`,
`m=0, n=1, i=0` asks for `31 < 25` — unsatisfiable. **Three of six pinned address wires uncovered.**

**The fix, landed.** Do NOT build a `WritesWithin` combinator library (~250 lines, 11 combinators).
`ppSet` — the EXISTING `Circ.wires` bound — is already two-sided, and `ppBody_confinedIn_at` /
`relBody_confinedIn_at` already deliver it at arbitrary argument expressions. Only the upward
CONSUMER was missing:

| new | file | role |
|---|---|---|
| `not_ppSet_of_ge` | `Unlookup/Footprint.lean` | mirror of `not_ppSet_of_lt`, 4 lines |
| `ppBody_notMem_wires_above`, `relBody_notMem_wires_above` | `Unlookup/Footprint.lean` | ∀-argument |
| `ppTop`, `pp_stages_off_above` | `Unlookup/WorkspaceAt.lean` | one inequality in, four `∉ wires` out |
| `unlkAt_frame_above` | `Unlookup/WorkspaceAt.lean` | the `n > m` half of `addr_pinned` |

`ppTop` is a `max` rather than a chain of ordering hypotheses, so `PPArgsOK` does not grow a field
and `pp_stages_off_above` needs no new layout facts.

**★ The two observables do not order each other.** `Circ.writeWires` separates a CCX control from
its target, which `Circ.wires` provably cannot; `ppSet` is bounded above, which `WritesAbove`
provably cannot. Sharper in one axis, weaker in another — so they coexist, and a frame obligation has
to name which one it is using. That is the generalisable lesson, not the arithmetic.

**Shipped tightness, both directions gated.** `w = 3` ⇒ window `m` occupies `addrBase = 19+12m`,
`ppLow = 25+12m`, `ppHigh = 27+12m`, high block ending at `31+12m`; window `m+1`'s addresses start at
`31+12m`. **Adjacent, not one wire to spare.** `shipped_upward_covers_next_window` proves the bound
fires; `shipped_upward_is_tight` proves wire 30 is correctly NOT covered, so it is not slack.
| `resetStage` (5) | the `W` word positions | `resetStage_writeWires_notMem` ✅ |

### Step 8 gap register (audit-verified 2026-07-29, two workflows, 20 read-only agents)

| # | gap | status |
|---|---|---|
| G1 | `iter_ready` through the unlookup | ✅ **CLOSED** — `Fold/IterReady.lean`, 4 gates |
| G2 | `high_clean` leg (b): adder restores its addend, on the PROGRAM rail | ✅ **transport landed** — `runwayAddKAt_fixes_addend_bit` + `rwAdder_fixes_addend_bit`, `Runway/Workspace.lean` |
| G3 | `ctrl` wire POSITION unstated anywhere in the repo | ✅ named — `WindowInv.ctrl_below` + `ctrl_off_acc` |
| G4 | `no_overflow` stated at the wrong state, hence degenerate | ✅ **RESOLVED** — degeneracy is now a THEOREM; correct obligation re-sited as `PostReadNoOverflow` |
| G5 | `qromXE_anc_cleared` — no ancilla-clearing lemma for the at-indexed read | ✅ **CLOSED** — `QROM/Forall/WorkspaceE.lean`, ∀-state ∀-depth on the denote rail |
| G6 | `windowE_preserves_WindowInv` does not exist | ◐ **CHAINED** — `Fold/Preservation.lean` (25 gates): 3 frame fields survive a WHOLE window body. Value fields remain |
| G7 | ★ `anc_clean`'s wires sit INSIDE `[addrBase, ppTop)` | ✅ **CLOSED** — third direction, `unlkAt_frame_between` |

**★ G1's lesson, which generalises.** `iterReadyAt_iff` is `Iff.rfl`, so `IterReadyAt` is *literally*
a conjunction of `2k` wire readings — preserving it is a FRAME, not an invariant argument. Contrast
`word_clean` (destroyed and re-established inside the window ⇒ needs a value theorem) and
`no_overflow` (bounds a running SUM ⇒ no frame can reach it). **Whether a field is frame-reducible is
a property of how the PREDICATE is written, not of the gadget.** That is the triage question to ask
of every new invariant field before looking for a supplier.

**★ G2's lesson.** `rwAdder_frame` looks like it should supply "the adder leaves its addend alone" and
provably cannot: its hypothesis is *outside the accumulator*, and every addend wire is *inside* it
(`runwayAddendIdx_lt`). The adder does not FRAME its addend, it RESTORES it — a value theorem. The
base-0 `Gate`-rail version (`runwayAddK_fixes_addend_bit`) had existed all along and had never been
transported. **A footprint lemma and a restoration lemma are not interchangeable even when their
conclusions read alike.**

### ★★★ Three findings for whoever picks this up

1. **`WindowInv` has no consumer.** Write `windowE_preserves_WindowInv` FIRST — every gap above is
   otherwise aimed at an unstated goal.
2. ~~The `env`-mismatch blocker~~ **✅✅ RESOLVED 2026-07-29 — and it was never a blocker.**

   Two audits, an adversarial pass, and a fourth agent all treated `("k", 0+k) :: env` vs
   `rwEnvOf bits gSep pieceLen q` as a hard obstruction, on the grounds that `List.cons`
   head-injectivity makes the two environments **provably unequal**. That is true, and irrelevant.

   ★ **The environments differ; the ANSWERS do not.** `"k"` is a concrete string literal, so
   `List.find? (·.1 == "bits")` steps past `("k", j)` by `iota` reduction:

   ```lean
   theorem rwAdder_applyNat_cons_k (j bits gSep pieceLen q : Nat) :
       Circ.applyNat (("k", j) :: rwEnvOf bits gSep pieceLen q) rwAdder
         = Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder := rfl
   ```

   **One `rfl`.** The planned repair — an `EnvEqOn` relation plus a `freeVars`-relative congruence
   over all eighteen `Circ` constructors, ~150 lines — is not needed. `CallInv`'s `EnvEq` family
   (`:459-561`, `applyNat_congr :499`) is real and will matter when a binder genuinely shadows a
   name the circuit reads; it does not matter here.

   > **★★★ A blocker reported as structural should be probed with `rfl` before it is engineered
   > around.** Four independent agents reasoned about the environment as a *list* and concluded,
   > correctly, that it was the wrong list. None asked what `applyNat` actually *does* with it.
   > Consensus among careful readers is not evidence when they are all reading the same wrong object.
3. **`no_overflow` re-siting re-admits its own defect unless `word` is tied to the table.** With
   `word` a free parameter, an instantiator takes `word := fun _ => 0` and the bound collapses back
   to `decodeReg_lt_two_pow`. Any re-siting must ship the anti-vacuity side condition.

### ⚠⚠ ADVERSARIAL PASS 2026-07-29 — defects found in the SAME session's work, and fixed

Ten read-only skeptics over the day's ten modules. **No unsound proof step was found** — every
hypothesis bundle checked is satisfiable and no theorem is vacuous as stated. The defects were all
in what the work CLAIMED, and three were mine from earlier the same session:

| # | defect | fix |
|---|---|---|
| R1 | **`WindowInv.ctrl_below : ctrl < addrBase 0` is FALSE at the shipped program.** Every `ctrl` binding is `900`/`5000`/`9000` (`GE2021Paper.lean:1141,596,649`) against `addrBase 0 = 19`. With `ctrl_off_acc` it admitted exactly ONE wire — `18` — which no call site uses. | field replaced by `ctrl_off_pp : ctrl < addrBase 0 ∨ ppTop ≤ ctrl`; the control sits ABOVE the blocks, so `unlkAt_frame_above` is the applicable frame. `ppTop = 31 ≤ 900` ✓ |
| R2 | **Two gated files, same day, flatly contradicting each other.** `high_clean`'s docstring said the addend-restore "has never been transported"; `Runway/Workspace.lean` had transported it, and `Invariant.lean` imports that file. | docstring corrected; the real remaining junction (index re-association `runwayAddendIdx` vs `addendIdx … + q`) now named |
| R5 | **Three "at the shipped numbers" controls were not at the shipped numbers.** `unlkAt_really_writes` used `w = 4` — which is not just different but BROKEN (`kL = kH = 2` ⇒ the two pp blocks `[25,29)`/`[27,31)` OVERLAP). `qromXE_really_drives_its_ancilla` had 6 of 11 arguments wrong including `d`. `WriteSet`'s control used `ppBody 2 19 25`, a chimera pairing the HIGH half's `k` with the LOW half's bases. | all three restated at `envShipped` / `liveEnv` |
| R6 | **At the shipped LOW half the release's loops are EMPTY** (`kL = 1` ⇒ `forRange "S" 1 (2^0)` is empty), so three `writesAbove` theorems say nothing there. | recorded as a theorem, `shipped_low_half_release_loops_are_empty`, with the high half as the non-empty witness |

**★ The lesson that generalises: an anti-vacuity control at parameters the program never uses is not
a control.** Every one of R5's three had the right SHAPE — a `decide` showing a wire is driven — and
tested a circuit the program does not build. This is the repo's recorded "guard oracle restates its
own input" failure mode in a new dress: right assertion, wrong instance. **Pin controls to
`envShipped` / `liveEnv` by construction, never to hand-typed numerals.**

**★ And R1 is the sharper one.** A `#verify_clean`-gated structure field that is false at every real
configuration is invisible to every tool in this repo: the structure has no consumer yet, so nothing
fails; the field is satisfiable in the abstract, so it is not vacuous; and gates check axioms, not
instantiability. It was caught only by an agent asked to *construct a witness at the shipped
parameters*. **Adding a field to an obligation bundle should be paired with checking that the shipped
configuration satisfies it.**

### ✅ THE WITNESS — `Fold/Witness.lean`, 10 gates

`shipped_WindowInv` satisfies all nine fields simultaneously at
`W=5, d=3, numWin=2, pcg=6, gSep=3, q=0, accTop=18, ppTop=31, ctrl=900`,
with `addrBase n = 19+12n`, `ancBase n = 22+12n`, `pos = {2,4,6,11,13}`, and the sparsest state that
can work (`fun p => decide (p = 900)`). Every number is cited to its source; nothing is assumed.

Seven `nd_*` non-degeneracy theorems on the `GE2021JointWitness` pattern, including two that exist
purely as regression tests:

* **`nd_old_ctrl_field_fails : ¬(900 < wAddrBase 0)`** — the field the bundle carried until
  2026-07-29, recorded as false at the shipped control so it cannot silently return.
* **`nd_new_ctrl_field_holds`** — the replacement, via its upper disjunct.

Also recorded: `nd_ctrl_lower_option_is_dead` — `ctrl_off_acc`'s left disjunct `ctrl < q` is
unsatisfiable at `q = 0`, so that obligation rests entirely on `accTop ≤ ctrl`. A future layout that
moved `q` above `0` would need the field re-checked, not merely re-typed.

⚠ A witness says the invariant is SATISFIABLE at a non-degenerate point. It does not say any window
body preserves it — G6 is still open, and a witness is the precondition for that theorem being worth
stating, not a substitute for it.

### ✅ G7 — the THIRD frame direction, and why there are exactly three

`ppSet` is a union of TWO intervals, so "outside it" has three cases, not two. The middle one is not
an edge case — it is exactly where the AND-tree ancillas live.

At `w = 3` the regions **tile with no wire unaccounted for and none double-counted**:

```
[·, 19)   below            §2   pp_stages_off          (window n < m)
[19, 22)  address blocks        — read as controls, never driven
[22, 25)  ANCILLAS         §2c  pp_stages_off_between   (window n = m)   ← was uncovered
[25, 31)  power products        — the gadget's own workspace
[31, ·)   next window      §2b  pp_stages_off_above     (window n > m)
```

`ppAddrTop = addrBase + ⌊w/2⌋ + ⌈w/2⌉ = addrBase + w = ancBase` **exactly**, and
`ppBlockLo = ppLow = ancBase + w`. So the gap IS the ancilla block, neither slack nor short —
`shipped_gap_is_exactly_the_ancillas` gates both equalities.

**★ The lesson.** Two directions felt exhaustive because "outside an interval" has two sides. But the
footprint is a union of two intervals, and a union of `k` intervals has `k+1` outside regions. The
one that went missing was the interior gap — and it happened to be the one holding a live register.
**When a footprint set is a union, count the complement's components before declaring the frame
complete.**

New lemmas: `not_ppSet_of_between`, `ppBody/relBody_notMem_wires_between` (`Unlookup/Footprint.lean`);
`ppAddrTop`, `ppBlockLo`, `pp_stages_off_between`, `unlkAt_frame_between`,
`shipped_ancillas_in_the_gap`, `shipped_gap_is_exactly_the_ancillas` (`Unlookup/WorkspaceAt.lean`).

### ✅ The first theorems that CONSUME the bundle — `Fold/Preservation.lean`, 8 gates

`unlkAt_preserves_addr_pinned` / `_anc_clean` / `_ctrl_high`. Until now `WindowInv` had nine fields,
a witness, and **zero consumers**: nothing in the repo depended on any field being true.

**★★★ This is where "the two observables are complementary" stops being a slogan.** `addr_pinned`
quantifies over ALL windows, and the running window `m` splits the range with *different proofs on
each side*:

| windows | wire vs. window `m` | route | why the other route provably fails |
|---|---|---|---|
| `n ≤ m` | below `ppLow`/`ppHigh` | `Circ.writeWires` half-space | `Circ.wires` **cannot**: window `m`'s own address block IS `ppSet`'s first disjunct |
| `n > m` | at/above `ppTop` | `Circ.wires` two-sided `ppSet` | `writeWires` **cannot**: `WritesAbove` has no upper bound |

Neither dominates. A gadget whose registers straddle its own workspace needs **both**, and a frame
obligation must name which observable it uses.

`ctrl_high` needs the upward route *and only* the upward route — shipped `ctrl = 900` against a zone
top of `31`, so `p < ppLow` is unsatisfiable. That is exactly the geometry the R1 defect got wrong.

**Also landed:** `denote_frame_qubit_of_writeWires` finally has a consumer. The adversarial pass
found the entire `writeWires` column was syntactic list-membership facts with **nothing reading
them** — `unlkAt_denote_frame_below` is the missing application.

### ✅✅ §8 — THE CHAIN. Three frame fields survive a whole window body.

`windowBody_denote_frame` + `windowBody_preserves_addr_pinned` / `_other_anc_clean` / `_ctrl_high`.
The first statements in this development about the COMPOSITE rather than a factor.

Obligations bundled as **`WireFramed`**, one field per factor, per the design rule — and here the
rule pays a specific dividend: **the three factors need three STRUCTURALLY DIFFERENT reasons for the
same wire to be safe**, and a flat conjunction would hide that.

| field | kind of claim | breaks independently when… |
|---|---|---|
| `off_read_word` / `off_read_anc` | pure DISJOINTNESS | the ancilla or word block moves |
| `off_acc` | INTERVAL complement | `q` or `pieceCount` changes |
| `off_release` | two-sided **or** half-space | the wire crosses the running window's workspace |
| `off_word` | disjointness, needed by BOTH release routes | the word positions move |

⚠ **`windowBody_preserves_other_anc_clean` is `n ≠ m` by necessity, not convenience.** At the running
window `off_read_anc` is *unsatisfiable by construction* — the wire IS `ancBase + i` — because there
the read CLEARS its ancillas rather than framing them. The two cases have different theorems because
they have different truths.

⚠ **Scope.** Three FRAME fields, one window body. `windowE_preserves_WindowInv` (all nine) still
needs `word_clean` (value theorem), `iter_ready` (⚠ `iterReady_after_read` is not ∀-state),
`high_clean`'s index re-association, and `no_overflow` (degenerate as stated).

### ✅ §9 — `WireFramed` witnessed, both routes, three negative controls

Three positive witnesses at window 0 with **literal** arguments (`addrBase=19, ancBase=22, ppLow=25,
ppHigh=27, ctrl=900, d=3, q=0`):

| wire | route | note |
|---|---|---|
| `19` — window 0's own address | release LOWER (`19 < 25`) | |
| `31` — window 1's address | release UPPER | **exactly tight**: `ppTop = 31 = addrBase 1` |
| `900` — the shipped control | release UPPER | the wire the R1 defect got backwards |

★ Literals, not `.var` names, deliberately: the fold's env is `("k", j) :: rwEnvOf 6 3 4 0`, which
binds `bits/gSep/pieceLen/q` and **nothing else** — a `.var "addrBase"` would silently evaluate to
`0` (the `silent-default-lookup` hazard) and the witness would certify the wrong circuit.

**★★ Three NEGATIVE controls.** Positive witnesses show the bundle is satisfiable; negative ones show
it CONSTRAINS. ⚠ **Corrected by self-audit** — an earlier version of this row claimed "failing on
three DIFFERENT fields", which over-reads it. Measured:

| wire | violates | isolates one field? |
|---|---|---|
| `22` = `ancBase 0` | `off_read_anc` only (it **satisfies** `off_acc`: `22 ≥ 18`) | ✅ |
| `9` | `off_acc` only (not a word position) | ✅ |
| `2` = `pos 0` | `off_word` **and** `off_acc` | ✘ |

★ And wire `2` **cannot be improved on**: `shipped_off_acc_implies_off_word` proves that at the
shipped layout every word position lies inside the accumulator `[0,18)`, so `off_acc` IMPLIES
`off_word` and **no wire can isolate `off_word`**. The two fields are independent in the parametric
statement — `off_acc` is the adder's interval, `off_word` the release's measure/reset stages — and a
layout that moved the word register above the accumulator would separate them. But at these numbers
`off_word` carries no weight `off_acc` does not already carry.

Worth stating because "each field has a negative control" is the standard this session has been
holding itself to, and here the standard is **unmeetable for one field for a structural reason**.
Saying so is better than a control that looks like it isolates and does not.

### ⚠⚠⚠ SKEPTIC PASS 2026-07-29 (late) — SIX defects, two of which refute this document

Two independent skeptics over `Fold/Preservation.lean`. **The three compositions are SOUND** — both
agents traced `windowBody_denote_frame`, `windowBody_preserves_IterReadyAt` and
`windowBody_preserves_high_clean` line by line, confirmed all three factors chain, confirmed the
index transports carry no offset error, and independently recomputed the whole shipped layout. No
vacuity, no `by decide`-as-∀, no rail confusion, no R1-class false-at-shipped field.

The defects are in what was CLAIMED. Fixed:

| # | defect | fix |
|---|---|---|
| D1 | **`shipEnv` was a hand-typed COPY of `fullEnvG`, tied to it by nothing.** Change `fullEnvG`'s `gSep` and every theorem kept passing about a circuit the program no longer builds — **R5 still live for 6 of 7 parameters, inside the edit that claimed to close it.** Only `shipCtrl` was anchored. | `def shipEnv := GE2021Paper.fullEnvG`. Still compiles ⇒ the copy was numerically right but structurally unanchored. |
| D2 | **"the first theorems that CONSUME the bundle" is FALSE.** `WindowInv` appears in `Preservation.lean` only in docstrings; every theorem restates field content INLINE — field-shaped, not the structure. Nothing depends on any field being true. | header rewritten; `Witness.lean`'s honest note was right and the header contradicted it |
### ✅✅✅✅✅ §21 — `windowBody_preserves_WindowInv`: THE BUNDLE FINALLY HAS A CONSUMER

`WindowInv` in, `WindowInv` out, across `qromXE ⨾ rwAdder ⨾ unlkAt`, **all nine fields discharged.**
This is the first theorem in the repo that takes the structure as a hypothesis rather than restating
its fields inline — the defect D2 named, now closed.

| field | route |
|---|---|
| `ctrl_high` | §8, frame (both release routes) |
| `ctrl_off_pp`, `ctrl_off_acc` | ★ carried UNTOUCHED — state-free layout conditions |
| `addr_pinned` | §8, frame over the whole window family |
| `anc_clean` | ★ TWO routes — §8 for `n ≠ m`, §17 for `n = m` (there the read CLEARS) |
| `word_clean` | §15, value — destroyed and re-established inside the body |
| `high_clean` | §14, frame ⨾ VALUE ⨾ frame, and it consumes `iter_ready` |
| `iter_ready` | §12, ∀-state on every leg |
| `no_overflow` | ★ §16 — DERIVED from `word_clean` + `high_clean`; carries nothing |

★★★ **A bundle's field count is not its obligation count.** Three of the nine are not independent
obligations: two are state-free, one is a consequence of two others. And one field (`anc_clean`) needs
TWO geometries because the running window is a value theorem while the rest are frames. The obligation
structure of a fold invariant is genuinely not one-per-field — which is exactly what naming the fields
separately made visible.

**Obligations named in `WindowGeom`** (one field per obligation, per the design rule): `W_at`, `d_at`,
`anc_at`, `ctrl_wire`, `addr_wire`, `anc_wire`, `own_acc`, `own_gap`, `own_res`, `addend`,
`iter_word`, `iter_anc`, `iter_lt`, `iter_relword`, `word_inj`, `word_lt`, `word_eqs`.

⚠ **Two more identifications surfaced only when the assembly demanded them**, both previously living in
my head: `pcg / gSep = pieceCount bits gSep` (§18 `pcg_div`) and **`d = dd`** — `WindowInv` quantifies
`i < d`, the read is parameterised by `dd`, and nothing said they were the same number. That is now
`WindowGeom.d_at`. **The assembly is the thing that finds these**; no amount of per-field work does,
because each field is individually consistent with the mismatch.

### ✅✅✅ §21b — `WindowGeom` witnessed at the shipped configuration

Seventeen fields, all satisfied. This is the witness that matters most: `WindowGeom` is the hypothesis
of the only theorem consuming `WindowInv`, so if it were unsatisfiable the whole preservation column
would be about nothing.

★ `addr_wire` and `anc_wire` need case analysis rather than one `decide`, and the reason is the
interesting part: the six address wires split into **two groups taking different release routes** —
`{19,20,21}` the LOWER (below `ppLow`), `{31,32,33}` the UPPER (at or above `ppTop`).
`shipped_addr_wires_split_both_ways` records it, including that `addrBase 1 ≮ ppLow 0` — so a witness
sitting on one side of the split could not have covered the other.

⚠ Trap: `word_inj`'s bound is `(GExpr.lit shipWW).eval …`, which does not present as a literal to
`Nat.decidableBallLT`. Naming it `< 5` (defeq) unblocks the finite case analysis. Same family as the
`gS (gSep+1)` / `1 * x` pair — a term that *reduces* is not a term that *matches*.

### ✅ §20 — the argument-side conditions, factored once

Every per-field theorem in §§1–19 takes the same eight argument-side conditions: `PPArgsOK`, four
`ppLow`/`ppHigh` binder-freeness facts, and the read's three `"j"`-freeness facts. They are shared
because **they say nothing about any field** — they say the gadget's ARGUMENTS are well-formed, which
is the boundary `PPArgsOK` already drew one level down.

`WindowArgs` collects them. This is what makes a whole-bundle assembly writable: without it the
assembly carries eight conditions × six fields and a reader cannot tell per-field content from
boilerplate.

`shipped_WindowArgs` witnesses all eight at the shipped call site.

⚠ **Trap hit again, from my own register:** `AvoidsB` is a `def` returning `Prop`, **not `Decidable`**
— `decide` fails on it. The fix is `Unlookup/Footprint.shipped_low_ok`'s pattern (destructure the
three-entry substitution, decide each argument's `freeVars`). I recorded that trap earlier in the same
session and still reached for `decide` first.

★ `shipped_widths_are_the_disjoint_ones` records what `PPArgsOK`'s width fields are actually
protecting: at `w = 3`, `kL = 1` and `kH = 2` and the blocks `[25,27)`/`[27,31)` are disjoint. At
`w = 4` **both halves are 2** and the blocks `[25,29)`/`[27,31)` OVERLAP — proved as the last conjunct.
That is why the R5 controls, written at `w = 4`, were testing an incoherent layout rather than merely a
different one.

### ✅ §19 — the two missing joint witnesses

§9 states the discipline: every multi-field bundle gets a shipped joint witness, because a bundle
nobody has instantiated is a bundle whose fields have never met reality. Two were shipped without one
and the skeptic called it — now closed:

* **`shipped_AddendFramed`** — five fields at the shipped layout. `x = 5` is the only index in range
  and wire `15` the only wire; it clears the word family, the ancilla block, and both power-product
  bases.
* **`shipped_word_clean_layout_eqs`** — §15's four `wAt_eq_posSeg` side conditions, i.e. that the
  RELEASE's `GExpr` output-layout arguments evaluate to the READ's `Nat` parameters
  (`posBase = q+2 = 2`, `posStride = 2`, `segLen = gSep = 3`, `segStride = 2(gSep+1)+1 = 9`).
* **`shipped_layout_eqs_are_distinct`** — the control: `segLen ≠ segStride`, so the four equations are
  four constraints rather than one repeated. (`posBase` and `posStride` do coincide numerically at
  `2`; the control is that the other two do not.)

Both were satisfiable, so this was a discipline gap and not a falsity — closed anyway, because that is
exactly what was true of `WindowInv.ctrl_below` right before it turned out to be **false at every
shipped configuration**.

### ✅ §18 — the PARAMETER DICTIONARY, which nothing asserted

`WindowInv` takes its parameters ABSTRACTLY (`pcg`, `accTop`, `ppTop`, `pos`, `addrBase`, `ancBase`);
every theorem in §§1–17 is about the PROGRAM's versions. Nothing tied the two together, and the
skeptic pass found the sharpest instance:

> **`WindowInv.iter_ready` reads `IterReadyAt gSep q (pcg / gSep)` while §12 concludes at
> `IterReadyAt gSep q (pieceCount bits gSep)`, and `pcg / gSep = pieceCount bits gSep` is asserted
> NOWHERE.** So §12 did not literally discharge the field it was advertised as discharging — not
> because the mathematics was wrong, but because the dictionary was in my head.

`WindowDict` is that dictionary: six fields, one per identification (`gSep_pos`, `pieceLen_eq`,
`pcg_eq`, **`pcg_div`**, `pos_eq`, `accTop_eq`). `shipped_WindowDict` satisfies it at
`W=5, pcg=6, gSep=3, q=0, accTop=18, bits=6, pieceLen=4`.

★ `pos_eq` is a real check, not a definition unfolded: `pos := shipPos`, the READ's own `posSeg` family
at the derived layout parameters (`{2,4,6,11,13}`), tested against `runwayAddendIdx 3 0`.
`shipped_dict_pins_the_seam` then pins §15's seam — `runwayAddendIdx 3 0 5 = 15` is OUTSIDE the word
family.

⚠ `pcg_div` is NOT redundant with `pcg_eq`: the division needs `Nat.mul_div_cancel`, a theorem.
`pcg_div_of_pcg_eq` records the derivation. Dropping it is exactly the gap that made §12 not discharge
`iter_ready`.

⚠ **`check_layering` caught me trying to import `Fold/Witness.lean`** for the word family — `Witness`
is COMPOSITION tier, `Preservation` is CERTIFICATE, so that is an upward import (R10). Deriving the
family locally from §0's layout defs is both tier-correct and better anchored. The tier checker earned
its keep here.

### ✅ §17 — the `anc_clean` running-window leg, and a judgement of mine retired

`windowBody_preserves_own_anc_clean`. §8 covers `n ≠ m` and **cannot** cover `n = m`: there
`off_read_anc` is unsatisfiable by construction, because the wire IS `ancBase + i` and the read drives
it. Three factors, three kinds — value, frame, frame:

| factor | kind | route |
|---|---|---|
| read `qromXE` | ★ **VALUE** — measurement-based uncompute CLEARS the tree | `qromXE_anc_cleared` |
| adder `rwAdder` | frame — ancillas above the accumulator (`22 ≥ accTop = 18`) | `rwAdder_denote_frame_k` |
| release `unlkAt` | frame — ancillas in the GAP (`22 ≤ p < 25`) | `unlkAt_frame_between` |

⚠★ **This retires a judgement I made in §14.** I wrote off `unlkAt_frame_between` there as "subsumed
on this rail", because the `writeWires` half-space covers all of `[0, ppLow)`. True for a wire the
release must merely not TOUCH — but here the release must not touch a wire the READ has just written,
and the `writeWires` route's `off_word` obligation is about a different family. **The gap route is the
direct one and it is load-bearing after all.** The third region was not redundant; I had only failed
to find its consumer.

⇒ With §8, `WindowInv.anc_clean` is now supplied for **every** `n`. The honest tally becomes
**six state fields preserved + two layout side conditions + one degenerate.**

| D3 | **"eight preserved" over-counts.** `ctrl_off_pp`/`ctrl_off_acc` are pure `Nat` side conditions — no `t` occurs, nothing to preserve. `anc_clean` is `n ≠ m` only. | honest tally in the header: **5 preserved + 1 partial + 2 layout + 1 degenerate** |
| D4 | **"§6a unblocks the fold composition" is FALSE** — see below | corrected in place |
| D5 | §16's "at every parameter" over-reads: `hclean` is in the ADDEND vocabulary, `word_clean` at abstract `pos`; bridging needs `LaPre`'s four layout equations | quantifier corrected |
| D6 | `postReadNoOverflow_is_refutable` was at `gSep=1, pc=1` — **parameters the program never builds. R5 again, in a control written one section after documenting R5.** | restated at shipped `gSep=3, pc=pieceCount 6 3` |

### ★★★ D4 is the real finding: the value and preservation columns are at MUTUALLY EXCLUSIVE envs

`Fold/FunctionalAt.windowE_value_at` demands `henv : env = rwEnvOf bits gSep (gSep+1) q`, and
`("k", j) :: L = L` is impossible for any `j` (length). Therefore:

> **`windowE_value_at` can never be `mulAddFold_accumulates_inv`'s `hstep`, and nothing in
> `Fold/Preservation.lean` can ever be its `hpres`, for the same `Circ.denote env aenv (windowBody …) s`.**

The two halves of the window column are individually correct and **jointly unusable**. §6a
(`rwAdder_applyNat_cons_k`) unblocks the three ADDER legs only — it never touches `henv`. My claim
that it "unblocks the fold composition" was wrong.

### ✅✅✅ D4 IS FIXED — the two columns are now at the same environment

`henv` is weakened from a list EQUALITY to the ACTION agreement

```lean
henv : ∀ f, Circ.applyNat env rwAdder f = Circ.applyNat (rwEnvOf bits gSep (gSep+1) q) rwAdder f
```

in all **five** binders: `lookupAdd_value`, `windowGen_value`, `laWindow_value`
(`LookupAdd/Functional.lean`), `laWindow_value_at` (`LookupAdd/FunctionalAt.lean`),
`windowE_value_at` (`Fold/FunctionalAt.lean`).

★ **Why the weakening is exactly right, and not a guess.** A read-only map of every `henv` occurrence
in the tree found **12 hits and exactly ONE rewrite** — `LookupAdd/Functional.lean:347`,
`rw [denote_seq_rwAdder …, hread, henv]`, whose only `env` position is `Circ.applyNat env rwAdder`.
The other eleven are binders and pass-throughs. **The list pin was incidental strength** — it was never
used for anything but that one action rewrite.

Landed alongside, in `Fold/Preservation.lean`:

* **`fold_env_discharges_henv`** — the fold's own env `("k", j) :: rwEnvOf …` discharges the weakened
  hypothesis, via `rwAdder_applyNat_cons_k`. This is what makes §6a's claim TRUE rather than
  aspirational: `windowE_value_at` is now instantiable at the env `mulAddFold_accumulates_inv` actually
  runs its body at, so the value leg and the preservation legs can be the `hstep` and `hpres` of the
  SAME fold.
* **`old_henv_pin_is_unsatisfiable`** — the old form was genuinely impossible, not merely awkward: a
  cons is never equal to its own tail. Recorded so the pin cannot come back.

⚠ One consumer needed adapting (`lookupAdd_value_is_inhabited`, which keeps the list equality and now
passes `fun f => by rw [henv]`), and one binder was initially MISSED — `LookupAdd/FunctionalAt.lean` is
a *different file* from `Fold/FunctionalAt.lean`, and only the exhaustive map caught it. Grepping two
files by name would have shipped a broken build.

⚠ `Fold/FunctionalAt.lean:136-158` still enumerates "what stands between §2 and the fold" without
mentioning the env mismatch. That list is now stale in the other direction.

**Also found, unfixed:** `WindowInv.iter_ready` reads `IterReadyAt gSep q (pcg / gSep)` while §12
concludes at `pieceCount bits gSep`; `pcg / gSep = pieceCount bits gSep` is asserted nowhere.
`AddendFramed` and §15's four layout equations have no shipped joint witness (both satisfiable —
checked by hand — so a discipline hole, not a falsity).

**★ The transferable lesson.** Two rounds in a row I closed a failure mode *in prose* and re-committed
it *in code* one section later: R5 was documented, then D1 and D6 reproduced it. **A lesson written in
a docstring does not constrain the next edit; only a derivation from the program does.** D1's real fix
is one line (`shipEnv := fullEnvG`) and it should have been the first thing written, not the
correction.

### ♻♻♻ CONSOLIDATION 3 — the region drops out of the transfer

The frame column had grown one theorem per (body × region): six `*_notMem_wires*` in
`Unlookup/Footprint.lean` and three `pp_stages_off*` in `Unlookup/WorkspaceAt.lean`, each a re-run of
the same proof with a different inequality.

**The region is not part of the transfer.** A footprint certificate says `wires ⊆ ppSet`, so ANY proof
that `p ∉ ppSet` gives `p ∉ wires` — which inequality produced it is the caller's business. So:

| was | now |
|---|---|
| `ppBody/relBody_notMem_wires` × {below, above, gap} = **6** | `ppBody_notMem_wires_of`, `relBody_notMem_wires_of` = **2**, taking `¬ ppSet …` directly |
| `pp_stages_off` × {below, above, gap} = **3** full four-way proofs | `pp_stages_off_of` = **1**, plus three two-line applications |

The three region lemmas (`not_ppSet_of_lt` / `_ge` / `_between`) are now the *only* content, and are
passed as arguments. **A fourth region costs a call site rather than a pair of theorems** — which
matters, because the third region was itself discovered late (a union of `k` intervals has `k+1`
complement components, and the interior gap turned out to hold a live register).

All three `pp_stages_off*` names are kept — `pp_stages_off` has 16 consumers — so nothing downstream
moved; the bodies collapsed. Net **−4 theorems**, and the two remaining wrappers are region-agnostic.

### ♻♻ CONSOLIDATION 2 — the shipped layout is now DERIVED, not transcribed

§0 of `Fold/Preservation.lean` evaluates the frozen program's **own** layout expressions
(`RunwayChain/Bodies.rwAddrBaseE`, `rwAncBaseE`, `rwPpLowE`, `rwPpHighE`, `windowStrideE`) at the
shipped parameter environment, and reads the control out of `GE2021Paper.fullEnvG`:

```lean
def shipAddrBase (k : Nat) : Nat := (rwAddrBaseE vb vg vp vq vw (.lit k)).eval shipEnv []
def shipCtrl : Nat := (GExpr.var "ctrl").eval GE2021Paper.fullEnvG []
```

**Why this is the structural fix for R5, not a tidy-up.** R5 was three anti-vacuity controls written
at `w = 4, posStride = 3, segLen = 4, segStride = 12` — a layout the program never builds, and one
that is internally BROKEN (`w = 4` ⇒ `kL = kH = 2` ⇒ the two power-product blocks OVERLAP). Every
control had the right shape and tested the wrong circuit. The fix is not "be careful with numbers"; it
is to stop typing them.

`shipped_layout_numerals` is now **the only place in the file where a layout numeral is asserted** in
code — twelve values in one gated theorem. Every witness, every `ppTop` call site, every
`WireFramed` instance, and every negative control refers to `shipAddrBase`/`shipAncBase`/`shipPpLow`/
`shipPpHigh`/`shipCtrl`/`shipW`/… instead. **A layout change now fails exactly that theorem**, rather
than leaving a scatter of `decide`s quietly passing about a circuit that no longer exists.

Two derived facts came free and are worth having: `shipped_stride_is_the_gap` (the bases really are an
affine family in `k`, not six unrelated numbers) and `shipped_regions_tile` (the tiling from §2c
re-expressed against the program rather than against numerals).

⚠ Remaining numerals in the file are all in PROSE, where they belong — 53 in docstrings describing the
layout, 12 in the single point-of-contact theorem, 0 elsewhere.

### ♻ CONSOLIDATION — nine theorems deleted, one abstraction added

`Contract/Instances/CircIR.denote_preserves_family` (gated in `Workspace/Witness.lean`):

```lean
theorem denote_preserves_family {ι : Sort*} (c : Circ) (env aenv) (s : DState)
    (F : ι → Nat) (dom : ι → Prop) (val : ι → Bool)
    (hframe : ∀ i, dom i → (Circ.denote env aenv c s).1 (F i) = s.1 (F i))
    (h : ∀ i, dom i → s.1 (F i) = val i) :
    ∀ i, dom i → (Circ.denote env aenv c s).1 (F i) = val i :=
  fun i hi => (hframe i hi).trans (h i hi)
```

**Every "gadget preserves field" theorem in this repo has the same two-step shape**, and the transfer
between the two steps carries no information — it is `Eq.trans`. `Fold/Preservation.lean` had NINE
per-factor field theorems (3 gadgets × `addr_pinned`/`anc_clean`/`ctrl_high`), each fifteen lines of
restated quantifiers around that one step. All nine deleted; `unlkAt_preserves_family_example` is kept
as the worked instance so the claim is demonstrated, not asserted.

**The boundary this draws, and it is the useful part:**

| | |
|---|---|
| per-gadget, irreducible | the **FRAME** — which wires it drives, on which observable, and why. All the work is here. |
| generic, free | the **transfer**. Knows nothing about gadget, field, index family, or values. |

⚠ It does **not** apply to a field the gadget genuinely acts on — `word_clean` (destroyed and
re-established) and `high_clean` (restored by an adder that drives its addend) need value theorems, and
no amount of framing produces them. Keeping the two kinds textually distinct is what makes that
visible.

Net: **−177 lines, −9 theorems**, generic in the index type so it covers single wires (`ι = Unit`),
one-parameter families, and the two-parameter per-window families without restatement.

### ✅✅✅ §16 — `no_overflow`: the degeneracy is now a THEOREM, and the field is in the WRONG BUNDLE

`no_overflow_is_implied` proves what the docstring only asserted: **the field follows from
`word_clean` + `high_clean` alone, at every parameter.** Mechanism, entirely structural:

* `segReg gSep m f` **is** `decodeReg (augendIdx (segBase gSep m)) (gSep+1) f`, a `gSep+1`-bit read, so
  `decodeReg_lt_two_pow` bounds it by `2^(gSep+1)` **unconditionally**;
* the addend summand reads exactly `runwayAddendIdx gSep q (m·gSep+i)` (via `runwayAddendIdx_pair`),
  and §15 established those wires ARE the word/high-addend family — forced `false`, so
  `decodeReg_eq_zero` makes the summand `0`.

Sum = (something `< 2^(gSep+1)`) + `0`. **The inequality is never tested.**

★★★ **The design conclusion: the field is in the wrong bundle.** Its intent — the carry-runway
deviation bound — is a real obligation, but not at the ENTRY state, where the addend is provably zero.
It bites at the state the ADDER receives, after the read has written the word. `WindowInv` is an
entry-state invariant and cannot host it: the read CREATES the addend, the adder consumes it, the
release clears it. **It is not a property a window preserves.**

⇒ Re-sited as `PostReadNoOverflow gSep pc f`, where `gRunwayAdd_accumulates` already wants it (as
`hno`). `postReadNoOverflow_is_refutable` exhibits a state that VIOLATES it (`gSep=1, pc=1`, all bits
high: `3 + 1 = 4 = 2^2`), so unlike the entry-state form it is a genuine constraint.

**✅ And it is CONSUMED — the loop is closed.** A re-sited obligation nobody consumes is just a
relocated gap. `hno_of_postReadNoOverflow` + `gRunwayAdd_accumulates_of_postRead` discharge
`gRunwayAdd_accumulates`'s `hno` slot from `PostReadNoOverflow`, so the field §16 proved contentless at
the entry state now does real work at the state where it belongs: **`IterReadyAt` and
`PostReadNoOverflow` in, the accumulation identity out.** One degenerate `WindowInv` field replaced by
one real hypothesis on a real consumer.

Two spellings had to be crossed, both from the trap register: `hno` writes `+ 1 * decodeReg …` and
`1 * x` is NOT defeq to `x` (`Nat.mul` recurses on arg 2) — `Nat.one_mul`; and `hno`'s width is
`pieceLen - 1`, which at `pieceLen := gSep + 1` IS `gSep` definitionally because `1` is a literal.

This is the `MaskVacuityCertificates` / `CleanChainVacuity` pattern: a `#verify_clean`-gated field that
asserts nothing, made visible by DERIVING it rather than by reading it. **A docstring saying "this is
degenerate" is not evidence; the theorem is.**

### ✅✅✅ §15 — `word_clean`, and the THREE-VOCABULARY IDENTIFICATION that unifies it with §14

`word_clean`'s content was never missing — `Fold/WorkspaceAt.windowBody_word_clean_at` already proves
the whole window body leaves every word wire at `0` from an arbitrary entry state. What was missing is
that it says so in the RELEASE's vocabulary while `WindowInv.pos` is in the READ's and the
accumulator's obligations are in a THIRD.

★★★ **All three are the same map:**

```
wAt env aenv posBaseE posStrideE segLenE segStrideE j     -- release (GExpr)
  = posSeg posBase segStride posStride segLen j           -- read    (Nat)     [wAt_eq_posSeg]
  = runwayAddendIdx gSep q j                              -- addend  (layout)  [posSeg_eq_runwayAddendIdx]
```

⇒ **`word_clean` and `high_clean` are not two fields about two registers. They are ONE statement
about `runwayAddendIdx gSep q x`, split at `x = W`:**

| range | field | mechanism |
|---|---|---|
| `x < W` | `word_clean` | DESTROYED by the read, RE-ESTABLISHED by the release |
| `W ≤ x < pcg` | `high_clean` | FRAMED by read and release, RESTORED by the adder |

At the shipped numbers: `{2,4,6,11,13}` and `{15}` — disjoint, and together exhaustive over `x < pcg`
(`shipped_word_and_high_partition`). This is why no region argument can separate them (§14) and why
`word_clean` must be an invariant rather than a frame: **the two halves of one register are governed
by opposite mechanisms.**

New: `windowBody_word_clean_posSeg`, `windowBody_word_clean_addend`, `shipped_word_and_high_partition`.

### ✅✅ §14 — `high_clean` survives a whole window body, and NOT from three legs of the same kind

`windowBody_preserves_high_clean`, obligations bundled as **`AddendFramed`**.

| factor | kind | supplier |
|---|---|---|
| read `qromXE` | FRAME | §13 |
| adder `rwAdder` | ★ **VALUE** — it restores its addend | §10 |
| release `unlkAt` | FRAME | §13 |

★★★ **This is where "field consumes field" stops being a caveat and becomes a proof obligation.** The
adder's leg needs `IterReadyAt` of the state it receives — the state AFTER the read. So the chain
cannot be built from `high_clean` alone: it needs `iter_ready` at the entry state and §11 to carry it
across the read. `WindowInv` has a genuine internal dependency **`high_clean ← iter_ready`**, and the
withdrawal of "independently dischargeable" is now discharged concretely, in a theorem, rather than
asserted in a note.

★ Also worth recording: the addend family and the word family are **the same function at different
index ranges** (`runwayAddendIdx 3 0 x = {2,4,6,11,13,15}`, the first five being exactly the word
positions). No region argument can separate them — only the index bound `x ≥ W`. An off-by-one in `W`
moves a live wire between families silently. `shipped_addend_family` computes it.

### ✅✅ §11–§12 — `iter_ready` survives a whole window, EVERY LEG ∀-STATE

`qromXE_preserves_IterReadyAt` + `rwAdder_preserves_IterReadyAt_denote` +
`windowBody_preserves_IterReadyAt`. **First `WindowInv` field to compose with no state-dependent
hypothesis anywhere in the chain.**

★ **The recorded obstruction was an artefact of which supplier was reached for.** `iter_ready`'s read
leg was on record as necessarily non-∀-state, because `LookupAdd/Functional.iterReady_after_read` is
conditioned on `LaPre`. But `iterReadyAt_iff` is `Iff.rfl`, so `IterReadyAt` is literally `2k` wire
readings — `segBase gSep m + q` and `addendIdx (segBase gSep m) gSep + q`, which at the shipped
layout are `{0,9}` and `{8,17}`. Neither family is a QROM ancilla (`[22,25)`) nor a word position
(`{2,4,6,11,13}`). So the read **frames** them, ∀-state, via `qromXE_denote_frame`.

An audit independently confirmed the sharper version: **the proof of `iterReady_after_read` touches
only `LaPre`'s LAYOUT fields** (`gSep_pos`, `pos_base`, `seg_stride`, `pos_stride`, `seg_len`,
`anc_out_acc`) — never `ctrl_set`/`high_clean`/`anc_clean`/`word_clean`. The non-∀-state-ness was
inferred from the hypothesis **type**, not from the proof.

⇒ **`Invariant.lean`'s independence note is corrected.** `iter_ready` IS independently
dischargeable. The withdrawal of "independently dischargeable" stands, but for a different and real
reason: `rwAdder_preserves_high_clean` needs `IterReadyAt`, so **`high_clean` consumes `iter_ready`**.

> **★★★ A hypothesis's TYPE is not evidence about what its proof uses.** Twice now a field was
> reported blocked because a supplier's signature carried a heavy bundle; both times the proof body
> touched only the light part. Read the proof before believing the signature.

### ✅ §10 — `high_clean` through the adder: the FIRST VALUE field

Every field before this is a frame — the gadget does not touch the wire. `high_clean` is not: the
adder DOES touch its addend register (that is what an adder is), and the obligation is that it puts
back what it found. `rwAdder_frame` is not merely unavailable but **provably inapplicable** — its
hypothesis is *outside* the accumulator and `runwayAddendIdx_lt` places every addend wire *inside*.

**The junction the audit named was already supplied.** `high_clean` is keyed on
`runwayAddendIdx gSep q x = addendIdx (q + segBase gSep (x/gSep)) (x % gSep)`, the transport on
`addendIdx (segBase gSep m) i' + q` — the `q +` on the wrong side, and `Nat.add` recurses on its
second argument so they are not defeq. `LookupAdd/Functional.runwayAddendIdx_pair` (`:124-135`) IS
that re-association, `omega`-proved, and had never been pointed at this field. **Third time this
session a "missing link" was a lemma nobody had connected.**

⚠★ **`rwAdder_preserves_high_clean` consumes `iter_ready`** (`rwAdder_fixes_addend_bit` needs
`IterReadyAt` of the entry state). That is the concrete instance of why *"independently
dischargeable"* was withdrawn — one field's preservation genuinely requires another field.

**Two defeq traps, both recorded in-proof:**
* `gS (gSep+1) = (gSep+1)-1` is DEFEQ to `gSep` but not syntactically equal, so `rw` cannot find the
  pattern while an ascribed `have` unifies it. (`Nat.sub` recurses on arg 2 and `1` is a literal —
  contrast the sibling trap where `m+1-(k+1)` is NOT defeq to `m-k`.)
* `denote_eq_applyNat_of_applyNatDefined` returns a PAIR; `rw` will not see through `(·,·).1`, so the
  projection has to be named with `show`.

### ✅ The READ leg — §4, and the asymmetry that is the real finding

`qromXE_preserves_addr_pinned` / `_ctrl_high` / `_other_anc_clean`.

**The read needs only ONE observable, and it is the more intricate circuit.** The release needed both
because its own workspace (`[25,31)`) sits *between* the registers it must frame. The read's
footprint is its ancillas plus the word, and every register it protects lies outside — so a single
`writeWires` bound covers every case.

> **Which observable a gadget needs is decided by whether the registers it must protect straddle its
> own footprint — not by how complicated the gadget is.**

`qromXE_preserves_addr_pinned` is also the sharpest justification the `writeWires` column has: the
read touches every address wire as a CCX control at every level of its AND-tree, so `Circ.wires`
contains all of them and **no `wires`-keyed frame can state this at any tightness**.

⚠ `anc_clean` is stated for `n ≠ m` ONLY. At the running window the read does not frame its ancillas,
it CLEARS them (`qromXE_anc_cleared`, a value theorem). Splitting them is deliberate: one combined
statement would hide that one window's worth is re-established while the rest are untouched — different
proofs, different failure modes.

⚠ **Honest correction: `unlkAt_frame_between` (G7) is SUBSUMED on this rail.** It covers `[22,25)`;
the `writeWires` route covers all of `[0,25)`. It was built for the running window's ancillas and
they turn out reachable more cheaply. Kept — it is the only route for a caller holding `PPArgsOK` but
not the argument free-variable conditions, and `wires`-level statements transport to rails where
`writeWires` has no frame theorem — but it is **not load-bearing**, and G7's "was uncovered" should
be read as "was uncovered *by the wires route*".






★ `flipStage_writeWires_notMem` is the sharp one: the phase fixup drives NO wire at all, because
`Circ.Z q = .Rz q 0` and `writeWires`'s `.Rz` arm is `[]`. It is *stronger* than the corresponding
`flipStage_denote` identity in the way that matters here — it holds without consulting `"Tbar"`, so
it does not inherit the footprint collapse `Circ.wires`'s `.ite` arm suffers at an unbound table.

**`PPWritesConfined` is now DISCHARGED** (`Unlookup/WriteSet.lean`, 12 gates). The route matters
more than the result:

`Unlookup/Footprint`'s `ppBody_confinedIn_at` bounds these on `Circ.wires`, via `ppSet`, whose first
disjunct IS the address block. That bound is correct and **tight** — `ppBody` genuinely mentions
every address wire, as a CX/CCX control — so no better `wires` theorem exists. The gap was never a
missing lemma; **`Circ.wires` is the wrong observable.** Re-run in `writeWires` the same argument
gives a strictly smaller set:

| observable | `ppBody`'s footprint |
|---|---|
| `Circ.wires` | address block ∪ power-product block |
| `Circ.writeWires` | ★ power-product block **alone** — a half-space, `ppBase ≤ ·` |

Generic machinery added to `Contract/Instances/CircSyntax.lean` (20 gates, registered in
`Workspace/Witness.lean` since that file carries none of its own): `WritesAbove env aenv b c`, its
`notMem` consumer, seven `writeWires_*` leaf `rfl`s, and eleven combinators. The set is a HALF-SPACE
deliberately — every leaf obligation is then `b ≤ ppBase + …`, closed by `Nat.le_add_right`, with no
membership reasoning.

⚠ **`omega` cannot do these goals.** It casts `2 ^ x` to ℤ *through* the exponent, loses `≥ 0`, and
fails on `b ≤ ppBase + 2^i` — with a counterexample listing an unconstrained atom. Do not reach for
it on any `.pow`-shaped wire index; use `Nat.le_add_right`.

Side conditions are `"i"`/`"S"` ∉ `ppBaseE.freeVars` — decidable properties of the ARGUMENT, not of
the state. `writesAbove_needs_hi` is the negative control: at `ppBaseE = .var "i"` read under
`[("i",100)]`, the binder shadows the base to `0` and the gadget drives wire `1`, so the statement is
false. Two more controls pin that the write sets are non-empty (`ppBody_really_writes`,
`unlkAt_really_writes`) — without them the six stage lemmas would be jointly satisfiable by a gadget
that emits nothing, which is exactly what `flipStage` legitimately is.

## 5d. ⚠ A STALE `#guard` IN THE FROZEN PROGRAM — owner-facing, not fixed here

`GE2021Paper.lean:1623-1628` checks "every per-window ADDRESS register is written" with
`let base k := 40 + k * 6` and the comment `window k at 40 + k*2*(wExp+wMul)`. **That is the OLD
`2·w` stride.** The 2026-07-28 repair made the stride `2w + 2^⌊w/2⌋ + 2^⌈w/2⌉ = 12` at `fullEnvG`,
so window 1's address register is `[52,55)`, not `[46,49)`.

Wires 46–48 *are* in `fullWrites` — as window 0's POWER PRODUCTS (`ppLow(0) = 40+6 = 46`,
`ppHigh(0) = 48`). **So the guard passes while testing the wrong wires.** The surrounding comment
(`:1616-1621`, "the windows are at 19 and 25") is stale in the same way — under the repaired stride
they are at 19 and 31.

Suggested fix: `base k := 40 + k * 12`, and update the two comments. NOT applied here — it is a
check in the frozen program layer, and whether the corrected guard still passes should be measured
before it is changed.

1. ~~**The unloaded `gLaRwAt` window-stride overlap.**~~ ✅ **FIXED 2026-07-28, owner-authorised.**
   The stride is now `2·w + 2^⌊w/2⌋ + 2^⌈w/2⌉` (what `gLaRwAtLoaded` already used). Every `#guard`
   in `GE2021Paper.lean` still passes, `RunwayChain/Bodies.lean`'s `rfl` anchor re-verified against
   the new body, and `RunwayChain/Layout.lean` §4 proves the zones are exactly tight
   (`window_zone_is_exact`) and exhibits the old collision (`old_stride_collided`).
   **Historical record of the bug, retained because the reasoning generalises:**
   `ppLow k = addrBase (k+1)` exactly.
   `Fold/Workspace.lean:36-49` rebuts note A-7 by arguing the overlap is deliberate wire reuse —
   *"before window k+1 **loads** its address there"*. That argument holds for the **loaded** chain
   and **fails for the unloaded one**: `GE2021Paper.lean:260-266` records that the `gLaRwAt` family
   does **not** load its addresses — they are PRE-loaded, appear in `Circ.wires` but not
   `Circ.writeWires`. So window `k+1`'s address already sits in the wires window `k` uses as `ppLow`.
   `ge2021Unlookup` step (2) WRITES its power products, so they must live in the window's own zone.
   At `w = 3` the old stride put window 0's products on `[6,12)` — windows 1 and 2's address+ancilla
   blocks exactly. The guards at `GE2021Paper.lean:1335-1341` / `:1346-1354` did NOT break: they
   check the address zone sits above the accumulator and that it tracks `pieceLen`, neither of which
   the stride affects.
2. **`FormalRV.lean` imports two untracked Gidney-2025 files**, and `Gidney2025Direct.lean` (not
   from this work) currently fails its own `#guard`. This keeps `lake build FormalRV` red
   independently of the GE2021 subtree.

3. ⚠ **NEW — the lookup-add's place values require `gSep = pieceLen − 1`, i.e. NO runway padding.**
   Found while proving Step 5; `LookupAdd/Functional.lean`'s header and
   `padding_breaks_the_place_values` carry the detail.

   `gLaRunwayAt` calls the read with `segLen := gSep` and `segStride := 2·pieceLen+1`, so the QROM
   writes the word's bit `m·gSep + i` onto the addend wire whose CONTIGUOUS place value is
   `2^(m·(pieceLen−1) + i)`. Those agree only when `pieceLen − 1 = gSep`.

   * `fullEnvG` ships `gSep = 3, pieceLen = 4` — **satisfied**, so Step 5 is non-vacuous there, and
     the joint witness `lookupAdd_value_is_inhabited` discharges every hypothesis at that point with
     a table entry of `21` (not `0`).
   * `GE2021Paper.lean:130-132` says the paper's own RSA-2048 parameters use
     `piece_len = runway_sep + deviation_padding` (~36 padding bits) — **violated**. At
     `pieceLen = 5, gSep = 3` the two maps already disagree on word bit 3 (wire 8 vs wire 13).

   So either `gLaRunwayAt` should pass `segLen := pieceLen − 1`, or the accumulator's decode base is
   not `pieceLen − 1`. Both edit the frozen program or the runway model. **Owner decision — not
   resolved.** Steps 8–10 fold over exactly this gadget, so it should be settled before Step 8.

---

## 7. Lean traps that cost time this session

- **`0 + k` is not defeq to `k`.** Loop bodies bind `lo.eval env aenv + k`. Fix:
  `show … (("j", 0 + k) :: env) …` then `rw [Nat.zero_add]`.
- **`simp` cannot see through `toEGate` applied to a `Circ` constructor.** Name each atom by
  `have h : eflat (toEGate env aenv (Circ.CCX ..)) = eflat (EGate.base (Gate.CCX ..)) := rfl` first.
- **Put the LIBRARY recursor in the simp set.** `simp only [unaryQROMAt, eflat, List.append_assoc]`
  — omitting `unaryQROMAt` leaves the RHS folded and was the last blocker on the node induction.
- **`omega` treats `a * b` with two variables as an opaque atom.** If one side writes `S * pc` and
  the other `pc * S`, they are *different* atoms — hand it `Nat.mul_comm` explicitly.
- **`simp only [Circ.applyNat, …]` explodes into a page of `List.find?`.** Use a precise `show`.
- **A selective `open Foo (bar)` naming a non-existent constant kills the whole `open` group**,
  producing confusing "unknown identifier" errors for the *other* names.
- **`Circ.wires` has type `VarEnv → ArrEnv → List ℕ`** — write `.wires [] []`, not `.wires`.
- **`EGate` has no `DecidableEq`** — use `noConfusion`, not `decide`.
