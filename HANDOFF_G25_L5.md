# HANDOFF — Gidney2025 end-to-end semantic correctness (L6 closed, L5 in progress)

⚠ **THIS DOCUMENT IS A CLAIM SET, NOT A FACT SET.** Every status line below was machine-checked on
2026-08-01, but a handoff is exactly the kind of document this repo has been burned by before.
**Verify §0 before planning anything.** If a claim here disagrees with the source, the source wins
and this file is wrong.

---

## §0. VERIFY THIS FIRST (5 minutes, no build)

```bash
# 1. L6 closure — every G25 density gadget must have a `_discharged` twin
grep -rn "_discharged" --include=*.lean FormalRV/Shor/ProgramAdapters/Gidney2025/Direct/

# 2. The L5 engine exists and is imported
ls -l FormalRV/Shor/ProgramAdapters/CircMzFragment.lean
grep -n "CircMzFragment" FormalRV/Shor/ProgramAdapters.lean

# 3. ⚠ THE ROOT BUILD IS RED, and was BEFORE this work. Confirm it is still the same module:
LEAN_NUM_THREADS=2 lake build FormalRV.Shor.ProgramAdapters.GE2021.Modexp.Cost
#    expect: errors at Cost.lean:81,89,178,179,188,189 (`costN?`, `modexpFold_is_library`).
#    It imports NOTHING this work touched. Do not let it mask a real regression.

# 4. The pieces claimed below actually build
LEAN_NUM_THREADS=2 lake build FormalRV.Shor.ProgramAdapters.CircMzFragment
```

⚠ **BUILD-TARGET TRAP (cost me a cycle):** a green *sibling* module proves nothing.
`lake build …Unlookup.ReleaseJoin` was green while `…Unlookup.DensityValue` was broken, because
ReleaseJoin does not import DensityValue. **`grep import` for what actually reaches the module you
edited.**

---

## §1. THE GOAL

**Fully close the end-to-end semantic correctness proof of Gidney 2025 (arXiv 2505.15917), through
the frozen parametric Shor's-algorithm spec for that paper.**

Not a model of it. Not a transcription with a caveat. The actual frozen AST program.

---

## §2. PRINCIPLES — these are the point, not the deliverable

### 2.1 Separation of abstraction boundary / proof obligation
Each layer states its own obligation and discharges it against the layer below. A layer's theorem
must not reach past its neighbour. When a bridge is missing, **build the bridge**, do not smuggle the
lower layer's details upward.

### 2.2 NO CHEATING — the proof must go through the actual fixed AST program
* Anchor every object to `envD` by `rfl` (`mxDescendingBodyR_is_library` is the model). A theorem
  about a hand-transcribed `def` that merely *looks like* the shipped body is about a transcription.
* No `native_decide`. No `decide` in real theorems (`#guard` / `rfl` are fine).
  ⚠ Pre-existing violations exist and are NOT yours to inherit: `Layout.lean` has 109 `by decide`,
  `Spec.lean` 32, `Cost.lean` 21, and `cfg3_valid := by decide` (`Layout.lean:1220`) is the sole
  input to `Certified.lean:582`. Do not add more.
* Prefer `#verify_clean` over `#guard`.

### 2.3 REUSE / LEARN FROM EXISTING CODE FIRST — this was the highest-yield rule of the session
Every single time I searched before deriving, the answer was already in the tree and collapsed a
"blocker" into a few lines:

| I was about to derive | What already existed | Result |
|---|---|---|
| an `Rz` density bridge | `f_to_vec_Rz_uc_eval` (`Core/PadAction/PadActionGateEntry/PhaseGateEntries.lean:121`) | `rzFree` was a FALSE requirement |
| a controlled-phase bridge | `SQIRPort.controlled_Rz_acts_on_basis_correct` (`QPE/ControlledGates.lean:154`) | ~10 lines |
| the X-basis cell | `mxCell_channel_pureOf` (`CircMeasuredRailBridge.lean:427`) | limbs 5 and 6 unlocked |
| an 80-line projector proof for `mx_rz` | the four pieces below | ~25 lines, first attempt |

**Before writing anything: grep the repo, and say which patterns you tried.** Declare absence only
after a cross-cutting grep (`def X`, `def Ns.X`, `def (Ns\.)?X\b`, plus the mathematical concept, not
just the identifier). Local greps produced multiple false "does not exist" claims in this project.

### 2.4 Bounded hypotheses / attributable controls
* `∀ k, base + stride*k < dim` is UNSATISFIABLE for stride>0 and makes the theorem vacuous while
  passing `#verify_clean`. Always bound by `k < n`.
* ⚠ NEW SHAPE FOUND THIS SESSION: the same vacuity via an unbounded **additive offset**.
  `ppBody`'s `hclean : ∀ S, f (ppBase + S) = false` asserted every wire above `ppBase` was zero. At
  `cfg3` (`pp = ⟨47,64,1⟩`, `help = ⟨111,18,1⟩`, and `47 + 2^6 = 111` exactly) that swallowed the
  HELPER register, which the same step gadget writes. **Heuristic: bounded conclusion + unbounded
  hypothesis ⇒ suspect this.** Fixed; controls at `Unlookup/DensityValue.lean` §4b.
* After any `_discharged` theorem, GREP THE SHIPPED CALL SITES and check the hypotheses hold there.
* Every non-vacuity control must restate the theorem's OWN hypotheses verbatim at the SHIPPED
  parameters, plus a negative control that fails for the right reason, in the SAME increment.

### 2.5 ⚠ Closure ≠ leaf count — ASK WHO CALLS IT
When I closed L6 I grepped for consumers: **all 8 `_discharged` theorems had ZERO.** The `Direct/`
import graph is flat — `Loop2`, `Release`, `DensityValue`, `DensityGadgets` are siblings with no
composition module. Report `(theorems proved, distinct consumers)`, never just the first number.

### 2.6 Measure, don't infer — and re-measure after a change
I added the controlled-phase arm expecting it to unlock `lookupPP`; re-measuring showed it changed
nothing for the five open objects. Without that re-measure I would have mis-attributed the remaining
gap. `#eval` the predicate on the actual inlined gadget.

### 2.7 Build discipline (hard)
* Use the Lean LSP (`lean_diagnostic_messages` / `lean_goal` / `lean_multi_attempt`) for local edits.
  Build only to cross a module boundary or confirm a milestone.
* **NEVER overlap two builds.** A concurrent build leaked 44GB and crashed this machine.
  `LEAN_NUM_THREADS=2`. Subagents must be READ-ONLY and explicitly forbidden from building.
* Do not commit unless asked.

---

## §3. MACHINE-CHECKED STATE

### L6 — CLOSED
Every G25 density-column gadget has a `_discharged` twin. Last one closed this session:
`gidneyForward_channel_computes_carries_discharged` (`Direct/DensityGadgets.lean` §9). Its entire
`Gate.WellTyped` premise collapses to `2 ≤ n` (already present) plus one band inequality
`3 * n ≤ dim`. Negative controls: `fwd_gateSafe_refuses_one_bit` (at `n=1` the last CX aliases to
`CX 2 2` under truncated subtraction — no wire bound can see it), `fwd_gateSafe_refuses_short_register`
(the bound is tight).

⚠ CORRECTION LANDED: §9's old note claimed the expansion is NOT `seq (forRange …) (last …)`.
It is exactly that. `fwdInlined_shape` pins it by `rfl` — **exhibit before proving.**

### L5 — engine built; ALL MATHEMATICS DONE; two mechanical steps remain

New module **`FormalRV/Shor/ProgramAdapters/CircMzFragment.lean`** (builds clean, every
`#verify_clean` accepted, axioms ⊆ `{propext, Quot.sound, Classical.choice}`).

**The core theorem:**
```lean
dFrag_channel_pureOf (dim) (hd : 0 < dim) :
  ∀ c, dFrag c = true → ∀ aenv env off, dSafe dim off c env aenv →
    ∃ C, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f, c_eval C (pureOf dim f)
          = pureOf dim (EGate.applyNat (shiftEGate off (toEGate env aenv c)) f)
```

**Why this is not the statement that was refuted.** `mzChan_ne_egate_toCom_mz` refutes *term*
equality between the rails. The two rails' **actions on the `pureOf` column** agree anyway. So
evaluate, don't compare terms ⇒ **no `c_equiv`, no `EGate.toCom`, and `rzFree` never needed to
exist.** Do not rebuild the `c_equiv` route.

**`dFrag` covers:** `skip, X, CX, CCX, Rz, ctrl _ (.Rz _ _), seq (+ mz cell, + mx cell), ite,
forRange, embed`.

**Coverage of the shipped, fully-inlined gadgets** (`#eval dFrag`):
```
true : cxCascade accYSwapG gidneyAdderMeasured unlookupPP gidneyModAddSub conditionalAddPNC
       addConstMeasured mzDescending mxDescending gidneyModAddBack gidneyCompare
       gLoop2Step gUnloop2Step
false: lookupPP ventPhaseup   ⇒ gLoop3Step gLoop4Step gUnloop3Step
```

**Supporting theorems all built:**
| name | content |
|---|---|
| `c_eval_embedU_pureOf_phase` | phase-tolerant conjugation (`z * star z = 1`) |
| `rz_channel_pureOf` | `Rz`'s channel is the identity on basis states |
| `cphase_channel_pureOf` | ditto for controlled phase |
| `dPhase` / `dPhase_channel_id` | a whole phase sub-circuit fixes every `pureOf` |
| `dPhase_fixes_smul_pureOf` | …and every scalar multiple of one |
| `meas_body_swap` | a conditional's prefix drops if it fixes the ON-branch state |
| `mxOnBranch` | that state is `((1:ℂ)/2) • pureOf (update f j true)` |
| **`mxRzCell_channel_pureOf`** | **the `mx_rz` cell clears its wire** ← was the blocker |
| `toBaseCom_forRange_foldl_mem` | ⚠ the BOUNDED loop-lowering rung (see §2.4) |
| `shiftGate_comp`, `shiftEGate_comp`, `shiftEGate_foldl`, `egate_applyNat_foldl` | plumbing |

### Also fixed this session
`ppBody`'s `hclean` bounded from `∀ S` to `S < 2^k` across `Unlookup/{Value,DensityValue,ReleaseJoin}.lean`
(root cause: one clause of `ppInvAt`, `Value.lean:355`). Controls at `DensityValue.lean` §4b:
`cfg3_bounded_hclean_admits_dirty_helper`, `cfg3_unbounded_hclean_refutes_dirty_helper` (axioms `[]`),
`cfg3_block_abuts_helper`.

---

## §4. WHAT REMAINS — no unproved mathematics

### STEP 1 — the `dEGate` carrier swap (mechanical, one sitting)
`toEGate` cannot express the `mx_rz` cell: `CircEGateBridge.mzPeep?` fires only when the `cif` body
is literally `X q`, but the frozen cell's body is `seq (ctrl-phase) (X q)`. So `toEGate` returns the
identity while the channel clears the wire.

Fix: define `dEGate` mirroring `toEGate` arm-for-arm, except its `.seq` arm tests a unified
recogniser (`isMz` / `isMx` / a new `isMxRz`) and yields `EGate.mz q`. Change
`dFrag_channel_pureOf`'s RHS to `dEGate`. **Every induction case transfers verbatim** — the arms are
identical apart from that one test. Add `isMxRz` to `dFrag`/`dSafe` and plug in
`mxRzCell_channel_pureOf` (already proved).

Optionally prove `dEGate = toEGate` on the `toEGate`-compatible sub-fragment so existing consumers
are untouched.

⚠ Also add `forRangeDown`/`forRangeH` while you are there — **they are NOT blockers**: `toBaseCom`
and `toEGate` fold all three loop forms identically (`GateLangLower.lean:126-147` vs
`CircEGateBridge.lean:233-241`). `slFwd` excludes `forRangeDown` only because `toGate?` uses
`foldr`/`reverse`, which this route does not use.

### STEP 2 — `dSafe` at the shipped layouts (the bulk of the remaining volume)
For `gLoop3Step`, `gLoop4Step`, `gUnloop3Step`: discharge `dSafe` for the fully-inlined body at the
shipped arguments, from `Spec.LoopThreeStepCfg.Valid`. Model to copy:
`Release.lean` §10 `gLoop3Step_limb5_release`, with its `_band_inhabited` / `_band_refuses` controls.
Reusable rungs already built: `dSafe_mz`, `dSafe_mx`.

`gLoop3Step`'s 8 source limbs (`Gidney2025Direct.lean:887-911`): 1,2,7,8 cascades; 3 `lookupPP`;
4 `embed helpBase (gidneyModAddSub)`; 5 `mxDescending` (**already done** — `gLoop3Step_limb5_release`);
6 `embed helpBase (gidneyModAddBack)`.

### STEP 3 — compose upward (L4 → top)
Carry the invariant on the REGISTER, not the value — `loop2StepTwoPhase` is NOT injective on values;
`loop2StepRegister_mod` says the value is the register's low word. Fuel-6 inlining is free via
`expand_hasCall_false_of_rank_on`. ⚠ Not measured this session; treat as unaudited.

---

## §5. STANDING CAVEATS AND OPEN DEFECTS (not mine to decide)

1. **The whole density column is `pureOf → pureOf`** — it pins the channel's computational-basis
   diagonal. Enough for the measurement/reset bookkeeping; it does **not** carry coherence. Every
   diagonal-only theorem in `CircMzFragment` says so in its docstring. Do not quote them for
   interference. Closing the coherence half is a separate, larger question.
2. **Proved resource gap, caveated rather than fixed.** `loop3_strictly_exceeds_paper_row`
   (`Direct/Cost.lean:492`) proves the shipped circuit strictly exceeds the paper's row;
   `loop3Toff_rsa` pins `3522` vs `3452` (+70 = 2×35 steps); `Certified.lean:565` makes
   `toffResidual` a FIELD of `LoopThreeCertified`. Under the paper-faithful rule that is a defect
   admitted into a certificate. **Owner's call.**
3. **`decide` footprint** — see §2.2.
4. **Root build red** — see §0.

---

## §6. CORRECTIONS TO EARLIER BRIEFS — do not re-derive these

| Earlier claim | Verdict |
|---|---|
| `rzFree` is MANDATORY for the density/EGate agreement | **REFUTED.** `Rz` is diagonal; the phase cancels under conjugation. |
| The agreement must be stated up to `BaseCom.c_equiv` | **UNNECESSARY.** Evaluate on `pureOf`; the term inequality is irrelevant. |
| `mzOnlyZ`, `rzFree` exist | **They do not.** The real predicates are `mzOnly`, `Circ.basisDefined`, `Circ.ctrlFree`, packaged as `mzFragment`. |
| `mzFragment` suffices on the density rail | **No** — but for a different reason than recorded: it accepts `mzPeepOf q c` with `c ≠ q`, which is sound on the DENOTE rail (where `cif` reads slot `c`) and unsound on the density rail (where `Circ.cif` branches on the QUANTUM wire). |
| `gidneyForward`'s expansion is not `seq (forRange …) (last …)` | **It is.** |
| Limbs 4 and 6 are symmetric "embedded measured adders" | **They are not.** Limb 4 is H-free; limb 6 is H-bearing (one trailing `mxCell`). |
| Limb 3 is only blocked on relaxing `hclean` | **No** — `hclean` was real and is fixed, but `lookupPP` also carries the `mx_rz` cell. |
| `ctrl` blocks `lookupPP`/`ventPhaseup` | **No.** The arm is in and coverage did not change. Do not re-try it. |
| Mirror `gUnloop2Step`'s closure for the open step gadgets | ⚠ `Loop2.lean` imports ONLY `Inline.lean`, so its engine is on the **denote/value** rail. The three open gadgets are H-bearing, so that rail is unavailable to them. Porting, not re-instantiating. |

---

## §7. SUGGESTED FIRST MOVE

Do §0. Then STEP 1 — it is mechanical and unlocks `lookupPP`/`ventPhaseup` and hence all three step
gadgets structurally. Then re-run the coverage `#eval` and **report `(covered, consumers)`**, not a
single number. STEP 2 is the real remaining volume; budget it separately.
