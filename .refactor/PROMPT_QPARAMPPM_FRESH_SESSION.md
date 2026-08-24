# NEXT SESSION — close the `.qppm` Examples, and build the PPM semantics properly

Your job in one line: **give the PPM leaves a real interpretation on `Circ.toBaseCom`, fix the pass
that deletes Cliffords, then prove the corpus.** Everything below is a green gate you can rely on, a
defect that is measured and pinned, or a design decision already settled with evidence.

---

## 0. RUN THESE FIRST — five gates, all green, each with firing self-tests

```
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmRoundTrip.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmSpecs.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmClauseTransfer.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckGateDictionaryBridge.lean
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_clifford_and_magic.py
```

```
ALL 14 ARTIFACTS ROUND-TRIP EXACTLY — render (parse t) = t
ALL SPECS AGREE WITH THEIR PROGRAMS — 217 units across 14 files
EVERY .qppm SPEC IS ITS .prog SPEC, VERBATIM — 217 units, 128 with a full triple
THE SYMBOLIC DICTIONARY IS THE VERIFIED ONE across 38 cases
VERDICT: ALL PASS, every branch covered, every negative control fires
```

⚠ **A green gate here is not a proved corpus.** These check text, counts and clause transfer. The
SEMANTIC column is what you are building.

---

## 1. ⚠⚠⚠ THE BLOCKING DEFECT — the ground lowering DELETES every Clifford

`PPMSymN.events` and `eventsIn` both carry `| .frameC _ => []`, and `injectT` turns **every π/4
rotation into a `frameC`**. A CNOT is three π/4 rotations; an H is three more.

**MEASURED on DJ at `n = 3`: 12 Cliffords in, 0 out.** The two shipped counters reported it CLEAN —
`refusals` takes a `List Event`, so a dropped `frameC` produces nothing to count.

* `QParamSpecPPM/Spec.lean` now ships **`frameRefusals`**, the third member of the
  `refusals`/`callRefusals` pair, so `specPPMCostOK` REFUSES rather than pricing a gutted program.
* ⚠ It also breaks the MAGIC path: `injectTRot`'s S-correction is a `frameC`, so **half of every
  T-injection** loses its correction. (`injectTRot` is otherwise CONFIRMED correct — §2c.)
* ⚠ CONTRAST: `prepMagic` is also dropped, but that is **documented and deliberate** (ground
  `PPMStmt` records consumption via `useT`, not supply). `frameC` has no comment, no counter, no
  compensating path. Design decision vs defect.

### ★★★★ `injectT` IS A SECOND, LOSSY ROTATION RAIL

`Descent/LowerRotN.lean`'s `lowerRotN` already compiles **every** depth into ground PPM:

```
exp = 1 (π/2)  →  [.frame axis]                                   a Pauli frame
exp = 2 (π/4)  →  measure (P⊗Z_a) ; measure X_a ; correct [c,c+1] P
exp = 3 (π/8)  →  .useT ; measure ; .measureSel [c] (c+1) Y_a X_a ; correct
exp ≥ 4        →  headBlock ++ cascTail
```

`PPMStmt.measureSel` exists for exactly this — its docstring: *"the π/8 teleport block's two
branches need corrections differing by a π/4 rotation, which no outcome-affine Pauli frame can
express."* `lowerRotN` uses it; `injectT` reaches for the one constructor the lowering drops.

**Validated replacement arm** (validator §6, 32/32, no new constructor):

```
measP (r.axis ++ [anc .z]) -> m[0]
measP [anc .x]             -> m[1]
cond m[0] (frameP r.axis)
cond m[1] (frameP r.axis)
(if r.neg) frameP r.axis
```

★ `PPMSymN` has no parity condition (`.cond` takes one site; nesting gives AND, not XOR) — **but a
Pauli applied twice is the identity, so two independent `cond`s ARE the XOR parity.**

⚠ **ONE UNWRITTEN PRECONDITION**: the ancilla must be `|Y+⟩` — validator §5 pinned it (`|0⟩` 4/28,
`|+⟩` 8/32, `|Y−⟩` 8/32, **`|Y+⟩` 32/32**). `MagicSpecies` has `tState`/`cczState` and **no
`yState`**. Append one AT THE END of the inductive (never mid-inductive), teach
`MagicSpecies.pretty` and `File.lean`'s `prepare` production, and **do NOT count it in `magicT`** —
`|Y⟩` is a stabiliser state, so `CoherentPPM.lean:610` and `:761` must discriminate on the species
instead of matching `.prepMagic _ _`.

---

## 2. ★★★ THE SEMANTICS — settled design, do not re-litigate

### (a) It must be the CHANNEL column, not stabiliser

A distilled `|T⟩` is **not a stabiliser state**, so `StabilizerState` dead-ends at `prepMagic` —
which is the whole point of the layer. `CliffordPPMRules`' `hGadget`/`cnotGadget` are verified over
`StabilizerState` and are therefore **not** the general target.

Already built, do not re-derive:

| need | what exists | where |
|---|---|---|
| measurement | `pauliProj`, `_idem`, `_herm`, **`pauliProj_resolution`** (Σ = 1), `_orthogonal` | `PPM/Semantics/PPMDenote.lean` |
| T-injection | `tKraus_eq_smul_U`, **`tBorn_normSq_sum`**, **`tChannel_eq_unitaryChannel`** | `PPM/Semantics/GadgetChannel.lean` |
| T, both outcomes | `tGadget_denote_outcome_0`/`_1`, **`tGadget_outcome1_correction_bridge`** | `PPM/Semantics/PPMDenote.lean` |
| CCZ | `injectCCZ`, `cczKraus000_eq_smul_U` | `PPM/Semantics/GadgetChannel.lean` |
| Clifford leaves | `hGate_denote` (H, phase `−i`), `gateRots_denote_applyNat` | `PauliRotation/Correctness/` |
| composition | `unitaryChannel`, `unitaryChannel_comp` | `PPM/Semantics/GadgetChannel.lean` |

### (b) ⚠⚠ NO SECOND RAIL — extend `Circ.toBaseCom`; `BaseCom` needs NO extension

I built a parallel `PPMSymN → BaseCom` lowering (`toBaseComP`) by mirroring `Circ.toBaseCom` arm for
arm. **It is deleted** — rationale in commit `c33d42e5`; ⚠ the removal itself was swept into another
lane's `4962cb80`, so don't be confused finding it there. Two things were wrong and they are the
same thing: it breaks *one canonical path*, and **a mirror agrees with its original by
construction**, so its agreement theorem carried almost no physics — its own audit had to record
that it interpreted NO PPM-specific leaf at all.

★ **`Com` has exactly four constructors — `cskip`, `useq`, `embedU`, `meas` — and every PPM leaf
fits:**

| leaf | as `BaseCom`, no new constructor |
|---|---|
| `frameP P` | `embedU` of the Pauli product. ⚠ Semantically the frame IS applied; deferring it is an implementation choice that does not change the channel. |
| `frameC r` | `embedU` of the S-type Clifford (CNOT ladder ∘ `Rz` ∘ CNOT ladder for a product axis) |
| `measP P dst` | conjugate by a Clifford `V` with `V P V† = Z_q`, then `Com.meas q (embedU (X dst)) cskip`, then conjugate back — the record-wire trick `Circ.toBaseCom`'s own `measure` arm already uses |
| `prepMagic .tState a` | `embedU (H a ⨾ T a)` under a STATED `\|0⟩` precondition on `a` |

`Com.meas` taking two branches is what makes measurement honest — **both outcomes, never one lucky
branch.**

⇒ **Extend `Circ.toBaseCom`'s domain.** Those interpretations are the PHYSICS, so an agreement
theorem stated against them has content.

### (c) The branch/correction tables — derived and independently validated

From `.recycle_design/validate_ppm_clifford_and_magic.py` (state vectors + exact projectors, sharing
no code with the stabiliser machinery), each with a firing negative control:

```
H-teleport   X_dX_a = −1 → X on b        Z_dZ_a = −1 → Z on b          (40 cases)
CNOT         X on t = (Z_cZ_a) ⊕ (Z_a)   Z on c = (X_aX_t)             (8/8 branches)
T-injection  Z_dZ_anc = −1 → S           X_anc = −1 → Z    Born = 1    (all 4 branches)
```

★ The T table **confirms `injectTRot` on the nose** (`.cond m[0] (.frameC exp=2)` = S,
`.cond m[1] (.frameP r.axis)` = Z). The emitter's T-injection is correct; the LOWERING breaks it.
★ The H table also matches `QParamSpecPPM/CliffordBranches.lean`, derived independently in Lean.

⚠ **`CliffordPPMRules.outputB` IS A TRAP** — it reads a generator that still acts on `d` and `a`, so
it returns the **same value on all four branches**: right on one, wrong on three.
`hRule_truth_table` is fine (it is about the `+/+` branch), but anyone EXTENDING it gets silently
wrong answers. Use `CliffordBranches.effectiveB`, which searches the generated GROUP for an element
that is identity on `d`,`a`.

---

## 3. WHAT IS PROVED AND SAFE TO BUILD ON

| theorem | file | content |
|---|---|---|
| `toPPMSymN_denote` | `QParamPPM/Denote.lean` | `toPPMSymN` preserves the bit-VALUE column exactly, incl. measurement + feed-forward. ⚠ Both rails erase `H`/`Rz` — agreement is not faithfulness; `basisDefinedN` names the faithful fragment |
| `bridge_I`/`_X`/`_CX` | `QParamPPM/DictBridge.lean` | the symbolic dictionary IS the verified ground one. ⚠ `CX` needs `c ≠ t` — that is `opsOK`, and `bridge_CX_needs_distinct` exhibits the self-loop failure |
| `dj_artifact_is_the_compilation` | `QParamSpecPPM/DJTransport.lean` | `10_DJ.qppm`'s program IS `(toPPMSymN djProgC).compileGates.synthesise.injectT` |
| `dj_program_has_no_approximation_source` | same | DJ's error budget is ZERO, syntactically, with anti-vacuity |
| `synthEps_lt_one`, `nat_bound_unsound_or_trivial` | `QParamSpecPPM/SynthError.lean` | ⚠ the artifact's `within` bound denotes **0** — `GExpr` is ℕ-valued and `synthEps[·]` unbound. A ℕ bound is UNSOUND (0) or TRIVIAL (≥1); nothing between |
| H correction table + `outputB` trap | `QParamSpecPPM/CliffordBranches.lean` | 16 entries, all `[propext]` |

⚠ **`parse ∘ render` is NOT the identity on terms**: the reader collapses `PPMSymN.meas` into
`.measP` (both print the same line) and re-associates `.app`. So **`PPMSymN.meas` is unreachable on
the `.qppm` rail** — two constructors for one concept. Deleting it is a mid-inductive edit; read the
stale-olean memory first.

---

## 4. THE ORDER OF WORK

1. **Fix `injectT`'s π/4 arm** to §1's validated block; add the `|Y+⟩` species (end of inductive,
   NOT counted as `magicT`) and its allocation.
2. **Regenerate the corpus.** ⚠ **Every `resource` line moves** — a Clifford stops being free. That
   is the point: the current numbers price a program with its Cliffords deleted. Re-run the four
   Lean gates; `refusalsAt` should fall to 0.
3. **Extend `Circ.toBaseCom` to the PPM leaves** per §2(b). Validate each leaf against §2(c)'s
   tables and the channel-column theorems — **do not define it to agree and then prove it agrees.**
4. **Then prove the corpus.** Start with DJ (magic-free: `dj_program_prepares_no_magic`), then
   Grover, then GE2021/Gidney.
   ⚠ **THE CEILING IS 128, NOT 217**: only 128 units have BOTH an `assumes` and an `ensures`, and
   `specTriple` reads a missing `ensures` as **False**. The other 89 have no triple to prove —
   `30_MeasAdder` (13), `40_Lookup` (3) and the whole `ex_` lineage (21) state **zero** of each.
   That is a `.prog`-lane job, not a PPM one.
5. **Quantum control** still blocks `50_Shor`/`ex_Shor` — one site each,
   `ctrl a (embed off (call …))`.

---

## 5. ⚠ TRAPS — all paid for; do not re-pay

* **`lake env lean --run` READS STALE OLEANS.** `lake build` the changed modules first.
* **`lake build … | tail` reports TAIL's exit code.** A FAILED build announces "exit 0".
* **`python3 - <<'PY'` EATS `\n`** — bit me twice, once TRUNCATING a file's tail. Use Write/Edit for
  source. Windows consoles also need `PYTHONIOENCODING=utf-8` for `✅`/`§`.
* **`mutual` ⇒ well-founded recursion ⇒ every `decide` gets stuck** (`WellFounded.fix` does not
  reduce in the kernel). Write normalisers as ONE structural recursion.
* **`partial def` is opaque to `rfl`/`decide`** — `eventsIn`, `callRefusals`, `frameRefusals` can
  only be `#guard`-evaluated. The lowering the spec layer actually calls cannot be reasoned about
  definitionally.
* **A self-test can test a FICTION.** `CheckQppmSpecs` asserted its bound reader against a unicode
  spelling nothing emits — passed while seeing no bound in the whole corpus. Lift fixtures from REAL
  artifact lines.
* **A tally is not a text.** The emitter's gadget-COUNT gate was blind to a reader that dropped every
  statement after a call.
* **Test EVERY branch.** My first T-injection probe fixed the ancilla readout to `+1`, tested half
  the branches, and printed a pass — caught only by its own `Born … (want 1)` line reading `0.5`.
  **Always print the normalisation and say what it should be.**
* **OTHER SESSIONS EDIT THIS TREE.** Commits landed interleaved with mine all session, every corpus
  `.prog` changed under me, `FormalRV.lean` held 49 lines of someone else's uncommitted work, and one
  lane's `git commit -a` swept up my staged deletion. `git log -3` before blaming yourself; commit to
  defend.
* ⚠ **The whole PPM layer is OUTSIDE the build graph** — `FormalRV.lean` imports neither `QParamPPM`
  nor `QParamSpecPPM`, and CI never runs `lake build`. Wire it in (2 lines) once
  `Shor/ProgramAdapters/Semantics/Core/CircGround.lean` is fixed — it fails pre-existing on missing
  `ifLt` alternatives + six `sorryAx`.

---

## 6. THE STANDARD

The owner's words, and they are the bar for this lane:

> **Don't cheat — the proof must be non-vacuous, built on a correct quantum circuit model, and it
> must model measurement / frame update correctly.**

I failed that once this session: I proved a channel-agreement theorem against a mirrored lowering and
headlined it "DJ AT PPM, PROVED". It was neither vacuous nor wrong, but it modelled no PPM leaf and
did not reach the artifact.

**Audit your own model before you headline it**: list the leaves it refuses, and if the interesting
ones are on that list, you have not proved what you think.
