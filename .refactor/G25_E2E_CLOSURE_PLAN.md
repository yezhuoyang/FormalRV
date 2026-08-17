# Closing end-to-end semantic correctness of the PARAMETRIC Gidney-2025 Shor program

**Goal.** One theorem: *for every `G25Instance` satisfying the spec, the frozen parametric program
`gApproxModexp`/`gShor` implements Shor–Ekerå–Håstad, and factors `N`.* Spec-driven, ∀-width,
through the parametric program's own gadgets, with number-theoretic assumptions permitted.

Written 2026-08-11 from a 12-agent survey of the whole repo. Every claim below carries a citation
that was read. **This document is a plan, not a result.**

---

## 0. THE FINDING THAT SHAPES EVERYTHING

The repo contains **three disjoint Gidney-2025 lines**:

| line | size | status |
|---|---|---|
| **FROZEN** `Gidney2025Direct` + `ProgramAdapters/Gidney2025/` | 81 files, 36 691 ln | paper-faithful; only `gLoop2` has a circuit→model arrow |
| **RealModexp** `Audit/Gidney2025/Modexp/` | 74 files, 46 372 ln | a *verified* modexp — different layout, different rail |
| **Clean / REBUILD-SHOR** `Audit/Gidney2025/Capstone/Clean*` | 24 files, 11 781 ln | `ourEH_end_to_end_clean_final` — τ-success mass **+ RSA factoring**, `#verify_clean` |

Lines 2 and 3 name the frozen program in **0** files. The frozen tree names `RealModexp` once, in a
docstring. **An end-to-end Shor theorem already exists — about a different circuit.**

### ⚠ And the rows cannot be welded. All four loops assessed `must-build-new`.

| obstacle | evidence |
|---|---|
| **Different circuit** | frozen `lookupPP` is a power-product/ANF read (`GidneyPrograms.lean:399`); library uses `unaryQROMAt`. Different adders (carry-discarding vs not). Frozen loop3 has **no inverse pass** — uncompute is deferred to `gUnloop3` (py:205); the library row clears in place. |
| **Different layout** | library `decodeReg (fun i => base + i)` is **stride-1 contiguous**; frozen is **stride-3**, value at `base+3k+1`. `Loop4ContigLayout` demands `flagPos < accBase` (`Contig.lean:455`) while the frozen flag is *inside* the accumulator frame at `accBase+3(f+1)+2`. **Unsatisfiable, not merely different.** |
| **Weld route barred** | `toEGate` maps `.cif => .base .I` (`CircEGateBridge.lean:222`), and `denote_eq_toEGate` (`:443`) needs `basisDefined`, false on `.H`. So `eflat` — the mechanism behind every existing weld — cannot carry these gadgets. |

⇒ **Reuse is available at the ARCHITECTURE and LEAF level, not the row level.** That is the honest
reading of "reuse the proof": take the invariant *design* and the *cell* theorems; rebuild the row
theorems on the frozen layout.

---

## 1. THE BINDING CONSTRAINT IS THE RAIL

No existing semantics simultaneously (a) sees `H`, (b) reads the frozen `cif`'s **absolute classical
slot**, and (c) carries values.

| rail | sees `H`? | `cif` reads | verdict |
|---|---|---|---|
| `Circ.denote` | ✗ (`GateLang.lean:936`) | classical slot, **absolute** (`:940`) | value-only; forbidden for the nine H-acquiring gadgets (`Inline.lean:2719`) |
| `Circ.applyNat` | ✗ | `cif` → identity (`:246`) | unusable |
| `EGate.applyNat` | n/a — Boolean, `mz` = unconditional reset | — | the library's rail; frozen gadgets don't reach it |
| `dSem` | ✗ `Rz`→id (`CircMzFragment.lean:1382`) | a **qubit wire, offset-shifted** (`:1388`) — wrong convention | phase-blind; every vent vanishes |
| `c_eval` / `toBaseCom` | ✓ full quantum | `Com.meas (off + c)` — a **wire** | the only faithful rail; slot convention still splits |

★ **The one honest simplification:** on *basis* inputs the H-acquiring gadgets' surviving register
values agree with `denote`, because the X-vs-Z release difference moves the *outcome and phase*, not
the retained value. So a `denote` value theorem is TRUE of the frozen syntax's bit-value semantics —
it is simply **not** a statement about superposition behaviour. The plan therefore runs **two
columns** and never conflates them.

---

## 2. MILESTONES

Dependencies: M1 ∥ M2 → M3 → M4 → M6; M5 ∥ everything.
Every milestone must clear the **acceptance gates** in §3.

---

### M0 — Rail construction: `denoteFF` (the enabling milestone) — **RISK: HIGH**

*Problem.* The value column needs a rail that reads the frozen absolute classical slot AND is
admissible for H-acquiring gadgets.

*Deliverable.* Extend the existing feed-forward work (`CircBaseComFF`: `HTripleFF`, `RecPred`,
record-indexed assertions, and the named-κ phase postcondition landed this session) into a
**value-carrying feed-forward rail**: a semantics on `(qubits, classical slots)` that treats `H` as
a *marked* operation rather than the identity, so that a value theorem states explicitly on which
wires it is claiming a determinate value.

*Exit criteria.*
- `denoteFF` defined, with `denoteFF_agrees_with_denote_on_H_free` (so nothing already proved is lost).
- A **refuting control**: a circuit where `denote` and `denoteFF` disagree (an `H ⨾ mz` before a `cif`).
- `mxDescending` and `lookupPP`'s release characterised on it.

*Fallback if M0 stalls:* run M2 on `denote` and **label the column "bit-value, H-erased"** — which is
what `EndToEndSemantics` already does honestly. This keeps M2–M3 unblocked; it does not close M4.

---

### M1 — Spec completion — **RISK: LOW**

*Deliverable.* Every remaining prover-supplied side condition becomes a `G25Instance` field with a
refuting control and a `*_from_spec` bridge. Currently five are theorems (`hmmcl`, `hpell`, `hp`,
`hord`, `hcovDlog`); the survey flags the two `hfuel` bounds, `hcop`, and the loop1 table contract.

*Also in scope (defects the spec must now exclude, all found this session):*
- `hTileExp : W1 * w1 = m` — already landed; `rsaD` violates it (over-reads 4 dlog wires).
- `LoopFourStepCfg.Valid` is **violated at shipped rsaD parameters** (`Spec.lean:3432`).
- **Two moduli where the design intends one** — `lookup4Val` reduces mod `M`, the circuit accumulates
  mod `trunc` (`Loop4/Modulus.lean:92`).
- `isAnfRow` is instantiated only at toy widths `w=1` (`CascadeCircuitValue.lean`) — the table
  contract is not discharged at the frozen widths.

*Exit criteria.* Zero bare register/window/capacity hypotheses at any use site; each new field has a
control that FAILS at a perturbed parameter.

---

### M2 — Per-loop value theorems on the frozen gadgets — **RISK: HIGH, the bulk of the work**

Four sub-milestones, independent, each following the **same reusable architecture**.

**Reuse (understood and refactored, not copied):**
- *Invariant design* — `ContigWindowInv`'s 8-conjunct shape (`RealModexpLoop1ContigFold.lean:101`):
  clean ancillas ∧ decoded accumulator ∧ value bound ∧ exponent pinned ∀ windows. **Re-instantiate
  this shape at the frozen stride-3 bands.** This is the single most valuable transferable asset.
- *Fold engine* — `accumulating_fold_bridge` (`Fold/RealModexpFold.lean:94`) is generic in the step;
  its `EGate.applyNat (seqAll …)` hard-wiring must be re-expressed for `Circ.forRange`. `LoopLiftKit`
  already has the `Circ`-side equivalents (`foldl_transfer`, generalised this session).
- *Band decoder* — `LoopLiftKit.bandVal` + `bandVal_truncates` + `gidney_target_val_*`. **Already the
  frozen stride-3 decoder.** No new decoder may be written (see G7).
- *Leaf cells* — `Arithmetic/RippleCarryAdder/`, `MeasuredAdder/`, `ModularAdder/`,
  `GE2021/Unlookup/Value.ppBody_value` (∀-width `powerProduct`). Several already welded at the frozen
  call sites via `Inline.lean`'s `*_call_action`.
- *Model side* — `pyLoop{1,3,4}_correct`, `res_value`, `CFS.windowed_sum_eq`. Done; reuse as-is.

| sub | gadget | target | specific blocker to clear first |
|---|---|---|---|
| **M2a** | `gLoop2` | already proved — **discharge it** into `EndToEndSemantics` via `bandVal_of_loop2_postcondition` | none; this is the pilot that validates the whole M2 shape |
| **M2b** | `gLoop1` | `bandVal D dlogBase ⟶ pyLoop1` | pp-band cleanliness is an **open composition obligation** (assumed by every `lookupPP` theorem, re-established by none); `isAnfRow` not discharged at frozen widths |
| **M2c** | `gLoop3` | `bandVal (ell+1) resBase ⟶ pyLoop3` | no inverse pass in the round; `Circ.expand` **capture hazard** — the table offset mentions `"i"` and `cxCascade` binds `"i"` |
| **M2d** | `gLoop4` | `bandVal (f+1) accBase ⟶ pyLoop4` | `gidneyCompare` releases its flag **Z-basis while entangled** (known defect); the two-moduli issue |
| **M2e** | `gUnloop3` | **restated** — the whole-gadget restore is *vacuous* (the epilogue force-zeroes both bands). Claim must be about the *residue band before* the epilogue, or about the deferred-phase discharge. |

*Exit criteria per sub.* Theorem stated **at the program's real argument list** (G2), subject term
expanded (G1), with an inhabitation + a refuting control (G4), and its name in ACCEPTS (G8).

---

### M3 — Per-prime composition — **RISK: LOW — largely built**

`EndToEndSemantics` already proves: prime loop ⟶ `pyApproxModexp`'s fold, ∀-width, from one arrow
(`prime_loop_computes_the_fold`), with the limb factoring (`gOnePrime_limb_names`, `rfl`) and the
`denote`-composition (`denote_expand_seqLimbs`) in place.

*Remaining.* Split `PerPrimeArrow` into six per-limb arrows on a triple state `(dlog, res, acc)` —
the intermediate `Q_compressed`/`Q_residue` need decoding — then discharge each as M2 lands.

*Exit criteria.* `PerPrimeArrow` is **eliminated**, not merely localised.

---

### M4 — The value ↔ channel join — **RISK: HIGHEST; this is the keystone**

The value column (`denote`) and the channel column (`c_eval`: `gOnePrimeOn_pair_channel`, and the
named-κ vent phases landed this session) are **different functions of the same syntax with no
theorem relating them**. Capstone conjuncts 3 and 4 are joined by `And.intro` only.

*Deliverable.* An arrow: for a `dFrag`/`pSafe` circuit, the channel's action on `outerOf f g` has
basis-permutation part given by the value column. Expect a classical-register-on-wires model plus
offset reconciliation (the state types differ: pair-of-functions/no-offset vs one-function/offset).

*Why it matters.* Without M4, "the circuit computes the arithmetic" and "the circuit is a coherent
channel" remain claims about two different objects, and **no amount of M2 closes the goal.**

---

### M5 — Readout: Born + Ekerå — **RISK: MEDIUM (parallel track)**

`CircBornRail.outcomeProb` is a real definition **with no consumer**. `Capstone.G25Open.hQuantumRecoversDlog`
(shots → short discrete log; Ekerå-2023 Thm 1) is formalised nowhere. Line 3 (`Clean*`) has the
success-mass machinery — **this is where line-3 reuse is genuinely available**, since it is
circuit-agnostic analysis rather than a circuit theorem.

---

### M6 — Capstone consumption — **RISK: LOW once M3+M4 land**

`gidney25_factors_N` currently consumes **no** circuit theorem — deleting every circuit module would
not break it. Re-state it so the factoring conclusion's input is the frozen program's computed
value. *Exit criterion: deleting the circuit column must break the capstone.*

---

## 3. ACCEPTANCE GATES (every milestone, no exceptions)

**G1 subject-term** — `.call` → identity, so the subject must be `Circ.expand`ed, with a companion
theorem showing the unexpanded form is degenerate. *(A draft this session failed exactly this.)*
**G2 argument-list** — state it at the program's real arguments (`idx "Pm1" i`, not `var "modulus"`);
check every `idx` is bound in `arrsD` (an unbound `.idx` silently evaluates to `0`).
**G3 rail** — justify by citation that the chosen rail is admissible *for that gadget*.
**G4 non-vacuity pair** — satisfiable **and** constraining; neither half alone is evidence.
**G5 attribution** — break the constant, watch it go red, revert.
**G6 spec-driven** — the obligation is a `G25Instance` field with a refuting control; ask *can it
fail?* **and** *does it bound the right quantity in the right direction?*
**G7 reuse** — cite the existing asset; **generalise in place** rather than near-duplicate. Adding a
lemma the repo already had is a regression.
**G8 verifier** — name in ACCEPTS, module reachable from `FormalRV.lean`, file `git add`ed.

---

## 3b. EXECUTION LOG

| milestone | status | landed |
|---|---|---|
| **M2a** `gLoop2` limb — pilot | ✅ **DONE** | `gLoop2_limb_value` (the arrow, PROVED via `bandVal_of_loop2_postcondition` ∘ `shipped_circuit_computes_the_model`, at the real `idx "Pm1" i` call site), `bandInv_at_zero` (G4a inhabitation at the seed state) |
| **M1** spec completion | ✅ **partial → strong** | fields `D`, `hCl2`, `hClD`, **`hDlogFits : m < 2^(D−cl)`** — the register-sizing relation, recovered not invented; controls `smallD_dlog_fits`, `rsaD_dlog_fits`, **`rsaD_dlog_fit_is_tight`** (fails one bit of `cl` away), `validated_dlog_fits`; `hmm_from_spec` (`0 < p−1` from `hPrime`, no new field) |
| **M3** limb decomposition | ✅ **model side DONE** | `trioState` (the triple the pair-state could not express), `limbStep` (six model steps in py order), **`limbSteps_compose_to_approxStep`** (`rfl` — the six compose to `approxStep` and clear the residue), `limbStep_touches_distinct_registers` |
| **M4** value↔channel keystone | ✅ **steps 1–2** | `TwoSemanticsBridge.lean` — `denote_dPhase_id`; **all three release cells AGREE** (`_at_mz`, `_at_mx`, `_at_mxRz`); **they DIVERGE at feed-forward `cif`** with an exhibited witness, so `dSem = denote` is FALSE; `_at_cif_when_slot_matches` shows the obstruction is the guard convention ALONE ⇒ the missing object is a slot/wire INVARIANT, not an arrow |
| **M1** obligations, 2nd pass | ✅ **9 of 11 discharged** | **`expPrefix_eq_mod`** (`expPrefix` is a TRUNCATION `dlog % 2^((t+2)w3)` — an unfold, not new machinery) ⇒ `fuel_bounds_from_width` kills `hfuel`+`hfuel'` from `cl ≤ 128`; **`gpAt_bounds`** (kernel-reduced root table) ⇒ `hord_unconditional` + `gpAt_coprime` kill `hcop`+`hord` |
| M2b/c/d/e, M0, M5, M6 | ⬜ open | — |

### Use-site side conditions: 9 of 11 are now theorems

`hmmcl` `hpell` `hp` `hmm` `hcovDlog` `hfuel` `hfuel'` `hcop` `hord` — discharged.
Remaining: `hfit`/`hx0` (implied by the new `hDlogFits` field, not yet wired through `res_value`).

★ M2a validated the architecture: a limb arrow CAN be discharged into the composition, and the
route is `proved-arrow → BandInv → bandVal → limbStep`. The remaining four limbs owe only the
circuit side, and §2d says which rail that must be on.

## 4. HONEST ASSESSMENT

- **M1, M3 are near.** M2a is a pilot that should land quickly and validates the M2 architecture.
- **M2b–M2e are the bulk** — four row proofs at frozen layout, each gated on a *known defect* that
  must be repaired or explicitly scoped first. These are not transcription exercises.
- **M4 is the keystone and is not reducible to more arithmetic.** If only one thing is done, do M0+M4.
- **M5 is genuinely open research** (Ekerå-2023 Thm 1), and is where line 3 helps most.
- ⚠ The **paper-faithfulness defects already found** (py:316 XOR guard unrepresentable at this
  layout; rsaD loop1 over-read; `gidneyCompare`'s Z-basis release; two moduli) must be resolved or
  explicitly scoped **before** the corresponding loop is proved — per
  `never-prove-a-paper-unfaithful-program`.

---

## 5. PHASE A — DECOUPLING THE CLEAN CHAIN FROM ITS ORACLE (executed)

**Goal.** Refactor the existing Clean/REBUILD-SHOR end-to-end proof onto the new design, in which
spec and program are separate from proof, so that its statement no longer names any particular
circuit.

### 5.1 What the survey found

`Capstone/CleanEndToEndViaPin.ourClean_hdef_from_pin` mentions the `RealModexp` oracle in six of its
hypotheses (7 syntactic occurrences). Two of them — `hQpsi` and `hExpAgree` — touch it only through
the composite `fun x y s => Gate.applyNat O (seedIn (x + 2^nx*y) s)`, which `hpsiOut` identifies
with `psiOut`.

★ The decisive fact came from grepping each binder **inside the proof body**, not from reading the
signature: all **eleven** oracle-facing binders

    hbodySwap  hbwt  hbe  hbs  hdisj  hdim  e0Of  hseed_scratch  he0lt  hseed_dec  hseed_agree

are used in exactly ONE block — the `have hswap` that calls `ourCleanP_psiSeedSwap_offQBand`.
Everything downstream reads only `psiOut`-level facts.

### 5.2 What landed

| item | where |
|------|-------|
| `psiFun_eq_oracle_comp` — the oracle-composed lambda **is** `psiOut` (one `funext`) | `Audit/Gidney2025/CleanPsiGeneric.lean` |
| `oracle_comp_can_differ_from_psi` — refuting control: `hpsi` is load-bearing | same |
| `hQpsi_of_psi` / `psi_of_hQpsi` — readout obligation transported, BOTH directions | same |
| **`ourClean_hdef_from_pin_of_psi`** — the oracle-free core; **no `Gate` in any binder or in the conclusion** | `Capstone/CleanEndToEndViaPin.lean` |
| `ourClean_hdef_from_pin` re-derived from the core; signature unchanged, body no longer duplicated | same |

### 5.3 ⚠ Two corrections made in the course of this

1. **My own first draft was wrong.** It recorded `hbwt`/`hbe`/`hbs`/`hpsiOut` as an *irreducible*
   `Gate`-level residue. Refuted by construction — see 5.1. §3 of `CleanPsiGeneric.lean` now states
   the interface instead of a false impossibility.
2. **`CleanChainVacuity.lean:127` was stale.** It called `ourClean_hdef_from_pin` "worse than
   empty… a statement about the modulus 1". That degeneracy requires the fit bound instantiated at
   `D := N / 2^t`; the current theorem carries no `hfa` at all and derives its fits at
   `D := 2^(nn+1)`. Docstring corrected; the vacuity theorem itself is retained as a live guard.

### 5.4 THE INTERFACE, NAMED

To reach the Clean end-to-end overlap-deficit bound, a circuit must exhibit an output family
`psiOut` and prove exactly:

    hswap   hQpsi   hExpAgree   hfitPhi   hfitPsi   hdist   hdistN      (+ hW hband hmask hNq hS)

None of these mentions how `psiOut` was produced. **This is the target for Phase B.**

⚠ **Still open, and not weakened by Phase A:** whether the frozen parametric program can discharge
that interface. It cannot do so by *being* a `Gate` — `Gate` has five constructors (`I X CX CCX
seq`), no measurement, no feed-forward, no Hadamard-then-measure release, and
`DensityParametric.gApproxModexp_not_in_fragment : dFrag (Circ.expand envD 7 gApproxModexp) = false`
is `rfl`-checked. It must supply `psiOut` from its own channel column.

### 5.5 PHASE A — BUILD VERIFICATION (root build, LEAN_NUM_THREADS=2)

| check | result |
|-------|--------|
| errors in any module touched by Phase A | **0** |
| `sorryAx` anywhere in the root build | **0** |
| total `verifier ACCEPTS` | **15485** |
| `ourClean_hdef_from_pin_of_psi` (the oracle-free core) | **ACCEPTS** — propext, Quot.sound, Classical.choice |
| `ourClean_hdef_from_pin` (re-derived; regression check) | **ACCEPTS** — same axioms |
| `ourEH_end_to_end_clean_via_pin` (downstream) | **ACCEPTS** — same axioms |
| `psiFun_eq_oracle_comp` / `hQpsi_of_psi` / `psi_of_hQpsi` | **ACCEPTS** |
| `oracle_comp_can_differ_from_psi` (refuting control) | **ACCEPTS** |
| REJECTS | 9, ALL pre-existing (LatticeSurgery/QEC `decide` set + the ProofGate self-test fixture) |
| root build exit code | 1 — **all errors confined to `Shor/Program/GE2021QCLA.lean`**, another session's file, red at baseline and not a Gidney-2025 target |

⚠ A first build attempt FAILED with `unexpected token '/--'; expected 'lemma'`: the new core's
docstring had been inserted between the existing docstring and the theorem it documented. Fixed by
converting the outer block to a `/-! … -/` section comment covering both theorems. Recorded because
reading the diff did not reveal it — the build did.

---

## 6. PHASE B — GRADED, AND THE BLOCKER MADE MACHINE-CHECKED

A 12-agent survey (6 obligations, each adversarially refuted) graded the Phase A interface against
the frozen program. **All six surveys were refuted on detail.** Corrected verdicts:

| obligation | verdict |
|---|---|
| a `psiOut` at the frozen program | machinery-only-no-theorem |
| `hswap` | machinery-only-no-theorem |
| `hQpsi` | **blocked-by-defect** |
| `hExpAgree` | blocked-by-defect (upstream only — see below) |
| `hfitPhi`/`hfitPsi`/`hdist`/`hdistN`/`hmask` | machinery-only-no-theorem |
| downstream → final headline | exists-elsewhere-needs-transport |

### 6.1 THE BLOCKER, NOW A THEOREM — `Audit/Gidney2025/ReadoutPrimeBlindness.lean`

`ourReadout` (`Modexp/Select/SelectEHModexp.lean:136`) sums a summand that ignores its binder:

    ((Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc)) % trunc

* §1 `ourReadout_collapses_to_multiplication` — PROVES it equals `(P * c) % trunc` for a single
  `c`, for ALL `Tf`. The "sum over primes" is `P` copies of one prime's contribution.
* §2 `#guard` at the shipped instance — `Gidney2025Direct.lookup4Val w4 i j addr` depends on `i`
  through `p := pAt i`, `u := contribOf L p`, and the six shipped primes give six DISTINCT values
  at `w4=2, j=0, addr=1`: `696629, 661758, 475865, 294530, 230841, 561558`. The collapsed form
  `6 × 696629 = 4179774` vs the genuine sum `2921181`.
* §2 also carries an ATTRIBUTION control: holding `i` fixed, collapsing reproduces the genuine sum
  exactly — so the disagreement is caused by the prime index, not the window or address.
* §3 `ourReadout_is_free_at_zero_count` / `ourBAct_is_constant_at_zero_count` — exhibit the
  `Pcount := 0` degeneracy that would "discharge" `hQpsi` with no content, since `Tf`/`yOf`/
  `Pcount`/`accResult`/`d` are bare parameters with no circuit attached.

⇒ **`ourBAct` is not the arithmetic the frozen program computes.** `hQpsi` is not provable as
stated. The repair is to the SPEC (`ourReadout`/`ourBAct`), and per
`never-prove-a-paper-unfaithful-program` it comes before any attempt on loop4.

Build: exit 0, 0 errors, 0 `sorryAx`, 5/5 ACCEPTS, 4/4 `#guard`s.

### 6.2 OTHER VERIFIED FINDINGS

* ⚠ **The five deviation bounds are proved NOWHERE, at any object.** All 26 occurrences of
  `Nat.dist (ourBIdeal …) (ourBAct …)` are hypothesis binders — including in the existing
  end-to-end theorem. They are the paper's Assumption 2; that they are assumed should be stated.
* ⚠ **The repo's only `sorry` was content-free** (`CleanWiringCharSum.lean:118`,
  `contigBranchFunbool_resBit`): its conclusion IS its hypothesis `hresRead`, instantiated. Closed
  with a one-liner; the file now records that closing it PROVED NOTHING. Same file's
  `hside : True` binders (:164/:413/:540) are content-free, and its header claimed "every body is
  `sorry`" — stale in the UNDERSTATING direction. Tree-wide `sorry` count is now 0.
* ⚠ **`psiOut` presupposes a basis→basis circuit** — `ourRealFullOverlap` builds the state as
  `∑_{x,y}∑_{s<W} ehAmp W • f_to_vec dim (psiOut x y s)`.
* ⚠ **The seed is manufactured INSIDE the frozen program** (`Gidney2025Direct.lean:1365` H band),
  not supplied as an input; nothing frozen has type `Nat → Nat → Nat → (Nat → Bool)`.
* ⚠ Layout mismatch (contiguous `accBase4+i` vs frozen stride-3 `accBase+3k+1`) and scale mismatch
  (`ourBIdeal` N-space vs `ourBAct` Q-space, differing by `2^t`).
* ⚠ Every exhibited non-vacuity witness sets `t=0`, `nx=ny=0`, `Pcount=0`/`trunc=1` so `dist=0` by
  construction — no witness exercises the ε-deviation regime.
* ★ CORRECTIONS from the refuters: the feared `hExpAgree` mismatch is NOT real (G25's exponent
  register is not measured away inside the modexp); and `tailDSafe_at_witnessEnv` IS proved
  (`ShippedGadgetSuperposition.lean:611`) — the first survey misread a stale prose note at :313.

---

## 7. DEFECT D4 — `gidneyCompare`'s Z-BASIS FLAG RELEASE — REPAIRED

**The recorded blocker was false.** `Gidney2025Vocab.lean` said a faithful release "needs a
reversible uncompute of `gidneyCompareRaw`'s flag, which this vocabulary does not have". The
uncompute is just the SECOND COPY of the same `CX carry → flag`; what blocked it was ORDERING —
`gidneyCompareRaw` runs `gidneyMeasReverse` first, releasing the carry before anything could use it.
The same note also mis-identified py:242's `mx_rz` as this release (that is the WRAP bit, released
by `gidneyModAddBack`).

**Paper basis** (vendored, `Library/2505.15917/`): `main.tex:1298` defines `qpu.z(Q_a < b)` as
"phase flip the parts of the superposition where" — a PHASE, with no ancilla in the source language.
py:244/292/318 are all `qpu.z(<pred>)`; py NEVER measures the predicate. `main.tex:1293` requires
every register and kickback phase uncomputed.

**New body**: `gidneyForward n ⨾ CX ⨾ Z ⨾ CX ⨾ gidneyMeasReverse n cb`, using
`CX c t ⨾ Z t ⨾ CX c t = Z t · Z c` and the flag entering/returning at `|0⟩`.

**Numerics run BEFORE the edit** (2-qubit density sim): on every reachable input (flag `|0⟩`) old
and new agree on ALL bit values; carry purity 0.5 → 1.0, coherence 0.0 → 0.5. Same values,
destroyed coherence — invisible to `denote`/`applyNat`/`dSem`/`runOn` and to every Toffoli-counting
cost guard. ⚠ My first sim omitted that `Circ.mz` RESETS and gave a spurious "values differ"; the
corrected sim is the one above.

### 7.1 Every count it moved — 9 modules, each found by a separate build

| count | before → after | module |
|---|---|---|
| `nMz` | 5068 → 5030 (−38, one per instance) | DenoteErasureAudit |
| `nInstr`/`nH`/`nRz` | **unchanged** | DenoteErasureAudit |
| `classicalFree` | 29 → 30 | SignedGadgetCensus |
| P6b step / whole | 2 → 1 ; `4(W3a−2)W3b` → `2(W3a−2)W3b` | Gidney2025Direct |
| call sites / zip / binding | 93→94 / 92→93 / 60→61 | SignedTransportGlobal |
| `!lowerable` (`lowerable` unchanged at 51) | 42 → 43 | SignedTransportDefect |
| coverage | 51-of-125 → 51-of-126 | SignedTransportNonvacuous |
| `topReach` | 46 → 45 | SignedTopLevelLowering |
| capture-check denominator | 125 → 126 | SignedFuelDiscipline |
| cost `meas` @tiny / @good | 19→18 / 26→25 | SignedLoweredResource, SignedFeedForwardOrder |
| `measPairs` / `cifConds` | 19→18 / 24→23 | SignedFeedForwardCheck |

Renamed three count-encoding theorems (`sixty_…`→`sixtyone_…`,
`…onetwentyfive`→`…onetwentysix`, `three_rails_agree_on_nineteen`→`…_eighteen`); none had external
references.

### 7.2 ★ WHAT THE PROPERTIES DID — the part that matters more than the counts

* `no_frozen_call_site_captures` still `= 0` — the new site captures nothing.
* Both feed-forward triggers still empty — a well-formed measure/cif pair was removed, no slot/wire
  separation introduced.
* Three independent traversals (`costN?` algebra, `measSyn`, `measPairs`) moved 19→18 TOGETHER.
* `lowerable`/`lowerReady` unchanged at 51 — the repair moved denominators, not coverage.
* ★ **RESOURCE SIGNATURE IS PARAMETER-INDEPENDENT**: at BOTH the degenerate and non-degenerate
  points, `meas` −1 and `t`/`toff`/`cliff`/`rot` IDENTICAL. The paper charges comparisons in
  Toffolis; the Toffoli count does not move. **The coherence fix is free in the paper's currency.**

### 7.3 ⚠ CROSS-DEFECT INTERACTION WITH D2 (py:316)

Fixing D4 HALVED P6b's overwrite count on the pass-2 guard slot (2 → 1 per step), a measured fact
underpinning the py:316 unrepresentability argument. **P6's conclusion SURVIVES** —
`gidneyModAddBack` still overwrites the slot once per step, and one overwrite is as fatal as two.
★ This surfaced only because the guard pins EXACT counts; an "≥ 1 overwrite" guard would have stayed
green and gone stale.

### 7.4 ⚠ NOT closed by this

`gidneyMeasReverse`'s own carry releases remain Z-basis (`GidneyPrograms.lean:109-120`) — the
separately recorded measured-adder defect. And `classicalFree = 30` is SYNTACTIC on `d.body`; it does
not mean 30 measurement-free gadgets.
