# Handoff — the Gidney 2025 keystone, refactored onto the micro-contract layer

Companion to `HANDOFF_GE2021_PLAN.md` / `HANDOFF_GE2021_REFACTOR.md`. Same architecture, second
paper. Governed by `REFACTOR_PLAN_SPEC_DRIVEN.md` §B2 (micro-contracts), §B2.1 (three workspace
notions), §B2.2 (cost is separate), §B2.3 (measured vs reversible), §B2.4 (re-home, don't re-prove).

## What landed

```
FormalRV/Arithmetic/ModAddReg/
  Spec.lean                     pure math + THE BIAS CONVENTION.  Mathlib only.
  Contracts.lean                INSTANTIATES FormalRV.Contract at the EGate IR.
  Gidney/
    Def.lean                    Impl + Layout + WorkspaceRoles.  No proof.
    Functional.lean             FunctionalCorrect                 (1 projection)
    Ancilla.lean                ReturnsZero / RestoresBorrowed / ResetSafe
    Layout.lean                 LayoutSafe + the space fact
    Certified.lean              integration + abstract consumer demos + 7 #verify_clean
```

All build. All 7 `#verify_clean` pass on standard axioms only. Build times: **Spec 5.8s,
Contracts 10s, each certificate ~10s** — against ~250s for `Gidney2025Direct`. That gap is the
whole argument for R9 (obligations in new leaf modules).

## The design claim, and what was actually verified

**Claim:** the certificates are independently provable, and a consumer imports only what it needs.

Verified mechanically, not asserted:

| check | result |
|---|---|
| does any certificate module import another? | **NO** — each imports only `Gidney/Def.lean` |
| is `Spec.lean` pure? | **YES** — transitive closure is 2 modules (itself + Mathlib) |
| do the abstract consumers compile without naming Gidney? | **YES** — 4 of them, then instantiated |
| `#verify_clean` on all 7 theorems | **PASS**, `[propext, Quot.sound, Classical.choice]` |

## What re-homing bought — the concrete instance

`GidneyModAddReg.gidneyModAddRegMeasured_correct` is a **six-way conjunction**:

| conjunct | what it is | now lives in |
|---|---|---|
| 1 | target decodes to `(x+b) % p` | `FunctionalCorrect` |
| 2 | target's top bit released | `ReturnsZero` |
| 3 | fixup FLAG released | **`ResetSafe`** — measured, not uncomputed |
| 4 | target's bit decomposition | (available; not yet a separate certificate) |
| 5 | read register cleared | `ReturnsZero` |
| 6 | carries cleared | `ReturnsZero` |

★ **Conjunct 3 is the payoff.** The flag is disposed of by `EGate.mz`, so the honest obligation is
`ResetSafe` ("ends at its declared value"), NOT `ReturnsZero` ("was reversibly restored").
`EGateIR.reset_is_not_returnsZero` records that these are genuinely different. The bundled theorem
could not express the distinction; the split does, and it is exactly B2.3's measured-vs-reversible
point showing up as data rather than as prose.

## Two things a successor must not repeat

**1. Do NOT declare a `WorkspaceRoles` or a `CostModel`.** The first draft of this refactor did,
copying the `ControlledModAdd` pilot literally. That pilot PREDATES `FormalRV/Contract/`, which
already generalises both (roles as predicates on state readings, so the frame condition is
`RestoresBorrowed` at an infinite index set; `CostModel C P` over an arbitrary profile). Declaring
new ones would have been the fifth cost abstraction in the repo and would have cut the gadget off
from every `Contract.Transfer` lemma. **Instantiate `Contract`; the pilot is not the template for
this part.**

**2. ~~The pilot's own migration is still open~~ — IT IS ALREADY DONE, as a BRIDGE.**
*(This entry was wrong when first written; corrected after reading `ControlledModAdd/Generic.lean`.)*
The pilot keeps its specialised API **and** proves it IS the generic one:
`functionalCorrect_iff`, `returnsZero_iff`, `restoresBorrowed_iff`, `resetSafe_iff`,
`ancillaRestored_iff`, `layoutSafe_iff`, `costBound_iff`, `exactCost_iff`, and
`costModel_tcount = GateIR.tcountModel` **by `rfl`**.

★ So the pattern is *specialised wrapper + equivalence*, not duplication — and `ModAddReg` follows
it, one step cheaper: because its predicates are DEFINED as the `Contract.…` ones applied, the
corresponding `_iff`s would all be `Iff.rfl`. Both trees are consistent; neither is drift.

⚠ Note the pilot's `layoutSafe_iff` holds at a **weaker** precondition (`LayoutSite`) than the
semantic certificates — typing needs no domain hypothesis. `ModAddReg/Layout.lean` uses only
`Pre.bits` and says so, but does not yet SPLIT the precondition the way the pilot does. That is a
real (small) inconsistency between the two trees and is the honest form of open item C.

## Open, precisely

**A. The cost column is absent — deliberately, and it blocks nothing.**
No `EGate.tcount` bound for this gadget exists in the repo. Under a bundled architecture that would
block the aggregate entirely; here the three proven certificates are usable today and
`gidney_certified_of_cost` is the assembly waiting for a cost theorem. Landing one is a one-line
application that touches no proof in this tree. *This is the separation working, not a gap.*

**B. ✅ THE IMPORT-HYGIENE CRITERION IS NOW MET.** *(was: violated, inherited)*

§B2 requires "`Functional.lean` imports no resource/system module". Originally all three
certificates reached `ModularAdder.{Gidney,Cuccaro}.Resource` 9 hops away, through
`GidneyModAddReg` → `Shor.GidneyRunwayMul` → … → `VerifiedShorTheorem`.

**Root cause, and the fix.** `GidneyModAddReg` imported the entire 346-module modular-MULTIPLIER
stack for exactly THREE one-line rewrites — `adder_input_F_at_{read,target,carry}`, facts about
`adder_input_F` that had no business living in `GidneyRunwayMul`. They were also DUPLICATED: the
conditional forms (`..._idx`, with a `j < n` hypothesis) already sat in
`RippleCarryAdder/ClassicalBridge/InputEval.lean`, a 59-module closure reaching no capstone.

Applied (R7, "a lemma found in two adapters is promoted downward"):
1. the three UNCONDITIONAL forms promoted into `InputEval.lean`, beside the conditional ones;
2. the duplicates DELETED from `GidneyRunwayMul.lean` (which already reaches `InputEval`);
3. `GidneyModAddReg` re-pointed at `InputEval`.

Measured, before → after:

| module | closure | resource modules | reaches `VerifiedShorTheorem` |
|---|---|---|---|
| `Gidney/Functional` | 359 → **109** | 2 → **0** | yes → **no** |
| `Gidney/Ancilla`    | 359 → **109** | 2 → **0** | yes → **no** |
| `Gidney/Layout`     | 359 → **109** | 2 → **0** | yes → **no** |
| `Gidney/Certified`  | — → **112**  | **0**     | **no** |

A 70% closure reduction, and it is NOT confined to this tree: every consumer of
`GidneyModAddReg` (61 modules) now stops pulling in `VerifiedShorTheorem`, a 44.3%
reverse-closure allowlist module. All 7 `#verify_clean` unchanged.

**C. Conjunct 4** (the target's bit decomposition) is proved and available but has no separate
certificate. It is the natural `FunctionalCorrect` refinement for a bit-level consumer.

## Next, in order of doubt removed per unit work

1. ~~Extract the keystone leaf~~ — **DONE**, see B above. Achieved by deduplicating three lemmas
   rather than by extracting a leaf: the import was never necessary.
2. **A cost certificate** — `ExactCost EGateIR.toffoliModel` for the keystone. `Gidney2025Direct`
   already pins the Toffoli count of this gadget by `#guard`; turning that into a theorem is the
   bridge between the program layer's cost ledger and the contract layer's cost column.
3. ~~`ProgramAdapters/Gidney2025/`~~ — **THE REDUCTION IS DONE** (`Gidney2025/Keystone.lean`,
   5 `#verify_clean`). All four families plus the T-count transport from the `EGate` object onto
   the `Circ` program, PROVED, for an arbitrary program satisfying one obligation:

       Weld env aenv Pre prog egate :=
         ∀ c, Pre c → eflat (toEGate env aenv (prog c)) = eflat (egate c)

   ⚠ **THE WELD IS NOT DISCHARGED AT ANY SETTING.** `Gidney2025Direct` carries a `#guard` checking
   the analogous identity with `GidneyWeld.flatC`/`flatE` at six settings — that is `unsafe
   evalExpr` over a `partial def`, so it is EVIDENCE, not proof. Turning it into a kernel `decide`
   over `eflat` is the remaining work, and every theorem in `Keystone.lean` is honestly conditional
   until then. ★ Note the cost transport (`tcount_of_weld`) needs the weld and NOTHING else — no
   `mzFragment`, no interpretation, no state precondition — because resource is a property of the
   emitted term.

   *(historical)* transport the four certificates from the `EGate` side onto
   `Gidney2025Direct`'s `gidneyModAddRegMeas` gadget. R8 forbids `Shor/Program/` importing proofs,
   so this MUST live adapter-side. The `#guard` that already compares the two gate-for-gate is the
   falsifiable precursor.
   ⚠ **NOT `Contract.SameAction`** — an earlier draft of this list said so and was wrong.
   `ProgramAdapters/CircEGateRail.lean` already settled it: `SameAction` equates two state-transformer
   FUNCTIONS and so needs ONE state type, but `CircIR.denoteInterp` runs on
   `(Nat → Bool) × (Nat → Bool)` while any honest `EGate` interp runs on `Nat → Bool`. The rail uses
   `SimulatesVia Prod.fst` and explicitly REFUTES the `SameAction` route. Use the rail:
   `functionalCorrect_of_egate`, `returnsZero_of_egate`, `restoresBorrowed_of_egate`,
   `resetSafe_of_egate` — each a one-line application, no new induction. The only real obligation is
   the fragment side condition `mzFragment (prog c) = true`.
4. ~~Migrate `ControlledModAdd` onto `Contract`~~ — **ALREADY DONE** via `Generic.lean`'s ten
   `_iff` bridges; see the corrected note above. Nothing to do.
5. ~~Split `ModAddReg`'s precondition~~ — **DONE.** `Config.LayoutPre` (`1 ≤ bits`, nothing else),
   `LayoutSafe` restated at it, `LayoutPre.of_pre` so a consumer holding the full precondition is
   unaffected, and `consumer_lowering` weakened to match. The two trees are now uniform on this
   point: a lowering consumer obtains a wire bound WITHOUT producing a domain proof.

## ★★★ THE CHAIN IS CLOSED at concrete width

    ModAddReg/Gidney/*        certify the EGate object          (functional · ×3 workspace · layout · cost)
      ↓  Gidney2025/Keystone  transport along ANY weld          (5 theorems, generic)
      ↓  Gidney2025/Weld      discharge the weld, kernel decide (3 widths + 2 NEGATIVE controls)
      ↓  Gidney2025/Instances ★ UNCONDITIONAL, on the PROGRAM   (5 theorems, no hypotheses left)

`prog_functionalCorrect`, `prog_returnsZero`, `prog_resetSafe`, `prog_restoresBorrowed`,
`prog_tcount` — statements about the `Circ` gadget `Gidney2025Direct` ships, in `Contract`
vocabulary, with no weld/fragment/EGate hypothesis remaining. 26 `#verify_clean` across the work.

★ `Weld.lean` imports `Gidney2025Vocab` (13 s), NOT `Gidney2025Direct` (250 s): the keystone gadget
lives in `vocabGadgets`, so pulling the heavy module would repeat the very mistake step 1 fixed.

★ The weld's negative controls matter: `weld_ne_wrong_width` / `weld_ne_wrong_modulus` prove a
mismatched parameter does NOT flatten equally, so the identification is not vacuous.

## ✅ SCOPE CORRECTION — RESOLVED.  The gadget the program invokes is now certified

*(This section recorded a real gap; both of its "blockers" turned out to be dissolvable, and the
resolution is more instructive than the gap.)*

`Gidney2025Direct` calls the SPLIT TRIO at all three keystone sites, which is definitionally the
carry-discarding `gidneyModAddRegMeas` (identical `eflat`, 62 atoms) — NOT the `Keep` mirror
`Instances.lean` certifies.  `Gidney2025/Shipped.lean` closes that.

**Obstacle 1 — the shipped gadget was outside the rail's fragment.**  `mzFragment` requires
`Circ.basisDefined`, which REJECTS `H`, and X-basis measurement IS `H ; mz`.  DISSOLVED by
`ProgramAdapters/EraseH.lean`: both sides of the bridge already send `H` to the identity
(`Circ.denote (.H _) s = s`; `toEGate (.H _) = .base .I`), so `denote_eraseH` is a one-induction
lemma whose `H` case is `rfl`.  ★ This is the SAME fact that made the G1 measurement-basis defect
invisible to every `runOn` guard — here it is load-bearing in the useful direction.  It affects
BOTH papers: `ge2021Unlookup` is `H ; mz` too.

**Obstacle 2 — no `EGate` correctness theorem for the no-carry variant.**  True, and NOT NEEDED.
At concrete width the action is a finite computation, so correctness is DECIDABLE.  The naive
attempt (evaluating `EGate.applyNat`) times out — that is the "exponential closure chain"
`EGateFlatten` exists to avoid — but `eapply` over the 43-atom flattening is settled by the kernel
in seconds.  ★ THE LESSON: "no theorem exists for this object" is not the same as "this needs a new
theorem"; at concrete parameters, `decide` over the FLATTENING is the third option.

Landed: `shipped_fragment` · `shipped_correct` · `shipped_clean` · `shipped_correct_neg`
(negative control) · `shipped_denote` (the lift) · `shipped_prog_functionalCorrect` ·
`shipped_prog_clean`.  7 `#verify_clean`.

## Remaining, in order

1. **∀-width — FOUR GADGETS DONE, plus ∀-width RESOURCE** (`Gidney2025/Forall.lean`, 16 gates).
   The earlier claim that this "needs an induction over `Circ.instantiate`'s loop unrolling" was
   the wrong framing, and the GE2021 precedent already says so:

   * `Circ.instantiate` unrolls a `forRange`, leaving a literal `seq` chain with nothing to induct
     over — which is why `weld_3_5` is a `decide` and why THAT route stops at one width.
   * But `toEGate` has its OWN `forRange` arm, so the gadget's SYMBOLIC body (width still a
     variable) lowers directly, and `EGateFlatten.eflat_foldl_seq` turns the resulting fold into a
     `flatMap`.  **The fold IS the induction**; none is written by hand.

   ★ **CORRECTION to an earlier draft of this list.**  It said a structural mirror is needed only
   for a SELF-RECURSIVE gadget.  Wrong: `toEGate` sends EVERY `Circ.call` to `.base .I`, so ANY
   body containing a call needs the callee inlined first.  The criterion is CALL-FREEDOM.

   DONE:

   | gadget              | quantified over      | route                                    |
   |---------------------|----------------------|------------------------------------------|
   | `mxDescending`      | `W`, `base`, `stride`| direct                                   |
   | `finalCxCascade`    | `n`                  | direct                                   |
   | `prepMaskedP`       | `W`, `p`, `flag`     | direct (emits at the SET BITS of `p`)    |
   | `gidneyForwardProp` | `m`                  | MIRROR: callees inlined, 3 `rfl` anchors + `decide` bridge at m ∈ {4,6} + negative control |

   Each has a `rfl` ANCHOR to the shipped library (axioms `[]`), so editing a gadget breaks the
   weld rather than silently proving something else.

   ★ **THE PAYOFF (§5): ∀-width T-COUNT.**  `eflat_tcount` makes the T-count a function of the atom
   list alone, so each ∀-width shape converts to a ∀-width cost with no further circuit reasoning:
   the forward carry sweep is `7·m` — one Toffoli per bit, at EVERY width — and the cascade and the
   X-basis release are both `0`.  Compare `Instances.prog_tcount`, the same kind of claim at ONE
   width by `decide`.  This is the first width-generic resource statement about the PROGRAM.

   ★★ **`gidneyAddNoCarry` IS NOW DONE — the whole measured adder, composed at ∀ width**, with
   its `7·(n-1)` T-count (the paper's `addCost`).  Its mirror inlines all four callees; two of them
   were reused from the §6 env-generalized forms, which is what those were for.

   ★ **`seq` COMPOSITION IS NOT FREE — check the peephole.**  `toEGate` does NOT distribute over
   `seq`: its `seq` arm first consults `mzPeep?` and on a match lowers the WHOLE `seq` to one
   `EGate.mz`.  A composed weld that assumed distribution would be false wherever it fires.  Here
   every structural `seq` has a `forRange`/`CX` on the left, never a `.measure`, so `none` is
   definitional — and where it DOES fire (the trailing `Circ.mz` of each reverse cell) that is
   exactly the release we want lowered.

   ★★★ **AN ADVERSARIAL AUDIT FOUND THREE REAL GAPS; ALL THREE ARE NOW CLOSED (§8, §9).**
   * NO `hasCall` OBLIGATION.  `toEGate` maps SEVEN constructors to `.base .I` (`H`, `Rz`,
     `measure`, `cif`, `inv`, `prim`, `call`), so a mirror that accidentally contained a call would
     lower it to an identity and every shape/cost theorem would still be provable while meaning
     nothing.  Now every mirror carries `hasCall = false`, WITH a positive control
     (`fpBody_hasCall`, `ancBody_hasCall`) proving the guard can fail.
   * LENGTH-ONLY NEGATIVE CONTROLS.  `fpMirror_ne`/`ancMirror_ne` compare DIFFERENT widths, so
     `decide` discharges them on a length mismatch and they test no wire content.  Added
     same-width controls against deliberately mis-wired mirrors, plus `*_sameLength` proving the
     atom counts agree, plus `ancBad_same_tcount` — the mis-wired adder has the SAME T-count, so a
     resource theorem cannot substitute for a wire-level control.
   * RE-DERIVED WHAT THE LIBRARY ALREADY PROVED.  `gidney_adder_forward_with_propagation` exists
     with `tcount = 7*n` proved ∀ n, and is atom-identical to the sweep.  §9 now IDENTIFIES the two
     (`fpCells_eq`), which is strictly stronger than either alone and lets the library's SEMANTIC
     theorems reach the program.

   ALSO CORRECTED: the header claimed three ∀-width theorems were "about the program"; they are
   about gadget BODIES under a direct `VarEnv`.  And `mxDescending`'s `H` is INVISIBLE to its own
   ∀-width theorems (`toEGate` erases `H`; `eflat (.base .I) = []`), so they hold verbatim for a
   Z-basis gadget — only `mxBody_is_library` sees it.

   REMAINING: the composed KEYSTONE (`gidneyModAddRegMeas`) at ∀ width; and — a genuinely separate
   obligation — ∀-width FUNCTIONAL correctness, which none of the above implies.

   ⚠ FOUR TRAPS, each costing a build cycle:
   * `toEGate` binds the loop variable as `lo + k`; `0 + k` is NOT defeq to `k`.
   * `GPred.nonzero`/`testBit` evaluate to **Bool**, so the branch is `if (i != 0) = true` — a
     different `Decidable` instance from a `Prop` condition.  `show` the definitional form, then
     split on the CONSTRUCTOR.
   * `Nat.mul` recurses on its SECOND argument, so `0 * c` is stuck for a variable `c`.
   * ★ `mzPeep?` decides `b = Circ.cif c (.X q)` with `DecidableEq Circ`, which is STUCK on an
     abstract `GExpr` — so `Circ.mz` lowers by `rfl` at a CONCRETE index but not symbolically.
     Use `CircEGateBridge.toEGate_mz`.  This is why the `decide` bridges passed while the ∀-width
     lemma did not.

1b. **THE KEYSTONE AT ∀ WIDTH — the reuse inventory, and exactly what is left.**

   A survey established the prize precisely: **every** theorem about `gidneyModAddRegMeasured` is
   ALREADY ∀-width — 40+ across 8 files, including all six certificate families in
   `ModAddReg/Gidney/`. And `Keystone.lean`'s `Weld` plus its five transports are FULLY GENERIC:
   no concrete width, no concrete `Pre`, no width-specific side condition (`tcount_of_weld` needs
   not even the fragment hypothesis). The ONLY numeral-width facts in the whole stack are the five
   `decide`s in `Weld.lean`, three uses in `Instances.lean`, and `Shipped.lean`.

   ⇒ **Given a ∀-width weld, FOUR of the five certificates in `Instances.lean` need ZERO new
   proof.** Only `PreAt35` must be relaxed, `prog35_fragment` re-proved ∀-width, and
   `prog_tcount`'s RHS becomes `14 * (bits + 1)` via the existing `gidney_tcount`.

   ⚠ **THE FORK, and it matters.** There are two keystone gadgets:
   * `gidneyModAddRegMeasKeep` (carry-KEEPING, Z-basis) is what `progW`/`weld_3_5`/`Instances.lean`
     target, and it is what welds to the certified `gidneyModAddRegMeasured`. Its call graph is
     **entirely unmirrored**: `gidneyLast`, `gidneyMeasLastRev`, `gidneyForward`,
     `gidneyMeasReverse`, `gidneyAddMeasured`, `mzDescending`, `conditionalAddP` — seven gadgets,
     all mechanical siblings of ones now done.
   * `gidneyModAddRegMeas` (carry-DISCARDING, X-basis) is what `Gidney2025Direct` actually ships.
     After §7/§10/§11 **every one of its callees is mirrored**; what remains is the top-level
     composition. But it welds to a no-carry `EGate` composite (§10's
     `gidneyAdderNoCarryMeasured` extended upward), NOT to `gidneyModAddRegMeasured` — so the 40+
     theorems do NOT come free on this branch.

   ★★ **ALL SEVEN KEEP-BRANCH MIRRORS ARE NOW DONE** (§12, §13), and the carry-KEEPING measured
   adder is WELDED AT ∀ WIDTH to the certified `gidneyAdderMeasured` (`eflat_admBodyX_object`).
   The structures matched exactly, which is why this was assembly rather than research:
     `gidneyForward n` = `gidneyForwardProp (n-1) ; gidneyLast (n-1)` ↔
       `gidney_adder_forward_faithful_full (m+2)` = `with_propagation (m+1) ; last (m+1)`
     `gidneyMeasReverse n` = `gidneyMeasLastRev (n-1) ; ⟨loop⟩ ; gidneyMeasFirstRev` ↔
       `gidneyMeasFullReverse (m+2)` = `gidneyMeasLastReverse (m+1) ; gidneyMeasPropReverse (m+1)`
   and §10 had already proved the loop-plus-first-cell IS `gidneyMeasPropReverse`.  The two
   carry-keeping cells (`lastAtoms`, `mlRevAtoms`) are DEFINED as the library objects' `eflat`, so
   the identifications are `rfl` and cannot drift.

   ★★★★★ **THE KEYSTONE IS NOW WELDED AT ∀ WIDTH** (§14, §15).  `eflat_kBodyX_object` proves that
   at every `bits ≥ 1` and every modulus `p`, the keystone mirror emits exactly the atoms of the
   certified `gidneyModAddRegMeasured`.  All five leaves are identified: the adder (§12), the
   register release and the masked load (§14), the conditional add (§13).

   ★ The `mzList` leaf was the only one with a real wrinkle, exactly as predicted:
   `mzList (q::qs) = seq (mzList qs) (mz q)` peels the HEAD and releases it LAST while the loop
   counts DOWN, so the two recursions consume opposite ends and `List.range_succ` does not line up.
   The fix was to give `mzList` a CLOSED FORM first — `eflat_mzList : eflat (mzList L) =
   L.reverse.map Sum.inr` — after which both sides peel the same end.

   ⚠ HONEST SCOPE: §15 welds the MIRROR, not `Circ.instantiate`d program text.  Nothing ties an
   instantiated call to a mirror at ∀ width (`instantiate` unrolls the loops), so that link remains
   `decide`-at-concrete-widths as in §4/§7.  What is ∀-width is the identification with the
   certified `EGate` object — which is the half the library's 40+ ∀-width theorems attach to.

   ★★ **THE TRANSPORT IS PARTLY DONE** — `Gidney2025/ForallCertificates.lean` (5 gates).
   `prog_tcount_forall` is a PROGRAM-LEVEL certificate at EVERY width: `14 · (bits + 1)`, with no
   hypothesis about a weld, a fragment, or a concrete width.  Compare `Instances.prog_tcount`,
   which says `= 56` at `bits = 3` only.  Nothing was proved twice: the weld (`weldF`) and the cost
   (`gidney_tcount`) are both ∀-width and the transport is generic.

   ⚠ **Why `Weld` forced a change of shape, and what it cost.**  `Weld` fixes ONE `env` for all
   configurations, but `Forall` §15 states its weld at `[("bits", bits), …]` — an env that VARIES
   with the width.  So `kProgX` pushes the width into the SYNTAX (`GExpr.lit` for `GExpr.var`),
   making the env `[]` for every config.  The price: with `.lit bits` the term contains a Nat
   VARIABLE, so `DecidableEq Circ` — which `mzPeep?` invokes — is stuck.  `Circ.mz` still lowers
   (via `toEGate_mz`), but `mzFragment (kProgX bits p) = true` is NOT `decide`-able at ∀ width,
   whereas `Instances.prog35_fragment` gets it free by substituting numerals first.

   THE ONE REMAINING STEP, and it is not a dead end: the other four transports each need
   `hfrag`.  `mzFragment = basisDefined && mzOnly && ctrlFree`; the first and third are structural
   recursions that never inspect a `GExpr` and reduce at ∀ width.  Only `mzOnly` is stuck, and only
   at `Circ.mz` nodes.  The ingredient EXISTS: `CircEGateBridge.mzOnly_mzPeepOf` proves
   `mzOnly (mzPeepOf q c) = true` without deciding anything, and `mz_eq_mzPeepOf` says `Circ.mz q`
   IS that peephole.  Every other `seq` in `kProgX` has a `forRange`/`CX` on the left, so
   `mzPeep?` returns `none` by CONSTRUCTOR MISMATCH with no equality test.  So a compositional
   `mzOnly (kProgX bits p) = true` is a structural induction over the five blocks — lemma at each
   `Circ.mz`, reduction everywhere else.  That single lemma makes all five certificates ∀-width.
   * `eflat (shiftEGate k e)` for the `embed`-wrapped call sites (`shiftEGate` is in
     `Shor/EGateShift.lean:30`; `shiftGate` already has `tcount_shiftGate` to reuse).

   — superseded, kept for the record —
   (a) `mzCells 0 3 W = eflat (mzList ((List.range W).map read_idx))`.  ⚠ The one with a real
       wrinkle: `mzList (q::qs) = seq (mzList qs) (mz q)` peels the HEAD and releases it LAST,
       while the loop counts DOWN, so the induction needs a shifted helper the way `revCells`
       did in §10 — do NOT expect `List.range_succ` to line up directly.
   (b) `pmpCells p flag W = eflat (.base (prepareMaskedP flag W p))` — ascending, same shape as
       `fcxCells_eq`, should be a five-line induction.
   (c) the five-block composition, then `Weld`, then relax `PreAt35` in `Instances.lean`.

   ★ Feasibility checked, no hidden blocker: the keystone BODY contains no `Circ.embed`, no
   `ctrl`, no `inv`, no `prim` — only `H` (erased) and a parameter-level `ite`. BUT every real CALL
   SITE in `Gidney2025Direct` wraps the split halves in `Circ.embed`, and NO lemma about
   `eflat (shiftEGate k e)` exists anywhere in the repo. That is the one genuinely missing
   primitive for reaching the call sites.

2. **The SHIPPED gadget.** `Instances` certifies `gidneyModAddRegMeasKeep`, the carry-keeping mirror
   the repo's `EGate` is welded to. `Gidney2025Direct` ships `gidneyModAddRegMeas`, which differs by
   the dropped carry pair (and now by the X-basis release). Certifying THAT needs either a second
   `EGate` object or a refinement between the two.
3. **Conjunct 4** (open C) — the bit-level `FunctionalCorrect` refinement.
4. **The GE2021 drift** `CircEGateRail` documents: `GE2021RunwayCertificate` has 46 theorems and
   ZERO Contract-vocabulary mentions, `GE2021QROMCertificate` 7 and zero. Not this paper's ticket,
   but it is the same gap this refactor closed for Gidney25.
