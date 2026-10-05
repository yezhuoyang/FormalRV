# PROOF_AUDIT — `FormalRV/QParam/`

**Date:** 2026-08-14. **Scope:** the 20 `.lean` modules in `FormalRV/QParam/` only.
**Method:** static reading of sources + LSP diagnostics on ONE module (`Elab.lean`). **No full build
was run and none is claimed.** Every number below is measured, with the command or the file:line
that produced it. Docstrings, headers and handoff notes were treated as claims, not facts — several
are refuted below.

**Measured size of the column:** 20 modules, 22,130 lines, **1,105** `theorem`/`lemma` declarations,
**1,029** `#verify_clean` gates.
> ⚠ First drift: `FormalRV/QParam.lean:11` and `FormalRV.lean:1751` both say **"915 gates"**. The
> actual count is 1,029. The aggregator's own census of itself is wrong by 114.

---

## Q1 — DO THE PROOFS FOLLOW THE UNIQUE PATH AND SPEC-DRIVEN DESIGN?

**Answer, as numbers:**

| Question | Number |
|---|---|
| `#verify_clean` gates that pass **today** | **0 of 1,029** |
| Declarations carrying a SPEC_NORM rule-7 obligation name | **60 of 1,105 (5.4%)** |
| SPECS.md obligations discharged by a named theorem | **29 of 85 (34%)** |
| Gadgets with a **complete** W/S/A/R/N set | **0 of 17** |
| Obligations that are canonical AND spec-driven AND still true | **25 of 85 (29%)** |
| Gates on a rail SPECS.md ACCEPTANCE forbids **by name** | **115 of 1,029 (11.2%)** |
| Exercise files using the declared RESOURCE entry point | **6 of 16** |

### The zero is the headline

`Elab.lean` — the Layer-1 module 19 of the 20 modules depend on — does not elaborate. LSP
diagnostics on that module alone (2026-08-14, single file, no full build):

- `Circ.call` gained a third field `(place : MapExpr)`; `Elab.lean:338` (`isGround`) and `:352`
  (`depth`) still match `.call _ _`. Both are therefore **`sorry`-valued definitions right now**.
- **13 of its 48 gates print `✗ verifier REJECTS … [sorryAx]`:** `elab_call`, `elab_call_unknown`,
  `depth_pos`, `depth_substE`, `elab_id_of_ground`, `isGround_unrollAsc`, `isGround_unrollHead`,
  `isGround_downFrom`, `isGround_unrollDown`, `isGround_reverse`, `ground_of_elab`, `elab_idem`,
  `elab_saturates`.

Consequence: every groundness and fuel-saturation guarantee in `CANONICAL.md` §A❷ is **currently
vacuous**, and `circUnitary?`'s default `fuel := depth c` is a `sorry`. `EmbedIsAMap.lean` (33 gates)
is the only module in the column that does not sit downstream of this.

### The 34% is the real spec answer

`SPECS.md` declares 17 gadget specs (A1…K1), each with five lines — 85 obligations. Under the
column's own rule-7 naming (`<gadget>_W/_S/_A/_R_count/_R_depth/_N`) exactly **60 theorems exist**,
covering **29 of the 85 obligations**. Per entry:

| Spec | W | S | A | R | N | discharged |
|---|---|---|---|---|---|---|
| A1 `skip` | — | ✓ | — | ✓ | — | 2/5 |
| A2 `seq` | — | ✓ | — | ✓ | — | 2/5 |
| A3 `X`/`CX`/`CCX` | — | ✓ | — | ✓ | — | 2/5 |
| B1 `hLayer` ★ the norm's own worked example | — | bundled | bundled | ✓ | — | **1/5** |
| B2 `rzLadder` | — | ✓ | bundled | ✓ | — | 2/5 |
| C1 `measure`+`cif` | — | ✓ | ✓ | ✓ | — | 3/5 |
| D1 `ctrl` | ✓ | ✓ | ✓ | ✓ | — | 4/5 — **all C2-dead** |
| D2 `embed`/`ite` | — | ✓ | ✓ | ✓ | ✓ | 4/5 |
| E1 loops | — | — | — | — | — | **0/5** |
| F1 `call` | — | — | — | — | — | **0/5** |
| F2 `inv` | — | — | — | — | — | **0/5** |
| F3 `prim` | declared PATH GAP | | | | | n/a |
| G1 nested | — | ✓ | ✓ | ✓ | — | 3/5 |
| H1 QFT | — | ✓ | ✓ | ✓* | — | 3/5 |
| I1 adder | — | ✓ | ✓ | ✓ | — | 3/5 |
| J1 ctrl modmul | — | — | — | — | — | **0/5** |
| K1 modexp | — | — | — | — | — | **0/5** |

- **`W` is discharged for 1 of 19 gadgets** (`ExD.ctrl_W:386`) and **`N` for 1** (`ExD.ite_N`).
  SPEC_NORM calls `W` "highest priority" and `N` "guards all of the above". Both are ~5% present.
- **`ExE`, `ExF`, `ExJK` contain ZERO rule-7 obligations** — three files, 209 theorems, 194 gates,
  covering the loop constructors, `call`/`inv`/`prim`, and the entire Shor arithmetic stage. They
  are large piles of true statements attached to no spec line: **FREE-STANDING**.
- **B1 is the norm's own worked example and it scores 1/5.** Its `S` and `A` exist only under
  rule-7-violating bundled names — `ExB.hLayer_A_and_space:786`, `ExB.hLayer_S_and_R:992`,
  `ExB.rzLadder_A_and_space:822` — which fold two categories into one theorem. SPEC_NORM §3 forbids
  exactly this ("`A` … mandatory, never folded"). The document's demonstration violates the
  document.
- **\*H1's `R_depth` is discharged by a theorem that REFUTES it.** `SPECS.md:174` says
  `depth: O(n)`. `ExH.qft_R_depth_closed:1286` proves `2 · depth = n(n+1)` — Θ(n²) — and
  `qft_R_depth_eq_gateCount:1276` proves depth *equals* the gate count, i.e. no parallelism at all.
  Under SPEC_NORM rule 8 a weakening is a spec change; here the spec was silently contradicted and
  the contradicting theorem was given the spec's name. This is honest proof work filed under a
  dishonest label.

### Off-rail, quantified

`SPECS.md:211-214` ACCEPTANCE forbids `denote`, `applyNat`, `dSem`, `runAt`, `toEGate`, `toGate`,
`toBaseCom!`, `nd_eval`, `flatC`, `denoteU` **by name**. Two files are built on forbidden rails:

1. **`Ex2_AdderCorrect.lean` — all 8 gates — OFF-RAIL (`Circ.toGate?` + `Gate.applyNat`).**
   `adder_program_correct:98`, `_preserves_read:109`, `_restores_carry:120`, `_verified:131`,
   `adderGate_eq:84`, `adderProgram_lowering_succeeds:77`. The headline never reaches `toBaseCom`,
   `c_eval` or `uc_eval`; it stops at the Gate IR and states its conclusion about
   `Gate.applyNat g (cuccaro_input_F …)`. It is **superseded but not retired**: `ExI.adder_S:464` /
   `ExI.adder_A:480` prove the same Cuccaro adder canonically on `circUnitary?`, and
   `FormalRV/QParam.lean` imports **both**. One gadget, two S/A proofs, two rails, no theorem relating
   them — SPEC_NORM rule 4 violated inside the aggregator.

2. **`Ex3_MeasUncompute.lean` — 107 gates, 29 `nd_eval` sites — OFF-RAIL, and the governing
   documents contradict each other three ways.** `CANONICAL.md:540` says "`nd_eval` **is
   allowed**"; `SPECS.md:213` lists `nd_eval` as forbidden; `ExC_MeasCif.lean:27` says "this suite
   FORBIDS" it — and `ExC_MeasCif.lean:60` **imports Ex3**. SPEC_NORM rule 6 ("the spec file for
   that concern wins") makes `SPECS.md` authoritative, so by the column's own tie-breaker
   `CANONICAL.md` is wrong and Ex3 is off-rail.

**Licensed, do not re-flag:** `Ex4_CtrlInvEmbed.lean:88-136`, `:218` name `Circ.toGate` /
`Circ.applyNat` *inside refutation theorems*; refuting a live rail requires naming it. `ExD`'s 51
and `ExA`/`ExI`'s `Gate.applyNat` uses are target-side bridge facts, not the claim's rail.

### The resource path is bypassed in 10 of 16 exercises

`CANONICAL.md` §D declares `Lang.circCostSym?` / `Lang.circCost?` (`Unitary.lean:723`, `:744`, fuel
default **0**) the RESOURCE entry points, precisely so loops are not unrolled and the ∀-parametricity
survives. Measured use:

```
ExA 6   ExC 4   ExE 13  ExF 1     ← use the entry point
ExB 0   ExD 0   ExG 0   ExH 0   ExI 0   ExJK 0   ← go direct to Circ.cost? / costN?
```

`ExH.qft_R_count:772` is the sharpest case: it states the R-count on `Circ.cost?` applied to
`elabAt … (f+5)` — it **elaborates first**, feeding the correctness arrow into the resource claim.
The claim survives because `n` stays symbolic, but it is the wrong arrow and the column's own entry
point exists to prevent it.

### `depth` was closed FOUR times, in parallel, with no bridge

`CANONICAL.md:432` still records `| **depth** | **does not exist** | PATH GAP — M7 |`. It exists
four times, in four sibling files, as four different functions with four different schedulers:

- `ExA.circDepth?` (`ExA_Reversible.lean:661`)
- `ExB.gateDepth` (`ExB_HPhase.lean:362`)
- `ExE.circLayerDepth` (`ExE_Loops.lean:1124`)
- `ExH.circDepth` (`ExH_QFT.lean:965`)

**No theorem in the column relates any two of them.** The column's own scratch file said so and
proved it by failure. That file (`FormalRV/QParam/CertifyProbe.lean`) has since been DELETED as
audit scratch that asserted nothing; the record it carried is preserved verbatim here:

```lean
-- ExA vs ExB: both are ASAP over the SHIPPED `Layering.opSupports`.  NOT definitionally equal,
-- and NO theorem in the suite relates them.  (`rfl` here fails — kept as a comment …)
-- example (env aenv c) : ExA.circDepth? env aenv c = ExB.gateDepth env aenv c := by rfl
```

This is the sixteen-semantics failure `NORM.md` exists to prevent, reproduced inside the directory
that defines the norm — and invisible to `scripts/checks/check_semantics_rails.py` because all four return
`Nat`/`Option Nat` rather than a state type. Twelve `_R_depth` obligations across the column are
stated on one of these four private functions; none is on the canonical resource arm.

### One thing that is clean, in one line

`SignedBasisAction` and `CircuitCert` — the signed-basis-permutation rail that cannot certify any
program containing a Hadamard — **appear nowhere in `FormalRV/QParam/`** (grep: zero hits). That
contamination did not spread here.

---

## Q2 — ARE THE PROOFS OUT OF DATE?

Yes. Three objects moved under them. Ordered by urgency.

### NOW FALSE — the statement is no longer true of the current objects (11)

The `.ctrl` arm of `Circ.toBaseCom` was rewired (`GateLangLower.lean:139-141`) from
`toGate? + Gate.ctrlBy` to:

```lean
| .ctrl q b, env, off =>
    match b.toBaseCom aenv dim env off with
    | some bc => Com.control? (off + q.eval env aenv) bc
    | none    => none
```

`Com.control?` (`Core/ControlCompile.lean:274`) is per-`embedU`-leaf `BaseUCom.control`, guarded by
`c ∉ u.support`, `cskip ↦ cskip`, `meas ↦ none`. It succeeds on **composite** bodies — `seq`,
`embed`, `ite`, loops, nested `ctrl` — and on `CCX`, because `Circ.CCX` lowers to an `embedU` of the
Toffoli tree (`GateLangLower.lean:74`) and `BaseUCom.control` is total on `{R, CNOT}`. Every
refusal theorem below therefore has a witness against it.

| # | Theorem | file:line | why false |
|---|---|---|---|
| 1 | `ExJK.toBaseCom_ctrl_general` | `ExJK_ModExp.lean:623` | states the retired arm; proved `cases b <;> first \| rfl \| …`, which is why it silently tracked the old definition |
| 2 | `ExJK.toBaseCom_ctrl_eq_none` | `:643` | `∀ b, hasToffoli b → lowering = none`. The body lowers; `Com.control?` succeeds at any control outside the body's leaf supports. Was true **only by refusal**; now a false universal. Gated at `:1107` |
| 3 | `ExJK.ctrlCell_toBaseCom_eq_none` | `:663` | direct consumer of #2. Gated `:1108` |
| 4 | `ExJK.modExpStage_toBaseCom_eq_none` | `:693` | the whole modexp stage. Gated `:1109` |
| 5 | `ExJK.ctrl_majCell_toBaseCom_eq_none` | `:1012` | the file's own **non-vacuity witness** ("the blocker bites on a real gadget"). Body `CX c b ⨾ CX c a ⨾ CCX a b c` at literal wires, ∀ q — instantiate q outside `{a,b,c}` and it lowers. Gated `:1123` |
| 6 | `ExD.toBaseCom_ctrl_general` | `ExD_CtrlEmbedIte.lean:560` | two witnesses. At `b := .X t`: RHS is `embedU (CNOT (off+c) (off+t))`, actual value is `embedU (controlled_R … π 0 π)`, the six-gate ABC term (`Core/UnitaryOps.lean:993`). At `b := .CCX a b c` with its `toGate? = some (Gate.CCX …)` hypothesis satisfied: RHS is `none` (Gate has no 3-control arm), actual value is `some` |
| 7 | `Ex4.toBaseCom_ctrl_ctrl_Rz_refuses` | `Ex4_CtrlInvEmbed.lean:174` | inner node takes the controlled-phase arm ⇒ `some`; outer `control?` succeeds when `q ∉ {r,t}`. `:= rfl`. Gated `:1005` |
| 8 | `Ex4.toBaseCom_ctrl_embed_Rz_refuses` | `:180` | `embed` under control is exactly what the new arm recurses through. Gated `:1006` |
| 9 | `Ex4.toBaseCom_ctrl_seq_Rz_refuses` | `:186` | a controlled QFT rung now lowers to a `Com.useq` of two compiled leaves. Gated `:1007` |
| 10 | `Ex4.toBaseCom_ctrl_X_lowers` | `:193` | the **positive control** for #7–#9. RHS is the bare `Gate.CX`; actual value is `embedU (control (off+q) (X (off+t)))` — the ABC term — and `none` when `q = t`. Gated `:1008` |
| 11 | `Lang.elab_call` | `Elab.lean:200` | **C1, and false even after the arity repair.** `Circ.instantiate`'s `.call` arm is now `if m.isId then body else (Circ.place m body).getD (.call n args m)` (`GateLang.lean:1528`). The theorem states the unconditional inline. False at every non-identity `place`. This is the Layer-1 rule `CANONICAL.md` §A cites by line as the justification for arrow ❶ |

> ⚠ **Rows 7–10 are the worst kind of stale.** They were `Ex4` §A.4's headline defect — "the special
> arm is one node deep, a syntactic patch, not a rule". **The defect was repaired.** The four
> theorems recording it are now four false statements sitting behind `#verify_clean` gates, and the
> only reason nobody noticed is that the column has not compiled since.

> ⚠ **A `.getD` vacuity generator was added to the elaborator itself.** `GateLang.lean:1528`'s
> `(Circ.place m body).getD (.call n args m)` means that when `Circ.place` refuses — a `.prim` body,
> a `table` map on a non-closed index — **elaboration silently returns the un-inlined call** instead
> of failing. `CANONICAL.md` §F's guard grep is `\.getD (Com\.cskip|Gate\.I|\.I)`; it does not match
> this. The column's own anti-vacuity checker is blind to the newest instance of the pattern it
> exists to catch.

### BROKEN — will not compile, but the claim plausibly survives

- **`Elab.lean` — 13 gates, `sorryAx`** (list in Q1). `isGround` and `depth` are the two broken
  *definitions*; everything else here is collateral. Repairing two match arms fixes all 13.
- **C1 arity breaks, 15 of 20 files.** `.call` matched at two arguments at, among others:
  `Elab.lean:338, 352, 367, 442, 500, 543, 637`; `Unitary.lean:509, 587, 605, 666, 848, 862`;
  `Ex4:546, 785, 826, 889, 938`; `Ex5:435, 791`; `ExD:625, 1254`;
  `ExF:337, 605, 621, 937, 1056, 1144`; `ExI:165, 427`; `ExJK:522, 794`; `ExE:1131, 1134`;
  `ExA:1018, 1026`; `Ex2_Adder` (~20 term sites); `Ex2_AdderCorrect:64`.
  Mechanical; the claims survive.
- **`ExD`'s entire D1 column — the file's own header table marks it "PROVED".** `ctrl_S:731`,
  `ctrl_S_matrix:787`, `ctrl_S_inhabited:835`, `ctrl_S_density:849`, `ctrl_A:885`,
  `toBaseCom_acts_as_gate:580`, `circUnitary?_acts_as_gate:701`. All route through the now-false
  `:560`. The *semantic* content may well survive — the ABC-compiled control has the same matrix
  action — but every proof is dead, and `ctrl_S`'s hypothesis `Gate.ctrlBy (c.eval …) gb = some g`
  is now a condition on a function `toBaseCom` no longer calls. **Not merely broken: mis-specified.**
  `ExD`'s header (lines 15-19, 552-554) still asserts the retired arm as fact.
- **`ExJK`'s resource half is still TRUE while its correctness half is now false.**
  `costN?`/`xCtrlCost` (`GateLang.lean:1414-1418`, `:1449-1453`) were not touched, so
  `costN?_eq_none_of_hasToffoli:789`, `cost?_ctrlCell_eq_none:824` and
  `ctrl_majCell_cost_eq_none:1017` still hold. **The repo therefore now proves that the same
  controlled Cuccaro cell HAS a meaning and HAS NO cost.** That asymmetry is a live defect in the
  resource arm, not a curiosity.

### VACUOUS-BEFORE — the rewiring gave them content (good news, but it is not free)

Under the OLD arm `Circ.toGate?` returned `none` at seven of eighteen constructors
(`H | Rz | measure | cif | call | prim | inv`), so `toBaseCom (.ctrl q (.H t))` was `none` and every
`.ctrl` sub-case over those seven was discharged as `none = none`.

- **The whole `ExJK` blocker narrative.** The file's header (lines 11-28) declares: *"J1's `S` is not
  provable on the canonical path as that path exists today … the frozen Shor program's entire
  arithmetic stage has neither a meaning nor a gate count on the canonical path."* **Half of that is
  now false.** The repair the header itself specifies at lines 36-46 ("lower the body, extract,
  control it on the target") **was made**, in a stronger per-leaf form. `FormalRV/QParamSpec/Shor.lean:45`
  cites `modExpStage_toBaseCom_eq_none` as the Shor blocker; that citation is now dead.
- **D1's `ctrl_S` was a spec for a three-gate fragment presenting as the `ctrl` constructor's spec.**
  `Gate.ctrlBy` succeeds only on Gate terms over `{I, X, CX, seq}` — no `H`, no `Rz`, no `CCX`, no
  measurement, no loop. So D1's `S` covered ~3 of 18 constructors. The new arm covers `CCX`, `seq`,
  `embed`, `ite`, all three loops and nested `ctrl`. **The spec is now far weaker than the path**,
  which under SPEC_NORM rule 8 is a spec change that must be made deliberately.
- **A soundness gain nobody recorded.** The new general arm refuses when `c ∈ u.support`, so
  `toBaseCom (.ctrl q (.X q)) = none`. That closes `Ex4` §A.5's defect (`toGate?` emitting the
  non-injective self-controlled `Gate.CX q q`, `Ex4:208`, `:214`) **on the canonical lowering** — and
  no theorem in the column says so. Note the asymmetry: the controlled-**phase** arm
  (`GateLangLower.lean:105-114`) has **no such guard**, so two arms of one function now run opposite
  disciplines.

### DRIFTED — statement fine, citations/docstrings/line numbers wrong

- **`GateLangLower.lean:134-135` cites two things that do not exist.** `FormalRV/QParam/CtrlRewire.lean`
  (claimed home of the projector formula for the compiled term) is **absent from the tree**, and
  `FormalRV.QParam.ExD.ctrl_rewire_regression` (the named regression test) **does not exist** —
  repo-wide grep hits only the comment itself. **The new `.ctrl` arm is asserted-correct via two
  dangling citations.** The only adequacy in the tree is at `BaseUCom`, one level below `Circ`.
- **`CANONICAL.md` is wrong in eight places.** §0.1/§0.2.1/§A❸/§E: "`toBaseCom` calls `toGate?` …
  inside the general `.ctrl` arm (GateLangLower.lean:113)" — false since the rewire, and this is the
  *sole* justification for `toGate?`'s CANONICAL-HELPER allowlist tag, which is now unearned.
  §A❸/§G-M6: the `lowerReady`/`ctrlRz` analysis is written against the retired arm. §D/§G-M7:
  "depth does not exist" — it exists four times. §G-M6: `circUnitary?_isSome_of_source'` landed at
  `Unitary.lean:702`. §G-M10: "nothing outside `FormalRV/QParam` imports any Lang module, while
  `FormalRV.lean` imports none of them" — fixed (`FormalRV.lean:1756`; plus
  `FormalRV/QParamSpec/{DJ,MeasAdder,Norm}.lean`). §F: "`nd_eval` is allowed" contradicts `SPECS.md`.
  §F's `.getD` grep misses `GateLang.lean:1528`. §0.4.3 says "41 allowlisted, budget still 42" while
  §E of the same file says "39 entries, `ALLOWLIST_BUDGET = 39`" — **self-contradictory**; the file
  `SEMANTICS_ALLOWLIST.txt` actually has **39** entries. §B's proposed `elabG` does not exist (grep
  in `Lang/` hits only `CANONICAL.md`), so gaps M2/M3 are open and `isGround`, the function they are
  about, is currently a `sorry`.
- **`NORM.md` §1** — "`Circ.toGate?` is NOT a rival: `toBaseCom` calls it internally for the `.ctrl`
  arm (GateLangLower.lean:112-118)" — false since the rewire.
- **Same name, contradictory statements, same directory.** `toBaseCom_ctrl_general` exists three
  times: `EmbedIsAMap.lean:535` (the **new** `Com.control?` arm — correct), `ExD:560` (old arm),
  `ExJK:623` (old arm). All three `#verify_clean`-gated. A reader grepping the name gets two
  incompatible characterisations of one function arm.
- **Gate census drift:** `Lang.lean:11` / `FormalRV.lean:1751` say 915 gates; there are 1,029.
- **`EmbedIsAMap.lean` is the only fully C1- and C2-current file in the column** (3-arg `.call`;
  `:535` states the new arm) — and it is the **only** Ex-tier file missing
  `set_option autoImplicit false` / `relaxedAutoImplicit false`, which `CANONICAL.md` §F calls
  non-negotiable. It is also FREE-STANDING: a migration lemma tied to no `SPECS.md` line.

### STALE-C3 — none

The Gidney measured-release cells (`measANDNRelease`, `zBasisReleaseOLD`) are referenced nowhere in
`FormalRV/QParam/`. This column is clean on that axis.

---

## REPAIR ORDER — cheapest first

1. **Fix two match arms in `Elab.lean`** (`:338` `isGround`, `:352` `depth`): add the `MapExpr`
   field. **Unlocks:** `isGround` and `depth` stop being `sorry`; 11 of the 13 rejecting gates come
   back; `circUnitary?`'s default fuel stops being a `sorry`. Half a day. **Do this before anything
   else — nothing in the column is checkable until it lands.**
2. **Restate `elab_call` (`Elab.lean:200`) against the real `.call` arm**, and give
   `Circ.place`-refusal its own theorem so the `.getD` fallback is *stated* rather than silent.
   **Unlocks:** arrow ❶ of `CANONICAL.md` §A is justified again; the new elaborator vacuity becomes
   visible. Add the missing case to `CANONICAL.md` §F's `.getD` grep in the same commit.
3. **Sweep the remaining C1 arity sites** (15 files, ~45 sites, mechanical). **Unlocks:** the column
   compiles; the 1,029 gates become meaningful for the first time since the refactor.
4. **Delete or restate the 10 C2-false theorems.** `Ex4:174/180/186/193` become success theorems
   under an explicit `W` hypothesis (`control ∉ support` — at abstract args the control can alias the
   target, so plain `isSome` is *not* provable). `ExJK:623/643/663/693/1012` should be **deleted**,
   not weakened: the blocker they document is gone. `ExD:560` should be replaced by a re-export of
   `EmbedIsAMap.lean:535`, killing the three-way name collision. **Unlocks:** J1 and K1 become
   provable at all — the largest single spec gain available in this column.
5. **Write the two dangling citations or delete them** (`GateLangLower.lean:134-135`). A rewired
   lowering arm with no adequacy theorem and a comment pointing at a non-existent file is the exact
   shape this project has been burned by. **Unlocks:** the new `.ctrl` arm stops being asserted.
6. **Reconcile `nd_eval`**: `CANONICAL.md:540` vs `SPECS.md:213` vs `ExC:27`. Under SPEC_NORM rule 6
   `SPECS.md` wins ⇒ either retire `Ex3` (107 gates) or amend `SPECS.md` deliberately and record why.
7. **Retire `Ex2_AdderCorrect`** (8 gates) in favour of `ExI.adder_S`/`adder_A`, or prove the bridge
   between them. Two S/A proofs on two rails for one gadget, both imported by the aggregator.
8. **Pick one depth function.** Prove three bridge theorems or delete three functions. Then correct
   `CANONICAL.md:432` — the M7 gap is closed four times over and the doc still calls it open.
9. **Fix the `_R_depth` label on H1** — either amend `SPECS.md:174` to Θ(n²) with the reason, or
   rename the theorems. Right now a refutation carries the spec's name.
10. **Close `W` and `N`.** 1 of 19 gadgets has each. This is the largest *honest* gap and the most
    expensive; everything above is cheaper and should land first.

---

## BLAST RADIUS — if we enforced "canonical path only" tomorrow

**Stops being proved immediately:**

- **`Ex3_MeasUncompute` — 107 gates, the single largest block in the column** (10% of all gates).
  Its branch-enumerating claims have no canonical replacement: `nd_eval` is the only
  branch-enumerating relation in the tree, and `CANONICAL.md:657-660` records that the bridge
  `c_eval_of_nd_eval` **does not exist**. `ExC_MeasCif` argues the `c_eval` route is *stronger* for
  its gadget — but `ExC` imports `Ex3` and does not replace it.
- **`Ex2_AdderCorrect` — 8 gates.** No loss: `ExI.adder_S`/`adder_A` already cover it canonically.
- **12 `_R_depth` obligations across ExA/ExB/ExD/ExG/ExH.** No depth analysis in this column is on
  the canonical resource arm; `Circ.costSym`/`costSymN` have no depth notion. Enforcement deletes
  every parallelism claim the column makes, including B1's "depth 1 by disjointness" — the norm's
  own worked example — and H1's Θ(n²) refutation.
- **~10 exercise files' resource claims** would have to be re-routed from `Circ.cost?`/`costN?`
  through `circCostSym?`. Mechanical but not free; `ExF` alone has 131 raw sites.

**Would NOT be lost:** `circUnitary?_sound` (`Unitary.lean:314`), `circCostSym?_sound` (`:737`),
`ExH.qft_S_entry/_total/_density` (`:490/:516/:530` — the strongest work in the column; the QFT uses
only the controlled-phase arm, which the rewire did not touch), `ExI.adder_S/_A`,
`ExG.nested_S/_A_program`, `ExC.uncompute_S/_A`, `ExB.hLayer_R_count/_A_and_space`,
`ExD.embed_*`/`ite_*`, `EmbedIsAMap`. That is roughly **550 of 1,029 gates** — a bit over half.

---

## BLUNT VERDICT

**No.** The proofs do not currently follow the unique path and spec-driven design, and the column is
not merely out of date — **it is unverifiable as it stands**: 0 of 1,029 gates pass, because the
Layer-1 module every other module depends on has two `sorry`-valued definitions. On top of that,
**11 theorems are now false**, ten of them because the defect they documented was *fixed* — the
worst failure mode available, since a repaired object left four `#verify_clean`-gated refutations
asserting the opposite of the truth, and the green signal that would have caught it has been absent
for a day.

This is nonetheless **the best-disciplined proof column in the tree**, and the discipline is why the
audit is this precise: the norms exist, the gates exist, the four-way semantic split was
documented rather than hidden, and the canonical spine (`circUnitary?_sound`,
`circCostSym?_sound`, `qft_S_*`, `adder_S/A`, `nested_S/A`, `uncompute_S/A`) is real, ∀-parametric,
and consumes the circuit. The problem is coverage and currency, not competence: **34% of the
declared obligations have a theorem, 0 of 17 gadgets have a complete spec, `W` and `N` are ~5%
present, and the two documents that define the norm are each self-contradictory.** Fix items 1–3 and
the column becomes checkable again in under a week; items 4–5 are what stop it from lying.
