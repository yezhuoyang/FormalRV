# FRAMES.md — the canonical index/marginal frame inventory

**Owner artefact for ITEMS 3 + 5 (frame discipline).**  Companion Lean file:
`FormalRV/Descent/FrameDiscipline.lean`.

---

## §0. Why this document exists

The worst defect of this effort — the swap-free inverse QFT — survived **1410 gates** because every
stage theorem was **true in its own frame**.  Pairwise correct, jointly inconsistent.  There was no
single place that said which frame each spelling lives in, so a composition that crossed a frame
boundary silently changed the meaning of the index without changing the type.

There were **four** spellings of one idea (`jointIdx`, `kron_vec_combine`, `revPerm`/`revFin`, and
`phaseMarg`'s low-bit convention versus `prob_partial_meas`'s high-bit convention), and **every
subsystem boundary cost a translation lemma** that was discovered late, one at a time, by whoever
hit it.

This file is the inventory.  The rule it enforces:

> **FRAME DISCIPLINE.**  A new object must declare its frame *here* before it is composed with
> anything.  A composition across a boundary must cite the ONE canonical translation lemma named
> here.  If the boundary has no canonical lemma, that is a **gap**, listed in §5 — not something to
> route around with a local `simp`.

`FrameDiscipline.lean` turns each row of §3 into a **decidable per-stage `#guard`**, so a frame
mismatch fails **at the stage that introduced it**, not 1400 gates later.

---

## §1. The two elementary frames

Both are about the same question: *which bit of the index does wire `i` own?*

| frame | wire `i` ↔ index bit | canonical reader | file:line |
|---|---|---|---|
| **LSB** (rotation IR / `Gate` IR / PPM) | bit `i` | `GateDictionary.lsbIdx n f` | `FormalRV/Descent/GateDictionary.lean:46` |
| **MSB** (SQIR / `uc_eval` / `f_to_vec`) | bit `n−1−i` | `Framework.funbool_to_nat n f` | `FormalRV/Core/QuantumLib.lean:34` |

* `funbool_to_nat`'s own docstring is the authority for MSB: *"`f 0` is the MSB"*.
* `lsbIdx n f = bitReverseVal n (funbool_to_nat n f)` — it is DEFINED through the MSB reader, which
  is why `bitReverseVal_involutive` applies directly.
* `bitReverseVal n e` (`FormalRV/Arithmetic/BitReverseVal.lean:39`) is the frame change itself:
  bit `a` of `bitReverseVal n e` is bit `n−1−a` of `e`.

**THE ONE CANONICAL TRANSLATION, LSB ↔ MSB:**

| boundary | lemma | file:line |
|---|---|---|
| index level | `GateDictionary.bitReverseVal_lsbIdx : bitReverseVal n (lsbIdx n f) = funbool_to_nat n f` | `GateDictionary.lean:57` |
| **operator level (★ the load-bearing one)** | `GateDictionary.uc_eval_toUCom_eq_revPerm_conj : uc_eval (Gate.toUCom n g) = revPerm n * applyMat n g * revPerm n` | `GateDictionary.lean:98` |

⚠ The conjugation is **not cosmetic**: `Dictionary.dictionary_needs_conjugation`
(`DictionaryLeg.lean:324`) proves the unconjugated equation is FALSE.  The first audit of this effort identified this single equation as
the reason no lower-stack theorem could compose with any upper-stack theorem.

The bit-reversal permutation has three spellings, all in `FormalRV/Descent/`:

| spelling | type | file:line |
|---|---|---|
| `Dictionary.revFin n` | `Fin (2^n) → Fin (2^n)` | `DictionaryLeg.lean:116` |
| `Dictionary.revPerm n` | `Square n` (matrix) | `DictionaryLeg.lean:136` |
| `RealDictionary.revPermPerm n` | `List Nat` | `RealDictionary.lean:122` |

`revFin`/`revPerm` are joined by `revPerm_apply` (`DictionaryLeg.lean:139`) and act on vectors by
`PhaseMargExchange.revPerm_mulVec` (`PhaseMargExchange.lean:67`).  `revPermPerm` is joined to the
compiled SWAP cascade only by `by decide` at `n ≤ 4` (`RealDictionary.lean:128–139`); the ∀-`n`
statement is `ExactQFTFull.applyMat_bitRevG_eq_revPerm` (`ExactQFTFull.lean:364`), which is the one
to cite.

---

## §2. The two block frames

A different question: *when a register splits, which half does the composite index put on top?*

| frame | meaning | canonical spelling | file:line |
|---|---|---|---|
| **HIGH block** | first factor owns the high bits: `i = j·2^b + k` | `Framework.kron_vec_combine j k` | `FormalRV/Core/QuantumLib.lean:229` |
| projections | `kron_vec_high i = i / 2^b`, `kron_vec_low i = i % 2^b` | | `QuantumLib.lean:187`, `:194` |
| **operator form** | `kronSq A B`'s FIRST factor is the HIGH block | `Shor.ShiftBaseCom.kronSq` | `FormalRV/Shor/ShiftBaseCom.lean:41` (`kronSq_apply` at `:45`) |

⚠ The orientation is **not symmetric**.  `WidthTransport.naive_pad_high_is_false`
(`WidthTransport.lean:537`) is the repo's matrix-level proof that swapping the two blocks is
genuinely wrong, and `KronRebracket.high_block_pad_right` (`KronRebracket.lean:215`) records that
padding on the RIGHT widens the LOW block (the fused high divisor is `2^(r+s)`, not `2^r`).

**Round trip:** `BitRevCancel.combine_high_low` (`BitRevCancel.lean:81`); as a genuine `Equiv`,
`HighMargFiber.splitEquiv` (`HighMargFiber.lean:55`) — *not* a cast.

---

## §3. THE INVENTORY — every index/marginal spelling in the pipeline

Read this as: *stage → what frame it is in → the ONE lemma to cite when leaving it.*

### 3.1 Operator / index spellings

| # | spelling | file:line | frame | canonical translation out | file:line |
|---|---|---|---|---|---|
| A1 | `Gate.applyNat` | `FormalRV/Arithmetic/Correctness.lean:190` | **LSB**, wire `i` = bit `i` | — (`applyMat` is its matrix form) | |
| A2 | `PauliRotation.applyMat n g` | `PauliRotation/Semantics/BasisAction.lean:232` | **LSB** | `uc_eval_toUCom_eq_revPerm_conj` | `GateDictionary.lean:98` |
| A3 | `Framework.uc_eval` / `f_to_vec` | `Core/QuantumLib.lean:78` | **MSB** | same lemma, read right-to-left | `GateDictionary.lean:98` |
| A4 | `RotN.denoteSeq n rs` | `Descent/RotN.lean:138` | **LSB**, acts on the LOW `m` index bits | `WidthTransport.denoteSeq_width_transport` | `WidthTransport.lean:343` |
| A5 | `kronSq A (1 : Square r)` | `Shor/ShiftBaseCom.lean:41` | **HIGH block** = first factor | `denoteSeq_width_transport` (the SAME lemma: `revPerm` conjugation is exactly what exchanges A4's low bits for A5's high bits) | `WidthTransport.lean:343` |
| A6 | `WidthTransport.bitRevResidual m r` | `WidthTransport.lean:398` | the surviving frame change, `kronSq (revPerm m) 1` | `BitRevCancel.bitRevResidual_mulVec` / `highMarg_bitRevResidual` | `BitRevCancel.lean:92`, `:173` |
| A7 | width rebracket `(m+r)+s` vs `m+(r+s)` | — | value-preserving | `KronRebracket.wcast` / `scast` / `kronSq_assoc` | `KronRebracket.lean:110`, `:127`, `:170` |
| A8 | rotation-list ORDER | `RotN.denoteSeq_append` | first element applied FIRST ⇒ **rightmost in the matrix product** | `denoteSeq_append` | `RotN.lean:162` |

### 3.2 Marginal spellings — the four-way collision

| # | functional | file:line | measured register lives in | canonical translation | file:line |
|---|---|---|---|---|---|
| M1 | `PPMSuccess.phaseMarg m w v` | `PPMSuccess.lean:334` | the **LOW** `m` bits (`j % 2^m`) | `PhaseMargExchange.phaseMarg_revPerm` | `PhaseMargExchange.lean:103` |
| M2 | `BitRevCancel.highMarg m r w v` | `BitRevCancel.lean:136` | the **HIGH** `m` bits (`kron_vec_high`) | `BornBitRevCancel.prob_partial_meas_eq_highMarg` | `BornBitRevCancel.lean:87` |
| M3 | `SQIRPort.prob_partial_meas` | `Shor/…/QuantumPrimitives.lean:113` | the **HIGH** bits (`i = x·k + y`, its own docstring) | same, read right-to-left | `BornBitRevCancel.lean:87` |
| M4 | `ApproxTransfer.jointIdx h x y` | `Shor/ApproxTransfer.lean:67` | `x·(full/m) + y` — same index as M2's `kron_vec_combine`, different spelling of the divisor | `BornBitRevCancel.jointIdx_eq_combine` | `BornBitRevCancel.lean:78` |

The two-hop chain, which is the *only* legal route between M1 and M3:

```
phaseMarg  --phaseMarg_revPerm-->  highMarg  --prob_partial_meas_eq_highMarg-->  prob_partial_meas
   (M1)      PhaseMargExchange:103    (M2)         BornBitRevCancel:87              (M3)
```

fused into one statement by
`PhaseMargExchange.phaseMarg_revPerm_eq_prob_partial_meas` (`PhaseMargExchange.lean:130`).

**⚠ There is NO direct M1 ↔ M2/M3 lemma and there cannot be one** — the two functionals genuinely
differ.  `FrameDiscipline.phaseMarg_ne_highMarg` and `phaseMarg_ne_prob_partial_meas` prove that as
theorems, at `m = r = 2`, so nobody spends time looking for the lemma that does not exist.  This is
the "same cardinality, different band" trap: at `m = r = 2, w = 1` the LOW fiber is `{1,5,9,13}` and
the HIGH fiber is `{4,5,6,7}` — **both of size 4**.  A cardinality check passes on the wrong band.

Supporting index identities (the mathematics behind M1 ↔ M2):

| identity | statement | file:line |
|---|---|---|
| `WidthTransport.bitReverseVal_mod_pow` | `bitReverseVal (m+r) I % 2^m = bitReverseVal m (I / 2^r)` — LOW block of the reversal = reversal of the HIGH block | `WidthTransport.lean:164` |
| `WidthTransport.bitReverseVal_div_pow` | `bitReverseVal (m+r) I / 2^m = bitReverseVal r (I % 2^r)` | `WidthTransport.lean:180` |
| `PhaseMargExchange.revFin_mod_eq_iff` | the same, as the `Fin`-level index condition | `PhaseMargExchange.lean:79` |
| `HighMargFiber.highMarg_eq_fiber` | `highMarg` as a plain fiber sum over the unmeasured register | `HighMargFiber.lean:92` |
| `HighMargFiber.sum_split` / `sum_fiber_high` | the split, and the high-block indicator collapse | `HighMargFiber.lean:62`, `:74` |
| **`FrameDiscipline.phaseMarg_eq_fiber_low`** | **NEW** — the LOW-block fiber sum, the missing analogue of `highMarg_eq_fiber` | `FrameDiscipline.lean` §3 |

### 3.3 Classical readout spellings (the PPM outcome slots)

| # | spelling | file:line | frame | canonical translation |
|---|---|---|---|---|
| R1 | `PPMSuccess.sweepReadLSB ω s m` | `PPMSuccess.lean:201` | **LSB**: slot `s+i` carries weight `2^i` | `sweepReadLSB_testBit` (`:224`); **NEW** `FrameDiscipline.sweepReadLSB_eq_lsbIdx` ties it to the Gate-IR reader A1/A2 |
| R2 | `PPMSuccess.ppmReadout ω s m` | `PPMSuccess.lean:256` | **MSB**: wire `0` carries the TOP bit; `= bitReverseVal m ∘ sweepReadLSB` | `ppmReadout_testBit` (`:264`); **NEW** `FrameDiscipline.ppmReadout_eq_funbool_to_nat` ties it to the SQIR reader A3 |
| R3 | `SQIRPort.revIndex m j = m − 1 − j` | `Shor/…/QuantumPrimitives.lean:169` | the oracle-family reversal that makes MSB-first QPE consume an LSB-first family | **NEW** `FrameDiscipline.ppmReadout_testBit_revIndex` — was **prose only** (`PPMSuccess.lean:84`) |
| R4 | `SQIRPort.r_found o m r a N` | `Shor/…/ContinuedFractionBridgeAndOrderFinding.lean:162` | scores the outcome `o/2^m` — a continued-fraction test, **NOT bit-reversal invariant** | none possible; it is the reason R2's convention is a real choice and not bookkeeping |
| R5 | slot binding: `progDenote` peels at absolute index `outs.length` | `PauliRotation/Compiler/ToPPM/Lowering.lean:67` | slot frame, not an index frame | `MeasureStage.measurePhasePPM_denote_basis_exact` (`MeasureStage.lean:313`) |

---

## §4. Consumers, in frame order (where the boundaries actually are)

```
 Gate IR (LSB)  ──uc_eval_toUCom_eq_revPerm_conj──▶  SQIR (MSB)
   A1 A2                  GateDictionary:98              A3
     │                                                    │
     │ gateRots / ofRot                                    │ QFTinv, npar_H, controlled_powers
     ▼                                                     ▼
 RotN denoteSeq (LSB, low-m) ──denoteSeq_width_transport──▶ kronSq _ 1 (HIGH block)
   A4                            WidthTransport:343          A5
     │                                                        │
     │ (m+r)+s ──wcast/scast/kronSq_assoc──▶ m+(r+s)   A7      │
     ▼                                                        ▼
 phaseMarg (LOW)  ──phaseMarg_revPerm──▶ highMarg (HIGH) ──prob_partial_meas_eq_highMarg──▶ prob_partial_meas (HIGH)
   M1                PhaseMargExchange:103   M2                   BornBitRevCancel:87            M3 / M4
     ▲                                                                                            │
     │ sweepReadLSB (LSB) ──bitReverseVal──▶ ppmReadout (MSB) ──revIndex──▶ oracle family order    ▼
        R1                                     R2                  R3                          r_found  R4
```

Composites already available across two boundaries at once:
`KronRebracket.phaseMarg_revPerm_resplit` (`:281`), `phaseMarg_revPerm_pad_residual` (`:305`),
`phaseMarg_revPerm_resplit_prob` (`:320`).

⚠ `phaseMarg_revPerm_pad_residual` requires the padded residual to be the **LEADING** factor after
the `revPerm` frame.  In `FamWidthTransport.fam_stage_mulVec_sqir` the bracket is
`QFTinv * bitRevResidual * oracle * npar_H`, so the residual is **SECOND**.  A consumer must first
split the padded product (`KronRebracket.scast_kronSq_pad_mul`, `:228`) and commute the `QFTinv`
factor out of the way.  **That commutation is not proved anywhere.**

---

## §5. Boundaries with NO canonical lemma

| boundary | status |
|---|---|
| M1 ↔ M2 **without** a `revPerm` | **impossible, and now proved impossible** — `FrameDiscipline.phaseMarg_ne_highMarg`. Route through `phaseMarg_revPerm`. |
| M1 as a fiber sum over `kron_vec_combine` | **CLOSED HERE** — `FrameDiscipline.phaseMarg_eq_fiber_low` (there was no LOW analogue of `highMarg_eq_fiber`). |
| R1/R2 ↔ A1/A3 (PPM slot readers ↔ the Gate-IR and SQIR readers) | **CLOSED HERE** — `sweepReadLSB_eq_lsbIdx`, `ppmReadout_eq_funbool_to_nat`. |
| R2 ↔ R3 (readout convention ↔ `revIndex`) | **CLOSED HERE** — `ppmReadout_testBit_revIndex`. Was prose at `PPMSuccess.lean:84`. |
| A7's `wcast` vs the `finCongr (two_pow_div m r)` used by `jointIdx_eq_combine` | **CLOSED HERE** (value level) — `FrameDiscipline.two_pow_div_congr_val`. The two are different reindexes (exponent-level vs dimension-level) but both value-preserving, which is all any `Nat`-level index predicate needs. |
| `QFTinv * bitRevResidual` commutation (§4's ⚠) | **OPEN.** No lemma. Named here so it is not rediscovered. |
| `CtrlElim.ctrlAnc` ↔ SQIR `control` | **OPEN** and *not* a frame problem — it is the clean-ancilla sector hypothesis, residual (b1) of `PPMSuccess.lean:48`. Listed only so it is not mistaken for one. |
| magic-state / `useT` "frame" | **NOT AN INDEX FRAME.** `stmtDenote` returns `1` for `useT`/`useCCZ`; the amplitude list is different data from the `PPMProg`. Out of scope for this file — see the milestone brief. |

---

## §6. THE REGRESSION CASE: why "true in its own frame" is not enough

The stage-3 inverse-QFT factor is where frame discipline was actually violated.  Three candidate
rotation lists, two frames, and **no list is right in both**:

| list | file:line | width-`m` frame: `denoteSeq m ? = c • uc_eval (QFTinv m)` | program frame: `revPerm W * denoteSeq W ? * revPerm W = c • uc_eval (QFTinv mm)` |
|---|---|---|---|
| `ExactQFTInPPM.exactIQFTRots m` (swap-free) | `ExactQFTInPPM.lean:170` | ✗ carries `revPerm` on the LEFT (`exactIQFT_denote`, `:551`) | ✗ carries `bitRevResidual` on the RIGHT (`FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT`, `:716`) |
| `ExactQFTFull.exactIQFTRotsFull m` = ladder `++` cascade (**APPEND**) | `ExactQFTFull.lean:130` | **✓** (`exactIQFTFull_denote`, `:447`) | ✗ |
| `FixedBridgeProof.frameRots m` = cascade `++` ladder (**PREPEND**) | `FixedBridgeProof.lean:253` | ✗ | **✓** (`revPerm_conj_denoteSeq_frameRots`, `:524`) |

Both fixes are correct theorems.  Neither is correct in the other frame.  The word algebra is one
line — `revPerm` is an involution (`Dictionary.revPerm_mul_self`, `DictionaryLeg.lean:189`), so what
matters is the **parity** of `revPerm` factors on each side:

* `exactIQFT_denote` ⇒ ladder word = (out 1, in 0).
* `denoteSeq_append` (`RotN.lean:162`) ⇒ **appending** the cascade adds one factor on the LEFT
  (out+1); **prepending** adds one on the RIGHT (in+1).
* `revPerm` conjugation adds one factor on **each** side (out+1, in+1).

|  | word | width-`m` frame trivial? | program frame trivial? |
|---|---|---|---|
| bare ladder | (1, 0) | no | (2,1) → no |
| APPEND | (2, 0) | **yes** | (3,1) → no |
| PREPEND | (1, 1) | no | (2,2) → **yes** |

`FrameDiscipline.lean` §2 `#guard`s that whole table decidably, at `m = 4` and `m = 5`, on the repo's
own `bitReverseVal`.  §2.3b restates it with the **actual** `List RotN` objects as arguments:

```lean
#guard ! stageThreeFrameCorrect StageFrame.widthM  4 (exactIQFTRots     4)  -- the DEFECT
#guard   stageThreeFrameCorrect StageFrame.widthM  4 (exactIQFTRotsFull 4)  -- the FIX, here
#guard ! stageThreeFrameCorrect StageFrame.widthM  4 (frameRots         4)  -- right fix, WRONG frame
#guard ! stageThreeFrameCorrect StageFrame.program 4 (exactIQFTRots     4)  -- the DEFECT
#guard ! stageThreeFrameCorrect StageFrame.program 4 (exactIQFTRotsFull 4)  -- right fix, WRONG frame
#guard   stageThreeFrameCorrect StageFrame.program 4 (frameRots         4)  -- the FIX, here
```

`stageThreeFrameCorrect` is **fail-closed**: a list its `cascadeSide` detector cannot read is reported
NOT frame-correct, never silently certified — and §2.3b's first three guards pin that all three real
lists ARE read, so each `false` above is a frame verdict and not an "unrecognised".  A `#guard` in
that block fails the moment someone puts the cascade back on the wrong side of a frame — which is the
specific bug that survived 1410 gates.

The matrix-level content of the two `true` rows is `FrameDiscipline.revPerm_cancel_output` and
`revPerm_conj_cancel_input`; that the `false` rows are genuinely false rests on
`FrameDiscipline.revFin_not_identity` together with `WidthTransport.bitRevResidual_ne_one`
(`WidthTransport.lean:416`).

Measured evidence for the same table (float models of the `(N,a,m) = (15,7,4)` phase marginal, with
their own negative controls) already lives at `ExactQFTFull.lean:185–261` and
`FixedBridgeProof.lean:206–246`.  This file does not restate the numbers; §6's word algebra is the
*structural* form of the same fact and is the part a future edit can trip.

---

## §7. Honest scope of this document and its Lean companion

* This is an **inventory and a set of stage guards**.  It proves no new bridge in the semantic chain
  and re-proves none of the existing ones.  `FixedBridgeProof.frameSuccessProb_ge_kappa` is untouched.
  Every row in §3 cites a pre-existing lemma; the rows marked **NEW** are the translations that were
  missing, and they are proved in `FrameDiscipline.lean` §3 — small and mechanical by design.
  The Lean file carries **96 `#guard`s** and **17 `#verify_clean`-gated theorems**.
* The guards in `FrameDiscipline.lean` §1 run at **toy width** (`m ≤ 5`) and are about the **index
  predicate** of each stage, not its amplitudes.  That is the whole content of a frame — but it does
  mean a guard cannot see an amplitude error.  Where a claim needs amplitudes it is a theorem here,
  not a `#guard`.
* The `FrameWord` model of §2 is a model of **three cited theorem statements**
  (`exactIQFT_denote`, `denoteSeq_bitRevCascadeRots`, `denoteSeq_append`), not of the matrices.
  `FrameDiscipline.lean` `#check`s all three so the model cannot silently drift from statements that
  were renamed or removed, and pairs the abstract table with a syntactic check on the **actual**
  repo lists.  It is not a substitute for those theorems.
* No pre-existing module is edited.  `FormalRV.lean` is untouched; the lead wires imports.
* No `sorry`, no `axiom`, no `native_decide`, no `admit`.  `by decide` appears only in small concrete
  witnesses, never in a parameter-binding theorem.

**FALLBACK LEVEL ACHIEVED: R1** — doc + per-stage guards + the missing translation lemmas.
