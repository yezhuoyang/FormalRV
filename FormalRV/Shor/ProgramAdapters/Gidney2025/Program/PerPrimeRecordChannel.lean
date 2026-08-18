/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Program.PerPrimeRecordChannel
  ═════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE PER-PRIME BODY HAS A DIAGONAL CHANNEL.**

  `RecordedStepFragment` §5.3 listed `gOnePrimeOn` as the open rung: the two shipped STEP gadgets
  were in the record-aware fragment and had a channel at `cfg3`, but `gLoop3`/`gUnloop3`/`gOnePrime`
  — the loops that iterate them and the body that sequences all six loops — did not.

  This file closes that rung, in two halves that are deliberately asymmetric:

  * **§1 — the GUARD half, ∀ ARGUMENT EXPRESSIONS.**  `gLoop3On_dFragR`, `gUnloop3On_dFragR` and
    `gOnePrimeOn_dFragR` are proved by STRUCTURAL ASSEMBLY through the existing `_factors`
    equations — every non-recording limb through `dFrag_le_dFragR` from the adapter's own ∀-layout
    `dFrag` column, the two recording limbs through `RecordedStepFragment` §2.  No `rfl` on an
    expanded circuit anywhere in §1; no literal is fixed.
  * **§2/§3 — the WIRE half and the CHANNEL, at three CONCRETE layouts.**  `dSafeR` still has no
    ∀-layout column for the four recording limbs (`RecordedStepFragment` §5.1), so the wire half
    goes through the reflection `dSafeRB_iff` at layouts chosen BY MEASUREMENT.

  ⚠ **THE `ArrEnv` IS NOT `tbarOnes`, AND THAT IS A CORRECTION.**  `RecordedStepFragment`'s
  `tbarOnes` doc-comment claims it makes "EVERY table-driven `Circ.ite` inside `lookupPP` and
  `ventPhaseup` take its ACTIVE branch".  §4b MEASURES that claim and it is FALSE for
  `gLoop3StepAtCfg3`: that gadget's lookups read **`Tanf`**, not `Tbar`, and the active-branch count
  is `12` under `tbarOnes` — exactly the same `12` as under the EMPTY table.  `arrsActive` below
  populates all four symbols the gadgets actually read (`Tanf`, `Tbar`, `Pmod`, `Pm1`), and it moves
  the count to `332`.  Every wire result here is proved at `arrsActive` **and** at `[]`.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.RecordedStepFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityStepChannels
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
open FormalRV.Shor.ProgramAdapters.RecordFragment
open FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment
  (gLoop3StepOn_dFragR gUnloop3StepOn_dFragR tbarOnes gLoop3StepAtCfg3)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityStepChannels (demoEnv)
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircBaseComFF (toBaseComFF)

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE GUARD HALF — ∀ ARGUMENT EXPRESSIONS

Three rungs, each one `_factors` rewrite plus leaves.  ★ Nothing here evaluates a circuit: the two
loop arms of `dFragR` are `dFragR (.forRange v lo hi b) = dFragR b` and its `forRangeDown` twin,
both `rfl` at the CONSTRUCTOR, so a loop costs the same as its body no matter how many trips it
makes. -/

theorem dFragR_forRange_iff (v : String) (lo hi : GExpr) (b : Circ) :
    dFragR (Circ.forRange v lo hi b) = dFragR b := rfl

theorem dFragR_forRangeDown_iff (v : String) (hi : GExpr) (b : Circ) :
    dFragR (Circ.forRangeDown v hi b) = dFragR b := rfl

/-- ★★★★★★ **THE L3 LOOP IS IN THE RECORD-AWARE FRAGMENT, ∀ LAYOUT.**  `DensityParametric` §16
    retracted `gLoop3On_dFrag`; this is its record-aware replacement, and it concludes through
    `gLoop3StepOn_dFragR`, i.e. through the recording release that caused the retraction. -/
theorem gLoop3On_dFragR
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE recBaseE cbE : GExpr) :
    dFragR (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE recBaseE cbE)
      = true := by
  rw [gLoop3_factors]
  refine dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
    (dFragR_seq_of (dFrag_le_dFragR _ (lookupOn_dFrag _ _ _ _ _ _ _))
      (dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
        (dFragR_seq_of ?_ (dFrag_le_dFragR _ (mzSweepOn_dFrag _ _ _ _)))))
  rw [dFragR_forRange_iff]
  refine dFragR_seq_of ?_
    (dFragR_seq_of (dFrag_le_dFragR _ (accYSwapGOn_dFrag _ _ _ _ _))
      (dFrag_le_dFragR _ (mxSweepOn_dFrag _ _ _)))
  rw [dFragR_forRange_iff]
  exact gLoop3StepOn_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _

/-- ★★★★★★ **AND THE UNLOOP TWIN, ∀ LAYOUT.**  Both of `gUnloop3`'s passes go through
    `gUnloop3StepOn_dFragR`, so the bare mid-chain `Circ.measure` that `dFrag` refuses is inside
    the loop body on both of them. -/
theorem gUnloop3On_dFragR
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE recBaseE cbE : GExpr) :
    dFragR (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE
        recBaseE cbE) = true := by
  rw [gUnloop3_factors]
  refine dFragR_seq_of ?_
    (dFragR_seq_of (dFrag_le_dFragR _ (mzSweepOn_dFrag _ _ _ _))
      (dFragR_seq_of (dFrag_le_dFragR _ (mxSweepOn_dFrag _ _ _))
        (dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
          (dFragR_seq_of (dFrag_le_dFragR _ (ventOn_dFrag _ _ _ _ _ _ _ _))
            (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))))))
  rw [dFragR_forRangeDown_iff]
  refine dFragR_seq_of ?_
    (dFragR_seq_of (dFrag_le_dFragR _ (ventCorrectAtOn_dFrag _ _ _ _ _))
      (dFragR_seq_of (dFrag_le_dFragR _ (accYSwapGOn_dFrag _ _ _ _ _)) ?_))
  · rw [dFragR_forRangeDown_iff]
    exact gUnloop3StepOn_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [dFragR_forRangeDown_iff]
    exact gUnloop3StepOn_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- ★★★★★★ **THE WHOLE PER-PRIME BODY IS IN THE RECORD-AWARE FRAGMENT, ∀ PRIME INDEX.**

`DensityParametric` §21 retracted `gOnePrimeOn_dFrag` with the words "the per-prime body contains
`gLoop3` and `gUnloop3`; both are out of the fragment, so the claim is FALSE, not merely unproved".
That verdict was about `dFrag`.  On the record-aware guard the claim is TRUE, and the two limbs that
made it false are exactly the two that are proved here rather than imported. -/
theorem gOnePrimeOn_dFragR (iE : GExpr) : dFragR (gOnePrimeOn iE) = true := by
  obtain ⟨_t1, _t3c, _t4, _t3b, _t3a, h⟩ := gOnePrime_factors iE
  rw [h]
  exact dFragR_seq_of (dFrag_le_dFragR _ (gLoop1On_dFrag _ _ _ _ _ _ _ _ _ _))
    (dFragR_seq_of (dFrag_le_dFragR _ (gLoop2On_dFrag _ _ _ _ _))
      (dFragR_seq_of (gLoop3On_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _)
        (dFragR_seq_of (dFrag_le_dFragR _ (gLoop4On_dFrag _ _ _ _ _ _ _ _ _ _))
          (dFragR_seq_of (gUnloop3On_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            (dFrag_le_dFragR _ (gUnloop2On_dFrag _ _ _ _ _))))))

/-! ## §2. THE LAYOUTS — every number below was MEASURED, none was guessed

The three device widths are the OUTPUT of a bisection on `dSafeRB` (`(fun d => dSafeRB d …)`
bisected on `0 … 4096`), and each is pinned from both sides: §4a proves `dSafeR` AT it and §4a
proves `¬ dSafeR` one wire BELOW it.

| object | env | data top | record band | `dim` |
|---|---|---|---|---|
| `gLoop3On` at `cfg3` literals | `[]` | 129 | `recBase = 200` | **338** |
| `gUnloop3On` at `cfg3` literals (`W3b = 2`) | `[]` | 129 | `recBase = 200` | **336** |
| `gOnePrimeOn 0` at `cfgPP` | `envPP` | 109 | `recBase = 200` | **312** |

⚠ **THERE ARE TWO DIFFERENT `recBase`s AND CONFLATING THEM IS THE TRAP.**
* the PROGRAM's `recBaseE` argument is the base of the record SLOT numbering the gadget uses;
* `dSafeR`'s / `toBaseComFF`'s `recBase` is the physical base of the record BAND on the device.
The physical record wire is `recBase + slot`.  Both are set above the data top on purpose:
`recBaseE = 130 > 129` for the loop rungs and `recBase = 200 > 129`; `envPP`'s `"recBase" = 109` is
`cfgPP.hi`, and `recBase = 200 > 109`.  §4b shows that moving the BAND onto a data band refutes
`dSafeR` at a device where every wire exists. -/

/-- ⚠★★★★★ **THE ACTIVE TABLE ENVIRONMENT.**  All FOUR array symbols the shipped gadgets read.
    `(gOnePrimeOn 0).arrSyms` is measured to be `Tanf` ×10, `Pm1` ×8, `Pmod` ×6, `Tbar` ×3 — so an
    `ArrEnv` naming only `Tbar` leaves the LOOKUPS on their skip branch.  `Pmod`/`Pm1` are the
    per-prime modulus pair, given `cfg3`'s own `mod = 13`. -/
def arrsActive : ArrEnv :=
  [("Tanf", fun _ => 18446744073709551615), ("Tbar", fun _ => 18446744073709551615),
   ("Pmod", fun _ => 13), ("Pm1", fun _ => 12)]

/-- `gLoop3` at the `cfg3` literals, record SLOT base `130` (one past the 129-wide data footprint).
    Trip counts `j ∈ [2,4)`, `k ∈ [0,4)` ⇒ **8** shipped step gadgets. -/
def gLoop3AtCfg3 : Circ :=
  gLoop3On (GExpr.lit 3) (GExpr.lit 4) (GExpr.lit 4) (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 0)
    (GExpr.lit 25) (GExpr.lit 41) (GExpr.lit 47) (GExpr.lit 111) (GExpr.lit 0) (GExpr.lit 130)
    (GExpr.lit 0)

/-- `gUnloop3` at the same literals except `W3b = 2`.  `t ∈ [0,2)` rounds × two passes ×
    `k ∈ [0,2)` ⇒ **8** shipped step gadgets.
    ⚠ `W3b = 4` (16 step gadgets) WAS measured to satisfy `dSafeR` at `dim = 340`, and the `rfl`
    elaborates under a bare `lean`, but the KERNEL then reports "excessive memory consumption" under
    `lake build`'s `-M 8000`.  So the honest object here is the half-width unloop, and the ceiling
    is a kernel-memory fact about `dSafeRB`, not a gap in the proof shape. -/
def gUnloop3AtCfg3 : Circ :=
  gUnloop3On (GExpr.lit 3) (GExpr.lit 4) (GExpr.lit 2) (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 0)
    (GExpr.lit 25) (GExpr.lit 41) (GExpr.lit 47) (GExpr.lit 111) (GExpr.lit 0) (GExpr.lit 0)
    (GExpr.lit 0) (GExpr.lit 130) (GExpr.lit 0)

/-- ★ `DensityStepChannels.demoEnv` — the `cfgPP`-derived per-prime environment, which is read off a
    config proved `Valid` — plus the record SLOT base the frozen body reads as `"recBase"` and which
    `demoEnv` leaves unbound (and therefore `0`, i.e. ON TOP OF the data band). -/
def envPP : VarEnv := demoEnv ++ [("recBase", 109)]

/-- The frozen per-prime body at prime index `0`. -/
def gOnePrimeAt0 : Circ := gOnePrimeOn (GExpr.lit 0)

set_option maxRecDepth 8000

/-! ## §3. ★★★★★★ THE PAYOFF — THREE CHANNELS

Same shape as `RecordedStepFragment` §3b, three rungs up.  `∀ f` — no clear-record hypothesis and
no restriction on the input basis state. -/

/-- The wire half for the L3 loop, at the active table AND at the empty one. -/
theorem gLoop3AtCfg3_dSafeR :
    dSafeR 338 200 0 gLoop3AtCfg3 [] arrsActive ∧ dSafeR 338 200 0 gLoop3AtCfg3 [] [] :=
  ⟨dSafeR_of_dSafeRB rfl, dSafeR_of_dSafeRB rfl⟩

set_option maxHeartbeats 2000000 in
/-- …and for the L3 unloop. -/
theorem gUnloop3AtCfg3_dSafeR :
    dSafeR 336 200 0 gUnloop3AtCfg3 [] arrsActive ∧ dSafeR 336 200 0 gUnloop3AtCfg3 [] [] :=
  ⟨dSafeR_of_dSafeRB rfl, dSafeR_of_dSafeRB rfl⟩

/-- ★★★★★ **AND FOR THE WHOLE PER-PRIME BODY** — all six loops, at `cfgPP`. -/
theorem gOnePrimeAt0_dSafeR :
    dSafeR 312 200 0 gOnePrimeAt0 envPP arrsActive ∧ dSafeR 312 200 0 gOnePrimeAt0 envPP [] :=
  ⟨dSafeR_of_dSafeRB rfl, dSafeR_of_dSafeRB rfl⟩

/-- ★★★★★ **THE L3 LOOP LOWERS AND ITS DENSITY ACTION IS `dSemR`.** -/
theorem gLoop3On_channelR_at_cfg3 :
    ∃ C : BaseCom 338,
      toBaseComFF arrsActive 338 200 gLoop3AtCfg3 [] 0 = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf 338 f) = rMass 338 (dSemR arrsActive 200 0 gLoop3AtCfg3 [] f) :=
  dFragR_channel_dSemR 338 200 (by norm_num) gLoop3AtCfg3
    (gLoop3On_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _) arrsActive [] 0 gLoop3AtCfg3_dSafeR.1

/-- ★★★★★ …and the unloop twin. -/
theorem gUnloop3On_channelR_at_cfg3 :
    ∃ C : BaseCom 336,
      toBaseComFF arrsActive 336 200 gUnloop3AtCfg3 [] 0 = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf 336 f) = rMass 336 (dSemR arrsActive 200 0 gUnloop3AtCfg3 [] f) :=
  dFragR_channel_dSemR 336 200 (by norm_num) gUnloop3AtCfg3
    (gUnloop3On_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) arrsActive [] 0 gUnloop3AtCfg3_dSafeR.1

/-- ★★★★★★ **THE PRIZE — THE PER-PRIME DIAGONAL CHANNEL.**

The frozen `gOnePrime`, inlined at the `cfgPP` layout, LOWERS on the feed-forward rail
(`= some C`, not `none`), and the lowered command's density action on EVERY basis input is exactly
the record-aware distribution `dSemR` predicts.

⚠ WHAT THIS IS NOT: it is the DIAGONAL statement.  The off-diagonal / coherence statement
(`gOnePrimeOn_pair_channel`) is a different theorem and §5 measures what still blocks it. -/
theorem gOnePrimeOn_channelR_at_cfgPP :
    ∃ C : BaseCom 312,
      toBaseComFF arrsActive 312 200 gOnePrimeAt0 envPP 0 = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf 312 f) = rMass 312 (dSemR arrsActive 200 0 gOnePrimeAt0 envPP f) :=
  dFragR_channel_dSemR 312 200 (by norm_num) gOnePrimeAt0 (gOnePrimeOn_dFragR _) arrsActive envPP 0
    gOnePrimeAt0_dSafeR.1

/-! ## §4. ⚠★★★★★★ ANTI-VACUITY -/

/-! ### §4a. THE THREE WIDTHS ARE EXACT — one wire below, `dSafeR` is FALSE -/

theorem gLoop3AtCfg3_dSafeR_refuted_at_337 : ¬ dSafeR 337 200 0 gLoop3AtCfg3 [] arrsActive :=
  not_dSafeR_of_dSafeRB rfl

theorem gUnloop3AtCfg3_dSafeR_refuted_at_335 : ¬ dSafeR 335 200 0 gUnloop3AtCfg3 [] arrsActive :=
  not_dSafeR_of_dSafeRB rfl

theorem gOnePrimeAt0_dSafeR_refuted_at_311 : ¬ dSafeR 311 200 0 gOnePrimeAt0 envPP arrsActive :=
  not_dSafeR_of_dSafeRB rfl

/-! ### §4b. ⚠★★★★★★ THE BAND PLACEMENT IS WHAT IS BEING CHECKED

Each refutation below runs at `dim = 4096`, where EVERY wire any of these gadgets could want
exists.  So the failure is attributable to where the record band was put and to nothing else.
★ And the positive control at the same `dim` differs in exactly ONE argument. -/

/-- ⚠★★★★★ `recBase = 0` puts the record band on the exponent band (`expBase = 0`): a release whose
    record wire IS its data wire cannot release. -/
theorem gOnePrimeAt0_dSafeR_refuted_at_recBase_0 : ¬ dSafeR 4096 0 0 gOnePrimeAt0 envPP arrsActive :=
  not_dSafeR_of_dSafeRB rfl

/-- ⚠★★★★★★ **THE INFORMATIVE ONE.**  `recBase = 100` is `cfgPP.acc.base`, a band that is neither
    the bottom of the device nor anywhere near its top.  `dSafeR` is FALSE there and TRUE at
    `recBase = 110`, one band up. -/
theorem gOnePrimeAt0_dSafeR_refuted_at_recBase_100 :
    ¬ dSafeR 4096 100 0 gOnePrimeAt0 envPP arrsActive :=
  not_dSafeR_of_dSafeRB rfl

theorem gOnePrimeAt0_dSafeR_at_4096_110 : dSafeR 4096 110 0 gOnePrimeAt0 envPP arrsActive :=
  dSafeR_of_dSafeRB rfl

theorem gLoop3AtCfg3_dSafeR_refuted_at_recBase_0 : ¬ dSafeR 4096 0 0 gLoop3AtCfg3 [] arrsActive :=
  not_dSafeR_of_dSafeRB rfl

theorem gUnloop3AtCfg3_dSafeR_refuted_at_recBase_0 :
    ¬ dSafeR 4096 0 0 gUnloop3AtCfg3 [] arrsActive :=
  not_dSafeR_of_dSafeRB rfl

/-! ### §4c. ⚠★★★★★★ THE TABLE ENVIRONMENT — MEASURED, AND `tbarOnes` IS NOT ACTIVE

`dSafeR`'s `.ite` arm constrains only the branch TAKEN.  A wire result proved at an `ArrEnv` under
which every table conditional skips is therefore a result about a smaller circuit.  `activeItes`
counts the conditionals that take their ACTIVE branch, traversing exactly as `dSafeRB` does. -/

/-- The `.ite` nodes reached on their ACTIVE branch, counted along `dSafeRB`'s own traversal. -/
def activeItes : Nat → Circ → VarEnv → ArrEnv → Nat
  | off, .cif _ b, env, aenv => activeItes off b env aenv
  | off, .ctrl _ b, env, aenv => activeItes off b env aenv
  | off, .inv b, env, aenv => activeItes off b env aenv
  | off, .embed o b, env, aenv => activeItes (off + o.eval env aenv) b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then activeItes off a env aenv + 1 else activeItes off b env aenv
  | off, .seq a b, env, aenv => activeItes off a env aenv + activeItes off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      ((List.range (hi.eval env aenv - lo.eval env aenv)).map
        (fun k => activeItes off b ((v, lo.eval env aenv + k) :: env) aenv)).sum
  | off, .forRangeH v lo hi b, env, aenv =>
      ((List.range (hi.eval env aenv - lo.eval env aenv)).map
        (fun k => activeItes off b ((v, lo.eval env aenv + k) :: env) aenv)).sum
  | off, .forRangeDown v hi b, env, aenv =>
      ((List.range (hi.eval env aenv)).map
        (fun k => activeItes off b ((v, k) :: env) aenv)).sum
  | _, _, _, _ => 0

/-- ⚠★★★★★★ **A DEFECT IN `RecordedStepFragment`'s ANTI-VACUITY CONTROL, AS A THEOREM.**
    Its `tbarOnes` doc-comment says the all-ones table makes every table-driven `Circ.ite` inside
    `lookupPP` take its ACTIVE branch.  On the shipped step gadget `tbarOnes` changes NOTHING —
    same `12` as the empty table — because that gadget's lookups read `Tanf`.  `arrsActive` moves
    the count to `332`.  ⇒ the step gadget's `dSafeR` results are true, but the reason given for
    their non-vacuity was not the operative one. -/
theorem tbarOnes_is_inert_on_the_step_gadget :
    activeItes 0 gLoop3StepAtCfg3 [] [] = 12
    ∧ activeItes 0 gLoop3StepAtCfg3 [] tbarOnes = 12
    ∧ activeItes 0 gLoop3StepAtCfg3 [] arrsActive = 332 :=
  ⟨rfl, rfl, rfl⟩

/-- ★★★★★ …and `arrsActive` IS active on the objects this file proves things about. -/
theorem arrsActive_activates_the_per_prime_body :
    activeItes 0 gOnePrimeAt0 envPP [] = 2
    ∧ activeItes 0 gOnePrimeAt0 envPP tbarOnes = 34
    ∧ activeItes 0 gOnePrimeAt0 envPP arrsActive = 108 :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem arrsActive_activates_the_l3_loop :
    activeItes 0 gLoop3AtCfg3 [] [] = 96 ∧ activeItes 0 gLoop3AtCfg3 [] arrsActive = 2976 :=
  ⟨rfl, rfl⟩

/-! ### §4d. THE GUARD IS STILL A GUARD AT THIS SCALE

§1 proves `dFragR = true` for three big assemblies; if `dFragR` accepted everything that would say
nothing.  ⚠ The two refusals below are the ones that BITE on this program: a `.forRangeH` loop
(`dFragR`'s only narrowing relative to `dFrag`) and an unexpanded `.call`, which is what
`gOnePrimeOn` would be if `Circ.expand`'s fuel were one short. -/

theorem dFragR_still_refuses_at_loop_scale :
    dFragR (Circ.forRangeH "i" (GExpr.lit 0) (GExpr.lit 4) (Circ.X (GExpr.lit 0))) = false
    ∧ dFragR (Circ.call "gOnePrime" [GExpr.lit 0] MapExpr.idM) = false
    ∧ dFragR (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 4)
        (Circ.call "gLoop3" [GExpr.lit 0] MapExpr.idM)) = false
    ∧ dFragR (Circ.forRangeDown "t" (GExpr.lit 4) (Circ.H (GExpr.lit 0))) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★★★★ …and the object §1 accepts is the FULLY INLINED body, not a `.call` stub.  Read this
    against `dFragR_still_refuses_at_loop_scale`'s second conjunct: `Circ.call "gOnePrime" […]` is
    REFUSED, `Circ.expand envD 7` of it is ACCEPTED, and the expansion left no residual call — so
    the fuel `7` really did reach the bottom.
    ⚠ MEASURED BUT NOT A THEOREM HERE: `gOnePrimeAt0.wireBound envPP arrsActive = 109` (`#eval`).
    The `rfl` for it exceeds `maxRecDepth 100000`; the wire content is carried by §3's `dSafeR`
    instead, which is the statement the channel actually consumes. -/
theorem gOnePrimeAt0_is_fully_expanded : gOnePrimeAt0.hasCall = false := rfl

/-! ## §5. ⚠ WHAT REMAINS — MEASURED

1. ⚠ **∀-LAYOUT `dSafeR`.**  Unchanged from `RecordedStepFragment` §5.1: the four recording limbs
   (`lookupPP`, `modAddSub`, `mxSweep`, `modAddBackRec`) have no parametric `_dSafeR` lemma, so the
   wire half of every result here is at a concrete layout.  §4b is the proof that the gap is real.
2. ⚠ **THE TRIP COUNTS OF THE PER-PRIME RESULT ARE `cfgPP`'s, NOT THE PAPER'S.**  `cfgPP` has
   `W1 = 1, D = 2, W3a = 3, W3b = 1, W4 = 1`, so §3's per-prime channel runs ONE `gLoop3Step` and
   TWO `gUnloop3Step`s.  The `cfg3` rungs (`gLoop3On`/`gUnloop3On`) are where the real counts are:
   8 shipped step gadgets each.  ⚠ THE CEILING IS MEASURED AND IT IS THE KERNEL: `gUnloop3On` at
   `W3b = 4` (16 step gadgets) satisfies `dSafeRB` at `dim = 340` (`#eval`) and its `rfl` elaborates
   under a bare `lean`, but under `lake build`'s `-M 8000` the kernel aborts with "excessive memory
   consumption".  `gLoop3AtCfg3` at `W3b = 4` fits; `gUnloop3AtCfg3` needs `W3b = 2`.
3. ⚠ **THE TOP LEVEL IS STILL OUT**, and correctly so: `gApproxModexp`'s scatter band is a Hadamard
   band and `dFragR` refuses a bare `.H` (`RecordedStepFragment.dFragR_still_refuses`).  Only the
   `forRange "i" 0 P (gOnePrime i)` limb is now inside, and assembling it needs `dFragR`'s
   `.forRange` arm — which §1 already uses — plus a `dSafeR` uniform in the prime index. -/

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gLoop3On_dFragR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gUnloop3On_dFragR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeOn_dFragR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gLoop3AtCfg3_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gUnloop3AtCfg3_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeAt0_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gLoop3On_channelR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gUnloop3On_channelR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeOn_channelR_at_cfgPP
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gLoop3AtCfg3_dSafeR_refuted_at_337
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gUnloop3AtCfg3_dSafeR_refuted_at_335
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeAt0_dSafeR_refuted_at_311
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeAt0_dSafeR_refuted_at_recBase_0
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeAt0_dSafeR_refuted_at_recBase_100
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeAt0_dSafeR_at_4096_110
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gLoop3AtCfg3_dSafeR_refuted_at_recBase_0
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gUnloop3AtCfg3_dSafeR_refuted_at_recBase_0
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.tbarOnes_is_inert_on_the_step_gadget
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.arrsActive_activates_the_per_prime_body
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.arrsActive_activates_the_l3_loop
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.dFragR_still_refuses_at_loop_scale
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel.gOnePrimeAt0_is_fully_expanded

end FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeRecordChannel
