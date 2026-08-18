import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger4
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Core
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric

/-!
# ★★★★★★ LEDGER ROUND 5 — four more (26 of 42), including a LOOP STEP that computes its round

⚠⚠ **THIS ROUND WAS FIVE AND IS NOW FOUR.**  `gLoop3` was withdrawn on 2026-08-13 (see the
retraction note in §3); the count, the table below and the residual all move with it.

## The five, and what each actually says

    gadget              rail                       what is discharged
    ------------------  -------------------------  ------------------------------------------
    gLoop2Step          Circ.denote (value)        the round's ARITHMETIC: loop2StepTwoPhase
    gidneyMeasLastRev   EGate.applyNat (Boolean)   reverse post-state + carry clear
    mzDescending        Circ.denote (value)        the whole released band comes back CLEAR
    gLoop4Step          c_eval vs dSem (density)   ⚠ the channel is DIAGONAL-faithful
    ⚠ gLoop3            WITHDRAWN 2026-08-13       out of the fragment; see §3

`gLoop2Step` is the strongest thing in the ledger so far: on the FROZEN
`Circ.expand envD 6 (Circ.call "gLoop2Step" …)`, the `dlogBase` band's value after the round is
`loop2StepTwoPhase (m+2) threshold v` — the paper's own compression step, computed.

## ⚠⚠ WHAT THE TWO CHANNEL ENTRIES DO **NOT** SAY

⚠ `gLoop3On_channel` is RETRACTED; what follows now describes `gLoop4StepOn_channel` alone,
which concludes

    c_eval C (pureOf dim f) = pureOf dim (dSem aenv off … env f)

i.e. the gadget's density channel agrees with `dSem` on the pure-basis column.  **`dSem` is DIAGONAL:
`dSem (Circ.CZ a b) = dSem Circ.skip` by `rfl`.**  So these say the channel is faithful to the VALUE
action and are BLIND TO PHASE — they cannot see a `CZ`, and `gLoop3`/`gLoop4Step` both contain phase
corrections.

⇒ they are genuine, parametric, non-vacuous statements about the value/diagonal behaviour, and they
are NOT correctness statements for the phase layer.  §3 records that as a theorem rather than a
footnote, because this is exactly the substitution that would turn a true claim into a false one.

## Reuse

Nothing here is proved.  Every entry is an existing theorem applied:
`gLoop2Step_embedded_implements_spec` (`Loop2.lean:201`), `gidneyMeasLastReverse_eq`
(`MeasuredAdderDef.lean:124`), `mzDescendingBody_releases` + `mzDescendingBody_is_library`
(`Inline.lean:1322`, `:1312`), `gLoop3On_channel` (`DensityParametric.lean:3339`),
`gLoop4StepOn_channel` (`:2557`).
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge

set_option autoImplicit false

/-! ## §1. ★★★★★★ A LOOP STEP THAT COMPUTES ITS ROUND -/

/-- **★★★★★★ `gLoop2Step` COMPUTES THE PAPER'S COMPRESSION STEP.**

On the frozen call node, the `dlogBase` band holds `loop2StepTwoPhase (m+2) threshold v` after the
round.  Parametric in `m`, `threshold`, `v`, `d`, and in `env`/`aenv`.

⚠ Its hypotheses are the spec's own and there are many: they pin the shipped constant expressions
(`g2Threshold`, `g2Modulus`, `g2Flag`), two syntactic side conditions per stage
(`applyNatDefined`, `mzFragment`), the paper's size conditions, and the input-band shape `hs`.  They
are NOT discharged here — same caller-obligation boundary as rounds 3–4. -/
theorem discharge_gLoop2Step
    (env : VarEnv) (aenv : ArrEnv) (m threshold v d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : (GExpr.var "dlogBase").eval env aenv = d)
    (hW1a : g2WidthHi.eval env aenv = m + 3) (hW1 : g2WidthHi.eval env = m + 3)
    (hd1 : ∀ k, g2Threshold.eval (("b", k) :: env) = 2 ^ (m + 3) - threshold)
    (hW1k : ∀ k, g2WidthHi.eval (("k", k) :: env) aenv = m + 3)
    (hAND1 : (loadConstBodyG g2WidthHi g2Threshold).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi) = true)
    (hW2a : (GExpr.var "n").eval env aenv = m + 2) (hW2 : (GExpr.var "n").eval env = m + 2)
    (hp2 : ∀ k, g2Modulus.eval (("b", k) :: env) = threshold)
    (hf2 : ∀ k, g2Flag.eval (("b", k) :: env) = FormalRV.BQAlgo.target_idx (m + 2))
    (hW2k : ∀ k, (GExpr.var "n").eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n")) = true)
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2)) (hvlt : v < 2 ^ (m + 3))
    (hs : (fun j => s.1 (j + d)) = FormalRV.BQAlgo.adder_input_F (m + 3) 0 v) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        (fun q => (Circ.denote env aenv
          (Circ.expand envD 6 (Circ.call "gLoop2Step"
            [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
             GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q))
      = loop2StepTwoPhase (m + 2) threshold v :=
  gLoop2Step_embedded_implements_spec env aenv m threshold v d s hd hW1a hW1 hd1 hW1k
    hAND1 hmz1 hW2a hW2 hp2 hf2 hW2k hAND2 hmz2 hthr hthrlt hvlt hs

/-! ## §2. THE MEASURED CLASS -/

/-- **`gidneyMeasLastRev`** — the measured last-reverse step is the unitary reverse step followed by
clearing carry `i`.  Completes the trio with First/Interior from round 2. -/
theorem discharge_gidneyMeasLastRev (i : Nat) (f : Nat → Bool) :
    EGate.applyNat (gidneyMeasLastReverse i) f
      = update (gidney_last_bit_reverse_post_state i f) (carry_idx i) false :=
  gidneyMeasLastReverse_eq i f

/-- **`mzDescending`** — every wire of the released band comes back CLEAR, at every index of the
sweep.  Parametric in `W`, `base`, `stride`, and in the index `k₀ < W`. -/
theorem discharge_mzDescending (W base stride cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) (k₀ : Nat) (hk : k₀ < W) :
    ((envD.find "mzDescending").map (·.body) = some mzDescendingBody)
      ∧ (Circ.denote [("W", W), ("base", base), ("stride", stride), ("cb", cb)] aenv
          mzDescendingBody s).1 (base + stride * (W - 1 - k₀)) = false :=
  ⟨mzDescendingBody_is_library, mzDescendingBody_releases W base stride cb aenv s k₀ hk⟩

/-! ## §3. ⚠ THE TWO CHANNEL ENTRIES — DIAGONAL-FAITHFUL, PHASE-BLIND -/

/-! ⚠⚠★★★★★★ **`discharge_gLoop3` IS DELETED - 2026-08-13, AND `gLoop3` LEAVES THIS LEDGER.**

It claimed: `gLoop3`'s density channel agrees with `dSem` on the pure-basis column, at every layout
satisfying `dSafe` - a DIAGONAL, phase-blind value statement.

It is gone for two independent reasons, either of which is fatal:

* `DensityParametric.gLoop3On_channel` no longer exists.  `DensityParametric` retracted it when the frozen program's
  `gidneyModAddBackRec` limb began recording an X-basis outcome into a CLASSICAL slot that is not
  its own wire - `isMx` does not match that shape, so `dFrag` falls through to its bare-`.measure`
  arm and the gadget left the diagonal fragment.
* ⚠⚠ **AND THE HYPOTHESIS `hsafe : dSafe ... gLoop3On ...` IS NOW UNSATISFIABLE.**  `dSafe`'s
  catch-all arm is `False` (`CircMzFragment.lean:783`) and the same bare `.measure` lands in it, so
  the statement is VACUOUSLY provable at every `dim`/`off`/`env`/`aenv`.  Re-deriving it that way
  would keep a ledger row that asserts nothing about the frozen gadget - the exact failure mode
  round 7's guard weakness was about.

⇒ `gLoop3` is REMOVED from `ledgerCovered5`, not merely left unproved, and this round's
headline count moves with it. -/

/-- **`gLoop4Step`** — same shape, same caveat. -/
theorem discharge_gLoop4Step (dim off : Nat) (hd : 0 < dim)
    (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) env f) :=
  gLoop4StepOn_channel dim off hd w4E fE truncE resE accE addrE ppE jE tOffE cbE env aenv hsafe

/-- **⚠★★★★★★ `dSem` IS BLIND TO PHASE**, which is exactly why §3's two entries are VALUE statements.

`Circ.CZ` and `Circ.skip` have the SAME `dSem`, by `rfl`.  So a `c_eval = dSem` theorem cannot
distinguish a gadget from the same gadget with every phase correction deleted — and both `gLoop3` and
`gLoop4Step` contain phase corrections.

Recorded as a theorem so the two entries can never be re-read as phase-layer correctness. -/
theorem dSem_cannot_see_a_CZ (aenv : ArrEnv) (off : Nat) (a b : GExpr) (env : VarEnv) :
    dSem aenv off (Circ.CZ a b) env = dSem aenv off Circ.skip env := rfl

/-! ## §4. THE UPDATED BOUNDARY -/

/-- Rounds 1–4's twenty-two, plus round 5's four.  ⚠ `gLoop3` was here and was WITHDRAWN. -/
def ledgerCovered5 : List String :=
  ledgerCovered4 ++ ["gLoop2Step", "gidneyMeasLastRev", "mzDescending", "gLoop4Step"]

#guard ledgerCovered5.all (fun n => g25Reach.contains n)
#guard ledgerCovered5.eraseDups.length == ledgerCovered5.length
#guard ledgerCovered5.length == 26
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set, and it is NOT discharged here.
--   ⚠⚠ AND THIS ROUND'S COVERED LIST SHRANK on 2026-08-13 (the L3 withdrawal above), so the
--   residual below moves by MORE than the +1 the reachable set alone would give.
#guard g25Reach.length == 42

/-- **⚠ RESIDUAL: SIXTEEN** — was fifteen; `gLoop3`'s withdrawal put it back.  Three candidates were CLAIMED discharged by the sweep and downgraded on
adversarial verification: `gUnloop2Step` and `gLoop1` to bridgeable, `gLoop3Step` to OPEN (no fixed
spec at all).  They are not here. -/
theorem residual_is_sixteen : g25Reach.length - ledgerCovered5.length = 16 := by
  rfl

#verify_clean discharge_gLoop2Step
#verify_clean discharge_gidneyMeasLastRev
#verify_clean discharge_mzDescending
#verify_clean discharge_gLoop4Step
#verify_clean dSem_cannot_see_a_CZ
#verify_clean residual_is_sixteen

end FormalRV.Shor.ProgramAdapters.SignedBasis
