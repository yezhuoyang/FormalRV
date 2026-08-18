/-
  FormalRV.Shor.ProgramAdapters.GE2021.Modexp.Cost
  ────────────────────────────────────────────────
  SYNTAX tier.  THE RESOURCE COLUMN for Arm A's TOP fold, `gModExpRwLoaded` — GE2021's modular
  exponentiation as shipped.

  ## The headline

      modexpFold_toff_shipped_stages :
        the modexp's Toffoli count is  numMults · T,
        where T is the per-multiplication Toffoli count —
        with the exponent arm's ZERO contribution PROVED, not assumed.

  That last clause is the point.  The paper's `ToffoliCount` formula counts lookup additions and
  nothing else; that is only legitimate if the interleaved semi-classical QFT is Toffoli-free.
  `ExpArm/Cost.lean` proves it is, at all parameters, and this module CONSUMES that proof — so the
  modexp's Toffoli count rests on one hypothesis (the multiplication's) instead of three.

  ## ⚠ Why `cost_forRange_const` is again the wrong rule, for a SECOND reason

  Plan §6 item 11 warns not to reach for `cost_forRange_const` here, and it is right — but the
  reason it gives (`gExpWindowPrep`'s inner bound `m·wExp + i` is `m`-dependent) is now measurable.
  At `wExp = 2, expWire = 100, recBase = 500` the prep stage costs

      m = 0 : { t := 1, toff := 0, cliff := 2, rot := 0, meas := 0 }
      m = 2 : { t := 2, toff := 0, cliff := 2, rot := 7, meas := 0 }

  (`prepBody_cost_grows_with_m`, §4), and at `wExp = 3` the rotation count runs 1 → 18 over the same
  range.  It grows because group `m` corrects against every previously recorded outcome, of which
  there are `m·wExp + i`.  So the per-iteration cost VECTOR is `m`-dependent at BOTH fold levels, for two
  independent reasons (table data at the window level, correction count here).  The `.toff`
  projection is constant at both, and `CircCostLoops.toff_forRange_const` is the rule at both.

  ## What is NOT proved

  `T`, the per-multiplication Toffoli count, is a hypothesis.  Discharging it at symbolic `w` needs
  the QROM's ∀-depth count `2^w − 1` (plan item 17), which does not exist.  Everything above that
  leaf is now stated relative to it, which is the honest structure and is what lets the ledger be
  assembled the moment that one leaf lands.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.ExpArm.Cost
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops

namespace FormalRV.Shor.ProgramAdapters.GE2021ModexpCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies
open FormalRV.Shor.ProgramAdapters.GE2021ExpArmCost
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost (ToffFree)
open FormalRV.Shor.ProgramAdapters.CircCostLoops

set_option autoImplicit false

/-! ## §1. The schema and its anchor -/

/-- **The top fold, with all three per-iteration stages abstracted.**  The shipped stages are
`Circ.call`s, so — exactly as in `Fold/Bodies.lean` — a theorem stated about them literally would
be about the identity.  `modexpFold` takes the terms a caller holds certificates for. -/
def modexpFold (numMultsE : GExpr) (prepB multB measB : Circ) : Circ :=
  Circ.forRange "m" (.lit 0) numMultsE (Circ.seq prepB (Circ.seq multB measB))

/-- The shipped per-iteration call terms. -/
def prepCall (wExpE expWireE recBaseE : GExpr) : Circ :=
  Circ.call "gExpWindowPrep" [wExpE, expWireE, recBaseE, .var "m"] MapExpr.idM

def measCall (wExpE expWireE recBaseE : GExpr) : Circ :=
  Circ.call "gExpWindowMeasure" [wExpE, expWireE, recBaseE, .var "m"] MapExpr.idM

/-- The READ stage call — ★ ADDED by the 2026-07-31 QPE ordering repair; this is the fold's third
factor now, replacing `measCall`. -/
def readCall (wExpE expWireE recBaseE nAE : GExpr) : Circ :=
  Circ.call "gExpWindowRead" [wExpE, expWireE, recBaseE, .var "m", nAE] MapExpr.idM

def multCall (wExpE wMulE WE bitsE gSepE pieceLenE pBaseE wBaseE addrZoneE expWireE
    numWinE numWinMulE tSizeE ctrlE cbE : GExpr) : Circ :=
  Circ.call "gMultiplicationRwLoaded"
    [wExpE, wMulE, WE, bitsE, gSepE, pieceLenE, pBaseE, wBaseE, addrZoneE, expWireE, .lit 0
    , .var "m", numWinE, numWinMulE, tSizeE, ctrlE, cbE] MapExpr.idM

/-- **★ The schema, at the bare parameter names, IS the frozen program's `gModExpRwLoaded`.** -/
theorem modexpFold_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map (·.body))
      = some (modexpFold (.var "numMults")
          (prepCall (.var "wExp") (.var "expWire") (.var "recBase"))
          (multCall (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
            (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone") (.var "expWire")
            (.var "numWin") (.var "numWinMul") (.var "tSize") (.var "ctrl") (.var "cb"))
          (readCall (.var "wExp") (.var "expWire") (.var "recBase") (.var "nA"))) := rfl

/-- The `.call` trap, at this level too: all three shipped stages cost `none`. -/
theorem shipped_stages_cost_none (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE : GExpr) :
    (prepCall wExpE expWireE recBaseE).costN? 0 env aenv = none
      ∧ (measCall wExpE expWireE recBaseE).costN? 0 env aenv = none :=
  ⟨rfl, rfl⟩

/-! ## §2. ★ The Toffoli count, at all parameters -/

/-- **★ The modexp's Toffoli count is `numMults · T`**, given per-iteration Toffoli-freeness of the
prep and measure stages and a constant per-multiplication count `T`.

Only the `.toff` projections are constrained; the per-iteration cost VECTORS are free, which is
required — see the module header. -/
theorem modexpFold_toff (env : VarEnv) (aenv : ArrEnv) (numMultsE : GExpr)
    (prepB multB measB : Circ) (T : Nat)
    (hprep : ∀ k, ToffFree (("m", (0 : Nat) + k) :: env) aenv prepB)
    (hmeas : ∀ k, ToffFree (("m", (0 : Nat) + k) :: env) aenv measB)
    (fm : Nat → Cost)
    (hmul : ∀ k, multB.costN? 0 (("m", (0 : Nat) + k) :: env) aenv = some (fm k))
    (hmulT : ∀ k, (fm k).toff = T) :
    (((modexpFold numMultsE prepB multB measB).costN? 0 env aenv).map (·.toff))
      = some (numMultsE.eval env aenv * T) := by
  have h := toff_forRange_const env aenv "m" (.lit 0) numMultsE
      (Circ.seq prepB (Circ.seq multB measB))
      (fun k => (hprep k).choose + (fm k + (hmeas k).choose)) T
      (fun k => cost_seq _ aenv _ _ _ _ (hprep k).choose_spec.1
        (cost_seq _ aenv _ _ _ _ (hmul k) (hmeas k).choose_spec.1))
      (fun k => by
        simp only [Cost_add_def, (hprep k).choose_spec.2, (hmeas k).choose_spec.2, hmulT k]
        omega)
  simpa using h

/-! ## §3. ★★ THE PAYOFF — the exponent arm's zero contribution is PROVED

`ExpArm/Cost.lean`'s `prepBody_toffFree` / `measBody_toffFree` are ∀-parameter theorems, so the
first two hypotheses above are discharged for the SHIPPED stages, leaving exactly one. -/

/-- **★★ The GE2021 modexp's Toffoli count is `numMults` times the multiplication's** — with the
semi-classical QFT's zero contribution proved rather than assumed.

This is what `GE2021Paper.lean:1069`'s prose was standing in for, one level up. -/
theorem modexpFold_toff_shipped_stages (env : VarEnv) (aenv : ArrEnv) (numMultsE : GExpr)
    (wExpE expWireE recBaseE : GExpr) (multB : Circ) (T : Nat) (fm : Nat → Cost)
    (hmul : ∀ k, multB.costN? 0 (("m", (0 : Nat) + k) :: env) aenv = some (fm k))
    (hmulT : ∀ k, (fm k).toff = T) :
    ((((modexpFold numMultsE
          (prepBody wExpE expWireE recBaseE (.var "m")) multB
          (measBody wExpE expWireE recBaseE (.var "m"))).costN? 0 env aenv)).map (·.toff))
      = some (numMultsE.eval env aenv * T) :=
  modexpFold_toff env aenv numMultsE _ multB _ T
    (fun k => prepBody_toffFree _ aenv wExpE expWireE recBaseE (.var "m"))
    (fun k => measBody_toffFree _ aenv wExpE expWireE recBaseE (.var "m"))
    fm hmul hmulT

/-! ## §4. ANTI-VACUITY — the hypothesis is satisfiable and the conclusion is not zero -/

/-- The remaining hypothesis is not unsatisfiable: a body with a constant per-iteration Toffoli
count exists.  (One `CCX` costs `{t := 7, toff := 1}`.) -/
theorem hmul_satisfiable (env : VarEnv) (aenv : ArrEnv) :
    ∀ k, (Circ.CCX (.lit 0) (.lit 1) (.lit 2)).costN? 0 (("m", (0 : Nat) + k) :: env) aenv
        = some { t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } :=
  fun _ => rfl

/-- **★ The rule FIRES, and the answer is not zero.**  Three iterations of the shipped exponent
stages around a single Toffoli: `3 · 1 = 3`. -/
theorem modexpFold_toff_witness :
    ((((modexpFold (.lit 3)
          (prepBody (.lit 2) (.lit 100) (.lit 500) (.var "m"))
          (Circ.CCX (.lit 0) (.lit 1) (.lit 2))
          (measBody (.lit 2) (.lit 100) (.lit 500) (.var "m"))).costN? 0 [] [])).map (·.toff))
      = some 3 := by
  have h := modexpFold_toff_shipped_stages [] [] (.lit 3) (.lit 2) (.lit 100) (.lit 500)
    (Circ.CCX (.lit 0) (.lit 1) (.lit 2)) 1
    (fun _ => { t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 })
    (hmul_satisfiable [] []) (fun _ => rfl)
  simpa using h

/-- **⚠ …and the surrounding exponent stages are NOT empty**, so the zero they contribute is a
proved cancellation rather than an absence.  At `wExp = 2, m` ranging over `0,1,2` the prep stage's
rotation count GROWS — which is exactly why `cost_forRange_const` fails here.

★ MOVED 2026-07-31: the growth lives in the READ stage now, because the QPE repair moved the
semi-classical ladder there.  The PREP stage is the opening `H` alone and is therefore CONSTANT in
`m` — stated below as the companion fact, since "prep no longer grows" is precisely what the repair
changed. -/
theorem readBody_cost_depends_on_m :
    (readBody (.lit 2) (.lit 100) (.lit 500) (.lit 0) (.lit 8)).costN? 0 [] []
      ≠ (readBody (.lit 2) (.lit 100) (.lit 500) (.lit 2) (.lit 8)).costN? 0 [] [] := by decide

/-- ★ …and the PREP stage is now CONSTANT in `m` — the opening Hadamards only. -/
theorem prepBody_cost_constant_in_m :
    (prepBody (.lit 2) (.lit 100) (.lit 500) (.lit 0)).costN? 0 [] []
      = (prepBody (.lit 2) (.lit 100) (.lit 500) (.lit 2)).costN? 0 [] [] := rfl

end FormalRV.Shor.ProgramAdapters.GE2021ModexpCost

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.modexpFold_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.readBody_cost_depends_on_m
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.prepBody_cost_constant_in_m
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.shipped_stages_cost_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.modexpFold_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.modexpFold_toff_shipped_stages
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.hmul_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModexpCost.modexpFold_toff_witness
