/-
  FormalRV.Shor.ProgramAdapters.GE2021.ExpArm.Bodies
  ─────────────────────────────────────────────────
  SYNTAX tier.  SHARED SUPPORT: the two exponent/semi-classical-QFT gadgets' ASTs, and the `rfl`
  anchors binding them to the frozen GE2021 program.  **Discharges NO obligation.**

  Same role as `Unlookup/Bodies.lean`: the cost column and the (future) layout column each name the
  same term without importing each other.  Bodies take `GExpr` parameters, following
  `Runway/Base.lean`, so a call site passing compound arguments can instantiate them by
  application; loop BINDERS (`"i"`, `"t"`) stay as `.var` because the loop binds them.

  Before this module, `grep -rn "gExpWindow" FormalRV --include=*.lean` returned **seven** hits,
  all inside `GE2021Paper.lean` and none of them a declaration: two gadget definitions, two call
  sites, one comment and two occurrences inside `#guard`s.  No theorem anywhere in the repo named
  either gadget.

  ## ⚠ Read before building semantics on these ASTs

  Three findings about the SHIPPED bodies, established by reading them, which this module records
  because a certificate written in ignorance of them would be a true theorem about an identity:

  1. **`gExpWindowPrep` runs the whole phase fold BEFORE the `H`.**  The target `expWire+i` is
     `|0⟩`-supported at that point (fresh at `m = 0`; reset by the previous group's `mzRecord`,
     which is what `CircRecordChannel.mzRecord_ctrl_reset` proves), and `Rz` on `|0⟩` is a global
     phase.  The corrections are therefore IDENTITIES as shipped.
  2. **Group `m` reads record slots the measure stage writes only afterwards.**  `gModExpRwLoaded`
     fixes the order `Prep ⨾ Multiply ⨾ Measure`, and `Prep`'s inner loop ranges over
     `t < m·wExp + i` — which for `i > 0` includes slots of group `m` itself, written later.
  3. **The read Hadamard is missing.**  `gExpWindowMeasure` is `forRange i (mzRecord …)` and
     nothing else, so the exponent wire is read in the COMPUTATIONAL basis despite the gadget doc
     saying "frequency basis".  The repo's own faithful stage is H0 ; fold ; pk ; H0 ; meas.

  None of this affects the RESOURCE column, which is why the cost certificates in the sibling
  `Cost.lean` are stated now: a Toffoli count is a property of the emitted term and survives any
  reordering of these stages.  It does affect the semantics column, which is why none is claimed.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. The ASTs, at `GExpr` parameters -/

/-- One phase correction: the classically-controlled `Rz` reading record slot `t`.

⚠ The angle index is `((m·wExp + i) − t) + 1`, i.e. the gap PLUS ONE, while the repo's convention
(`ladderAngleAt`, `inverse_qft_phase_ladder`) uses the gap itself.  Since `Circ.Rz q k` means
`-(π/2^k)`, that is a factor-2 phase error against the convention every downstream deferral lemma
is stated at.  Transcribed as shipped — this module's job is to name the program, not to fix it. -/
def prepCorrection (wExpE expWireE recBaseE mE : GExpr) : Circ :=
  Circ.cphaseC (.add recBaseE (.var "t"))
    (.add expWireE (.var "i"))
    (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))

/-- The inner fold over all previously recorded outcomes. -/
def prepFold (wExpE expWireE recBaseE mE : GExpr) : Circ :=
  Circ.forRange "t" (.lit 0) (.add (.mul mE wExpE) (.var "i"))
    (prepCorrection wExpE expWireE recBaseE mE)

/-- `gExpWindowPrep`'s body: per new exponent qubit, the correction fold and then `H`. -/
def prepBody (wExpE expWireE recBaseE mE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wExpE (Circ.H (.add expWireE (.var "i")))

/-- The READ stage's correction fold — ★ 2026-07-31 CROSS-BLOCK REPAIR.  Unlike `prepFold` (which
started at `0` and therefore reached into the OTHER exponent register), this starts at the current
block's base `(m·wExp / nA)·nA`, matching `scIQFTAt`'s within-block control list. -/
def readFold (wExpE expWireE recBaseE mE nAE : GExpr) : Circ :=
  Circ.forRange "t" (.mul (.div (.mul mE wExpE) nAE) nAE) (.add (.mul mE wExpE) (.var "i"))
    (prepCorrection wExpE expWireE recBaseE mE)

/-- `gExpWindowRead`'s body — ★ ADDED by the 2026-07-31 QPE ordering repair.  The semi-classical
ladder, the CLOSING Hadamard, then the record.  Runs AFTER the multiply, which is what makes the
kickback phase observable; see `GE2021Paper.lean`'s `gExpWindowPrep` header for the defect this
replaced. -/
def readBody (wExpE expWireE recBaseE mE nAE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wExpE
    (Circ.seq (readFold wExpE expWireE recBaseE mE nAE)
      (Circ.seq (Circ.H (.add expWireE (.var "i")))
        (Circ.mzRecord (.add expWireE (.var "i"))
          (.add (.add recBaseE (.mul mE wExpE)) (.var "i")))))

/-- `gExpWindowMeasure`'s body: measure-record-reset each live exponent qubit. -/
def measBody (wExpE expWireE recBaseE mE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wExpE
    (Circ.mzRecord (.add expWireE (.var "i"))
      (.add (.add recBaseE (.mul mE wExpE)) (.var "i")))

/-! ## §2. Anchors — each body, at the bare parameter names, IS the frozen program's entry

Without these the cost theorems would be about a transcription, and a transcription that drifts is
worse than no certificate. -/

theorem prepBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowPrep").map (·.body))
      = some (prepBody (.var "wExp") (.var "expWire") (.var "recBase") (.var "m")) := rfl

theorem readBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowRead").map (·.body))
      = some (readBody (.var "wExp") (.var "expWire") (.var "recBase") (.var "m") (.var "nA")) := rfl

theorem measBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowMeasure").map (·.body))
      = some (measBody (.var "wExp") (.var "expWire") (.var "recBase") (.var "m")) := rfl

/-! ## §3. Structural facts the cost column needs -/

/-- Neither gadget contains an un-inlined `call`, so their costs are not the `.call ⇒ none` trap in
disguise.  ∀-parameter, by `rfl` — `Circ.hasCall` ignores the `GExpr` arguments. -/
theorem prepBody_hasCall (wExpE expWireE recBaseE mE : GExpr) :
    (prepBody wExpE expWireE recBaseE mE).hasCall = false := rfl

theorem measBody_hasCall (wExpE expWireE recBaseE mE : GExpr) :
    (measBody wExpE expWireE recBaseE mE).hasCall = false := rfl

/-- ⚠ **`basisDefined` is FALSE for the prep body**, and that is not a defect of this module: the
gadget contains `H`, which every basis-state rail in the repo ERASES (`Circ.toGate .H ⇒ .I`,
`Circ.denote .H _ ⇒ s`, `toEGate .H ⇒ base .I`).  Recorded as a Prop so nobody states a
`Represents`/`FunctionalCorrect` for this gadget on those rails and gets a theorem about a circuit
with no Hadamards.  `Circ.toBaseCom` is the only H-faithful route. -/
theorem prepBody_not_basisDefined (wExpE expWireE recBaseE mE : GExpr) :
    (prepBody wExpE expWireE recBaseE mE).basisDefined = false := rfl

end FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies.prepBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies.measBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies.prepBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies.measBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ExpArmBodies.prepBody_not_basisDefined
