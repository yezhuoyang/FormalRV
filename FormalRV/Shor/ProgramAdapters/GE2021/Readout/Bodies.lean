/-
  FormalRV.Shor.ProgramAdapters.GE2021.Readout.Bodies
  ───────────────────────────────────────────────────
  SYNTAX tier.  The final READOUT stage's AST, and its `rfl` anchor to the frozen program.
  **Discharges NO obligation.**

  ## What the readout is

  GE2021 main.tex:1019–1021: "the accumulation register is storing the result … it is more
  efficient to simply measure the entire register and perform the decoding classically."  So the
  program's last factor is a plain measure-sweep over the accumulation register — `Circ.mz` on
  `pieceCount · (2·pieceLen + 1)` consecutive wires, based at `pBase` or `wBase` according to the
  parity of `numMults` (each multiplication swaps the two coset registers).

  ## Why this stage, of the whole exponent arm, is the one with a live cross-IR route

  `Circ.mz` is the measure-and-reset PEEPHOLE, which is exactly `CircEGateBridge.mzOnly`'s single
  admitted shape.  The arm's other two gadgets are not: `gExpWindowPrep` contains `H` (erased on
  every basis rail) and `gExpWindowMeasure` is built from `Circ.mzRecord`, which `mzOnly` REFUSES
  (`mzOnly_rejects_mzRecord`) because it writes a second qubit inside the `cif`.  The readout
  writes nothing but the measured wire, so its qubit action IS an `EGate` action — and the
  certificate is in the sibling `Functional.lean`.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. The AST -/

/-- **The readout schema**: measure-and-reset `widthE` consecutive wires from `baseE`. -/
def readoutAt (widthE baseE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) widthE (Circ.mz (.add baseE (.var "i")))

/-- The accumulation register's width: `pieceCount · (2·pieceLen + 1)`, with
`pieceCount = ⌈bits/gSep⌉` written as the program writes it. -/
def readoutWidth (bitsE gSepE pieceLenE : GExpr) : GExpr :=
  .mul (.div (.sub (.add bitsE gSepE) (.lit 1)) gSepE) (.add (.mul (.lit 2) pieceLenE) (.lit 1))

/-- Which coset register holds the product: `pBase` when `numMults` is even, `wBase` when odd. -/
def readoutBase (pBaseE wBaseE numMultsE : GExpr) : GExpr :=
  .add pBaseE (.mul (.mod numMultsE (.lit 2)) (.sub wBaseE pBaseE))

/-! ## §2. ★ The anchor — this IS the shipped program's last factor

`ge2021FullShor` is five factors, right-associated (`⨾` is `infixr:25`): two coset preps, the
control `X`, the modexp, and this.  The existential is over the four-factor PREFIX, which this
module makes no claim about; the last factor is pinned exactly, by `rfl`. -/

theorem readout_is_shipped_last_factor :
    ∃ a b c d : Circ,
      FormalRV.Shor.Program.GE2021Paper.ge2021FullShor
        = Circ.seq a (Circ.seq b (Circ.seq c (Circ.seq d
            (readoutAt (readoutWidth (.var "bits") (.var "gSep") (.var "pieceLen"))
              (readoutBase (.var "pBase") (.var "wBase") (.var "numMults")))))) :=
  ⟨_, _, _, _, rfl⟩

/-! ## §3. Structural facts the certificate needs -/

/-- No un-inlined `call`: the readout is written out, not delegated, so the `.call` trap does not
apply to it.  ∀-parameter, by `rfl`. -/
theorem readoutAt_hasCall (widthE baseE : GExpr) : (readoutAt widthE baseE).hasCall = false := rfl

/-- `basisDefined` — no `H`, no `prim`, no unresolved `inv`.  This is what `gExpWindowPrep` fails
and the readout does not. -/
theorem readoutAt_basisDefined (widthE baseE : GExpr) :
    (readoutAt widthE baseE).basisDefined = true := rfl

/-- `ctrlFree` — no `Circ.ctrl`, so the bridge's load-bearing hypothesis costs nothing here. -/
theorem readoutAt_ctrlFree (widthE baseE : GExpr) :
    (readoutAt widthE baseE).ctrlFree = true := rfl

/-- ⚠ `classicalFree` is FALSE — every `Circ.mz` measures.  So `CircGateBridge`'s reversible rail is
provably closed to the readout, and the `EGate` rail is not a convenience but the only option. -/
theorem readoutAt_not_classicalFree (widthE baseE : GExpr) :
    (readoutAt widthE baseE).classicalFree = false := rfl

end FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies.readout_is_shipped_last_factor
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies.readoutAt_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies.readoutAt_basisDefined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies.readoutAt_ctrlFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies.readoutAt_not_classicalFree
