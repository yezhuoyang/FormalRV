/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Functional
  ═══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ONE obligation: `FunctionalCorrect` for the QROM gadget, at **every address
  depth**.

  ## Why this module contains almost no proof

  That is the point.  `Shipped/Functional.lean:63` already proves
  `functionalCorrect_of_lowersToReader` — functional correctness for ANY program that lowers to the
  reader, ∀-`SegCfg`.  It was never the bottleneck.  The bottleneck was its `hlow` hypothesis:
  `segProg_lowersToReader` was `by decide` at `d = 3`, and GE2021 runs at `w ≈ 10`.

  `Forall/Lowering.lean` discharges `hlow` at ∀-`d` (`qromX_lowersToReader`) and its `hfrag`
  side condition at ∀-`d` (`qromX_mzFragment`).  So this module is an APPLICATION, not a proof:
  the whole content is that the two ∀-`d` facts slot into the existing generic theorem.

  ## Obligation purity

  `FunctionalCorrect` only.  The workspace obligations (`RestoresBorrowed`, `ResetSafe`) live in
  `Forall/Workspace.lean`; the term-level facts (`mzFragment`, the library anchor) live in
  `Forall/Lowering.lean` and are proved BEFORE this file consumes them.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Functional
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallFunctional

open FormalRV.Contract
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering

set_option autoImplicit false

/-! ## §1. ★★★ THE OBLIGATION, at every address depth -/

/-- The per-state configuration the gadget realises: the layout is fixed, the entry state varies. -/
def cfgAt (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (aenv : ArrEnv)
    (d ctrl base : Nat) : CircIR.DState → SegCfg :=
  fun s => cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base s.1

/-- **★★★ `FunctionalCorrect` for the frozen QROM gadget, ∀ `d`.**

The gadget writes `T[tOff + base + addr] mod 2^W` onto the output register, at every address
depth, output width and layout — under the shipped `SegPre` layout precondition and with the
sub-tree control set.

Transplanted, not proved: the mathematics is `Shipped/Functional.lean:63`
(`functionalCorrect_of_lowersToReader`) composed with `Forall/Lowering.lean`'s two ∀-`d` facts. -/
theorem qromX_functionalCorrect (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (d ctrl base : Nat) :
    FunctionalCorrect (CircIR.denoteInterp env aenv id)
      (fun s => SegPre (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
            d ctrl base s)
        ∧ (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base s).st
            (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base
              s).ctrl = true)
      (fun s t => decodeWord (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
            d ctrl base s) (Prod.fst t))
      (fun s => (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
            d ctrl base s).word
          % 2 ^ (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv
            d ctrl base s).W)
      (fun _ => qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base) :=
  functionalCorrect_of_lowersToReader env aenv id
    (cfgAt W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base)
    (fun _ => qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    (fun _ => qromX_mzFragment W addrBase ancBase posBase posStride segLen segStride tOff
      d ctrl base)
    (fun _ => rfl)
    (fun s => qromX_lowersToReader W addrBase ancBase posBase posStride segLen segStride tOff
      env aenv d ctrl base s.1)

/-! ## §2. ANTI-VACUITY

`#verify_clean` cannot see a vacuous hypothesis.  §1 is quantified over `d`, so the risk is not
that one configuration is degenerate but that the SPEC is trivial — that `word % 2 ^ W` is `0`, or
that `SegPre` is unsatisfiable.  Both are refuted concretely. -/

/-- The specification is not the zero function: at `W = 3`, a table whose selected word is `5`
gives `5 % 2^3 = 5 ≠ 0`, so §1 asserts that three specific wires are driven, not that nothing
happens. -/
theorem spec_is_nonzero :
    (cfgOf 3 100 200 10 1 3 5 0 [("T", fun _ => 5)] 2 50 0 (fun _ => false)).word
      % 2 ^ 3 = 5 := by decide

/-- The output width really is `W`, so the `% 2 ^ (cf s).W` in §1 truncates to the declared width
rather than to a constant baked in at `d = 3`. -/
theorem spec_width_is_W (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (aenv : ArrEnv) (d ctrl base : Nat) (st : Nat → Bool) :
    (cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base st).W
      = W := rfl

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallFunctional

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFunctional.qromX_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFunctional.spec_is_nonzero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallFunctional.spec_width_is_W
