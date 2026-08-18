/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Weld
  ──────────────────────────────────────────────
  THE WELD, DISCHARGED — the one fact every theorem in `Gidney2025/Keystone.lean` is conditional on.

  `Keystone.lean` proves that all four certificate families plus the T-count transport from the
  certified `EGate` object onto the frozen `Circ` program, for ANY program satisfying

      Weld env aenv Pre prog egate := ∀ c, Pre c → eflat (toEGate env aenv (prog c)) = eflat (egate c)

  This module supplies that hypothesis for the Gidney 2025 keystone, by KERNEL `decide` on the two
  70-element atom lists — replacing the `#guard` at `Gidney2025Direct`'s KEYSTONE WELD, which is
  `unsafe evalExpr` over a `partial def` and therefore evidence rather than proof.

  ## Two deliberate choices

  **1. It imports `Gidney2025Vocab`, NOT `Gidney2025Direct`.**  The gadget `gidneyModAddRegMeasKeep`
  and every gadget it calls live in `vocabGadgets` and the paper library; nothing in
  `directGadgets` is needed.  `Gidney2025Direct` costs ~250 s to build (63 `#guard`s over
  `Circ.runOn`) and this module costs seconds.  Importing the heavy module for a definition that
  lives in the light one is exactly the mistake step 1 of this refactor fixed for `GidneyModAddReg`.

  **2. The weld is proved at CONCRETE parameter settings, not ∀ bits.**  `eflat` of an
  `instantiate`d program is a closed list, so `decide` settles it; a parametric statement needs an
  induction over `Circ.instantiate`'s loop unrolling, which is a genuinely different proof and is
  NOT attempted here.  What each setting buys is a fully unconditional program-level certificate at
  that width — see `Instances.lean`.  The honest scope is stated, not implied.
-/
import FormalRV.Shor.Program.Gidney2025Vocab
import FormalRV.Shor.ProgramAdapters.Gidney2025.Keystone
import FormalRV.Arithmetic.ModularAdder.GidneyModAddReg

namespace FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge (toEGate)
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat)
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg (gidneyModAddRegMeasured)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §1. The program side

The gadget environment is `vocabGadgets ++ Gidney2025Paper.env` — deliberately WITHOUT
`Gidney2025Direct.directGadgets`, because the keystone does not call any of them. -/

/-- The gadget library the keystone resolves in. -/
def envW : GadgetEnv :=
  FormalRV.Shor.Program.Gidney2025Vocab.vocabGadgets
    ++ FormalRV.Shor.Program.Gidney2025Paper.env

/-- The array environment.  The keystone reads no table, so only the paper fixtures are needed. -/
def arrsW : ArrEnv := FormalRV.Shor.Program.Gidney2025Paper.paperArrs

/-- **The shipped program**, instantiated: `Gidney2025Direct`'s keystone gadget at concrete
parameters.  `gidneyModAddRegMeasKeep` is the CARRY-KEEPING mirror — the one welded gate-for-gate
to the repo object; the shipped `gidneyModAddRegMeas` differs from it by the dropped carry pair. -/
def progW (bits p : Nat) : Circ :=
  Circ.instantiate envW arrsW 200000 [("bits", bits), ("p", p), ("cb", 0)]
    (Circ.call "gidneyModAddRegMeasKeep" [.var "bits", .var "p", .var "cb"] MapExpr.idM)

/-! ## §2. The weld, by kernel `decide`

Both sides are closed terms, so this is a decision on two 70-element lists — the same shape as the
GE2021 shipped reader's identification (`EGateFlatten`: "a kernel `decide` on 43 list elements
instead of an impossible `decide` on an exponential closure chain"). -/

/-- **THE WELD at `bits = 2`, `p = 3`.** -/
theorem weld_2_3 : eflat (toEGate [] arrsW (progW 2 3)) = eflat (gidneyModAddRegMeasured 2 3) := by
  decide

/-- **THE WELD at `bits = 3`, `p = 5`.** -/
theorem weld_3_5 : eflat (toEGate [] arrsW (progW 3 5)) = eflat (gidneyModAddRegMeasured 3 5) := by
  decide

/-- **THE WELD at `bits = 4`, `p = 7`.** -/
theorem weld_4_7 : eflat (toEGate [] arrsW (progW 4 7)) = eflat (gidneyModAddRegMeasured 4 7) := by
  decide

/-! ## §3. NEGATIVE CONTROL — the weld can fail

An identification theorem that cannot fail is worthless.  The keystone at one width is NOT the
keystone at another, and `decide` sees that. -/

/-- The weld is width-sensitive: mismatched parameters do NOT flatten equally. -/
theorem weld_ne_wrong_width :
    eflat (toEGate [] arrsW (progW 3 5)) ≠ eflat (gidneyModAddRegMeasured 4 5) := by
  decide

/-- ...and modulus-sensitive: the conditional add-back's masked load depends on `p`. -/
theorem weld_ne_wrong_modulus :
    eflat (toEGate [] arrsW (progW 3 5)) ≠ eflat (gidneyModAddRegMeasured 3 7) := by
  decide

end FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.weld_2_3
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.weld_3_5
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.weld_4_7
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.weld_ne_wrong_width
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.weld_ne_wrong_modulus
