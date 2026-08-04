/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Instances
  ───────────────────────────────────────────────────
  ★★★ THE PAYOFF — the four certificate families, UNCONDITIONALLY, on the frozen `Circ` PROGRAM.

  Everything upstream was either generic or conditional:

    ModAddReg/Gidney/*      certify the `EGate` object          (functional, ×3 workspace, layout, cost)
    Gidney2025/Keystone     transport them along ANY weld       (5 theorems, hypothesis-conditional)
    Gidney2025/Weld         discharge the weld by kernel decide (3 settings + 2 negative controls)

  This module composes the three.  The results below mention no hypothesis about the weld, the
  fragment, or the `EGate` object: they are statements about the PROGRAM `Gidney2025Direct` ships,
  at a concrete width, in `Contract` vocabulary.

  ## Honest scope, stated once

  * **Concrete widths only.**  `bits = 3, p = 5` here (and the sibling settings the weld covers).
    A ∀-width statement needs an induction over `Circ.instantiate`'s loop unrolling — a genuinely
    different proof, not attempted, and NOT implied by these.
  * **Basis-state semantics.**  `CircIR.denoteInterp` is a bit-value denotation; these say nothing
    about phases or interference.  That boundary is the repo's, not this module's.
  * The gadget is `gidneyModAddRegMeasKeep`, the CARRY-KEEPING mirror — the object the repo's
    proven `EGate` is welded to.  The shipped `gidneyModAddRegMeas` differs by the dropped carry
    pair and is NOT certified here.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Weld
import FormalRV.Arithmetic.ModAddReg.Gidney.Certified

namespace FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat)
open FormalRV.Arithmetic.ModAddReg
open FormalRV.Arithmetic.ModAddReg.Gidney

set_option autoImplicit false

/-! ## §1. The call site, pinned to one width -/

/-- The precondition: the gadget's own, plus the concrete parameters the weld is discharged at. -/
def PreAt35 (c : Config) : Prop := c.Pre ∧ c.spec.bits = 3 ∧ c.spec.modulus = 5

/-- The program's entry state, as a `DState`: the `EGate` entry state in the qubit component and an
empty classical register.  Its first projection IS the gadget's `inState`, which is what the rail's
`inState_proj` side condition needs. -/
def inState35 (c : Config) : CircIR.DState := (gidneyImpl.layout.inState c, fun _ => false)

/-- The program at this call site. -/
def prog35 (c : Config) : Circ := progW c.spec.bits c.spec.modulus

theorem prog35_fragment (c : Config) (h : PreAt35 c) : mzFragment (prog35 c) = true := by
  obtain ⟨-, hb, hp⟩ := h
  show mzFragment (progW c.spec.bits c.spec.modulus) = true
  rw [hb, hp]; decide

/-- **THE WELD at this call site**, from `weld_3_5`. -/
theorem weld35 : Weld [] arrsW PreAt35 prog35 gidneyImpl.gate := by
  intro c h
  obtain ⟨-, hb, hp⟩ := h
  show eflat (toEGate [] arrsW (progW c.spec.bits c.spec.modulus))
      = eflat (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured
          c.spec.bits c.spec.modulus)
  rw [hb, hp]; exact weld_3_5

/-! ## §2. The certificates, restricted to this call site

Each is the `EGate`-side theorem weakened along `PreAt35 → Pre`.  One line each; no proof is
repeated. -/

theorem egate_functional : FunctionalCorrect (EGateIR.interp (fun c => (inState35 c).1))
    PreAt35 (fun c => gidneyImpl.layout.targetDecode c) Config.eval gidneyImpl.gate :=
  fun c h => gidney_functionalCorrect c h.1

theorem egate_returnsZero : ReturnsZero (EGateIR.interp (fun c => (inState35 c).1))
    PreAt35 gidneyRoles gidneyImpl.gate :=
  fun c h => gidney_returnsZero c h.1

theorem egate_resetSafe : ResetSafe (EGateIR.interp (fun c => (inState35 c).1))
    PreAt35 gidneyRoles gidneyImpl.gate :=
  fun c h => gidney_resetSafe c h.1

theorem egate_restoresBorrowed : RestoresBorrowed (EGateIR.interp (fun c => (inState35 c).1))
    PreAt35 gidneyRoles gidneyImpl.gate :=
  fun c h => gidney_restoresBorrowed c h.1

/-! ## §3. ★★★ THE PROGRAM-LEVEL CERTIFICATES — no hypotheses left -/

/-- **FUNCTIONAL CORRECTNESS OF THE SHIPPED PROGRAM.**  The `Circ` gadget `Gidney2025Direct` calls
for every modular addition computes `(x + b) % p` on its target register. -/
theorem prog_functionalCorrect :
    FunctionalCorrect (CircIR.denoteInterp [] arrsW inState35) PreAt35
      (fun c s => gidneyImpl.layout.targetDecode c (Prod.fst s)) Config.eval prog35 :=
  functionalCorrect_of_weld [] arrsW inState35 PreAt35 prog35 gidneyImpl.gate _ _
    prog35_fragment weld35 egate_functional

/-- **CLEAN WORKSPACE ON THE PROGRAM** — the read register, carries and top value bit return to 0. -/
theorem prog_returnsZero :
    ReturnsZero (CircIR.denoteInterp [] arrsW inState35) PreAt35
      (WorkspaceRoles.pull Prod.fst gidneyRoles) prog35 :=
  returnsZero_of_weld [] arrsW inState35 PreAt35 prog35 gidneyImpl.gate gidneyRoles
    prog35_fragment weld35 egate_returnsZero

/-- **RESET-SAFETY ON THE PROGRAM** — the measured fixup flag ends at its declared value.
★ The obligation a MEASURED gadget actually has; a reversible-only rail could not carry it. -/
theorem prog_resetSafe :
    ResetSafe (CircIR.denoteInterp [] arrsW inState35) PreAt35
      (WorkspaceRoles.pull Prod.fst gidneyRoles) prog35 :=
  resetSafe_of_weld [] arrsW inState35 PreAt35 prog35 gidneyImpl.gate gidneyRoles
    prog35_fragment weld35 egate_resetSafe

/-- **BORROWED-WORKSPACE RESTORATION ON THE PROGRAM.** -/
theorem prog_restoresBorrowed :
    RestoresBorrowed (CircIR.denoteInterp [] arrsW inState35) PreAt35
      (WorkspaceRoles.pull Prod.fst gidneyRoles) prog35 :=
  restoresBorrowed_of_weld [] arrsW inState35 PreAt35 prog35 gidneyImpl.gate gidneyRoles
    prog35_fragment weld35 egate_restoresBorrowed

/-- **THE PROGRAM'S T-COUNT** equals the certified object's — `14·(bits+1) = 56` at this width.
★ Needs the weld and NOTHING else: no fragment condition, no interpretation, no state
precondition.  Resource is a property of the emitted term, not of its action. -/
theorem prog_tcount (c : Config) (h : PreAt35 c) :
    EGate.tcount (toEGate [] arrsW (prog35 c)) = 56 := by
  rw [tcount_of_weld weld35 c h]
  obtain ⟨-, hb, hp⟩ := h
  show EGate.tcount (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured
    c.spec.bits c.spec.modulus) = 56
  rw [hb, hp]; decide

end FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_returnsZero
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_resetSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.prog_tcount
