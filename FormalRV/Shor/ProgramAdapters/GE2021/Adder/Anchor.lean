/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
  ─────────────────────────────────────────────────
  SHARED SUPPORT for GE2021's adder certificates: the ANTI-LOOKALIKE LINK and the single action
  agreement all four obligation columns are transported along.

  ## Which obligation this discharges

  NONE — deliberately.  This module discharges no `Contract` obligation; it establishes that the
  object under certification IS the program's own gadget (`gidneyGadgets "cuccaroAdder"`, by
  `rfl`) and that it acts as the repo's verified `cuccaro_n_bit_adder_full`.  The four columns
  (Functional / Workspace / Layout / Witness) each import THIS and nothing from each other.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Shor.Program.GE2021Paper` — the whole adder column is `GE2021Paper`-FREE.  The
    single-configuration carry-runway block that used to force that heavy edge now lives in
    `GE2021/Runway/Config6.lean`, beside the ∀-parameter runway theorems it is the ancestor of.
  * any sibling column — Functional, Workspace, Layout and Witness never see one another.

  §1 and §2 of the former `GE2021AdderCertificate`, moved verbatim.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Arithmetic.AdderContract
import FormalRV.Arithmetic.AdderContractBackends
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.CircGateBridge
open FormalRV.Contract
open FormalRV.Arithmetic.AdderContract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §1. The anti-lookalike link

The library's gadget, expanded, IS `Equiv.cAdder` — at SYMBOLIC `n` and `q`, so this is not a
single-instance check.  Substitution is syntactic, hence `rfl`.

★ This equation is what ties every certificate below to the program rather than to a copy of it.
It holds only because `cuccaroMajChain` uses `forRangeH` and `cuccaroUmaChainRev` uses
`forRangeDown`; with both as `forRange` the `Gate.seq` associations diverge from the repo's
recursions and `Equiv.adder_toGate` does not apply. -/
theorem cuccaroAdder_expands (n q : Nat) :
    Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM) = cAdder n q := rfl

/-- The three side conditions of the bridge, all structural — they do not depend on `n` or `q`,
because those appear only inside index expressions. -/
theorem cAdder_basisDefined (n q : Nat) : (cAdder n q).basisDefined = true := rfl
theorem cAdder_classicalFree (n q : Nat) : (cAdder n q).classicalFree = true := rfl
theorem cAdder_ctrlFree (n q : Nat) : (cAdder n q).ctrlFree = true := rfl

/-! ## §2. Action agreement -/

/-- **The library's Cuccaro adder acts exactly as the repo's verified `cuccaro_n_bit_adder_full`**,
at every width, base, environment and basis state.

This is the statement the 63 `#guard` welds were reaching for. It is a `Prop`, it is ∀-quantified,
and it never mentions `flatC`. -/
theorem cuccaroAdder_represents (env : VarEnv) (n q : Nat) :
    Represents env (Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM))
      (cuccaro_n_bit_adder_full n q) := by
  rw [cuccaroAdder_expands]
  exact applyNat_eq_of_toGate_eq (cAdder_basisDefined n q) (cAdder_classicalFree n q)
    (cAdder_ctrlFree n q) (adder_toGate env n q)

/-- The GE2021 library's adder as an implementation indexed by the adder call site. -/
def libAdder : AddSite → Circ :=
  fun c => Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit c.n, .lit c.q] MapExpr.idM)

/-- The action agreement in the shape `Contract.SameAction` wants. -/
theorem libAdder_sameAction (env : VarEnv) :
    SameAction (FormalRV.Contract.GateIR.interp AddSite.f) (CircIR.interp env AddSite.f)
      (Pre cuccaroAdder) (impl cuccaroAdder) libAdder :=
  by
  intro c _
  funext x
  exact cuccaroAdder_represents env c.n c.q x

end FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.cuccaroAdder_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.cuccaroAdder_represents
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_sameAction
